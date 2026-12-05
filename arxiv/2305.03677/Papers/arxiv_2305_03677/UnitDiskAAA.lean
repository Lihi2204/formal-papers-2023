module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.DiskChebyshev
public import PaperLib.NumericalAnalysis.Approximation.Barycentric.ArrowheadPencil
public import Papers.arxiv_2305_03677.IntervalAAA

/-!
# Continuum AAA on the Unit Circle and Unit Disk: Grids, Poles, and Winding Bounds

This module formalizes the core Section 3 (and Figure 2 in Section 1) unit-circle and unit-disk
continuum AAA setup from Driscoll, Nakatsukasa, and Trefethen (`arXiv:2305.03677`):

1. **Periodic circle sample grid (`aaaz`)**: strictly increasing angles `θ : Fin (n + 1) → ℝ` on
   `[0, 2π)` generate periodic arcs `(θ i, circleArcUpper θ i)` wrapping to `θ 0 + 2 * π`,
   support nodes `circleNode θ`, and `p`-point equispaced samples `circleSampleGrid θ p` of
   exact cardinality `p * (n + 1)` (`3 * (n + 1)` for `p = 3`) on `sphere 0 1`, disjoint from
   `circleNode θ`, plus the pole-free fallback `![1, -1]` with weights `![1, -1]`.
2. **`mero` disk/circle pole filtering, `DiskAlgebra` bridge, and Trefethen's bounds**:
   active-support (`activeSupport w`) predicates `HasBadPoleInClosedDisk`, `HasBadPoleInOpenDisk`,
   `HasBadPoleOnCircle`, and `HasBadPole`, arrowhead generalized eigenvalue equivalences,
   `barycentricDiskAlgebra ∈ Complex.DiskAlgebra` of diagonal type `(m - 1, m - 1)`, Trefethen's
   `≥ 2m - 1` winding near-optimality, circular-error global optimality, and near-circularity ratio
   bounds, and the `aaazBestIdx` pole-free loop invariant.

## Main declarations

* `Papers.arxiv_2305_03677.circleArcUpper`, `Papers.arxiv_2305_03677.circleArcGap`,
  `Papers.arxiv_2305_03677.circleNode`, `Papers.arxiv_2305_03677.circleSampleAngle`,
  `Papers.arxiv_2305_03677.circleSampleGrid`, `Papers.arxiv_2305_03677.circleNode_injective`,
  `Papers.arxiv_2305_03677.circleSampleGrid_injective`,
  `Papers.arxiv_2305_03677.circleSampleGrid_ne_circleNode`,
  `Papers.arxiv_2305_03677.card_image_circleSampleGrid_three`,
  `Papers.arxiv_2305_03677.circleInitNodes`, `Papers.arxiv_2305_03677.circleInitWeights`,
  `Papers.arxiv_2305_03677.eval_circleInit`.
* `Papers.arxiv_2305_03677.HasBadPoleInClosedDisk`,
  `Papers.arxiv_2305_03677.HasBadPoleInOpenDisk`,
  `Papers.arxiv_2305_03677.HasBadPoleOnCircle`, `Papers.arxiv_2305_03677.HasBadPole`,
  `Papers.arxiv_2305_03677.hasBadPoleInClosedDisk_iff_arrowhead_det`,
  `Papers.arxiv_2305_03677.circle_pole_witness`,
  `Papers.arxiv_2305_03677.barycentricDiskAlgebra`,
  `Papers.arxiv_2305_03677.isDiskAnalyticRational_barycentric`,
  `Papers.arxiv_2305_03677.barycentric_sInf_norm_sub_le_bestDiskRationalError_diagonal`,
  `Papers.arxiv_2305_03677.barycentric_bestDiskRationalError_eq_of_forall_norm_sub_eq`,
  `Papers.arxiv_2305_03677.barycentric_div_bestDiskRationalError_le_of_norm_sub_bounds`,
  `Papers.arxiv_2305_03677.aaazBestIdx`,
  `Papers.arxiv_2305_03677.not_hasBadPoleInClosedDisk_aaazBestIdx`.

## Source correspondence

`p.tex`:
* Section 1, Fig. 2 (lines 199--240) and Section 3 (lines 586--593, 634--649): `HasBadPole`,
  `aaazBestIdx`, `barycentricDiskAlgebra`, and Trefethen's `≥ 2m - 1` winding bounds.
* Section 3 (lines 582--584): `circleArcUpper`, `circleNode`, `circleSampleAngle`,
  `circleSampleGrid`, `circleInitNodes`, and `circleInitWeights`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2305_03677

open PaperLib.NumericalAnalysis

/-! ### 1. Periodic Circle Sample Grid (`aaaz`) and Pole-Free Initial Fallback -/

section CircleSampleGrid

/-- Upper angle endpoint of the `i`-th periodic arc on `[0, 2π)`: `θ (i + 1)` for `i < n` and
`θ 0 + 2 * π` for `i = Fin.last n`. -/
noncomputable def circleArcUpper {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : i.1 + 1 < n + 1 then θ ⟨i.1 + 1, h⟩ else θ 0 + 2 * Real.pi

/-- Definitional expansion of `Papers.arxiv_2305_03677.circleArcUpper`. -/
theorem circleArcUpper_def {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    circleArcUpper θ i =
      if h : i.1 + 1 < n + 1 then θ ⟨i.1 + 1, h⟩ else θ 0 + 2 * Real.pi := by rfl

/-- Evaluation of `circleArcUpper` at a non-final index `i.1 + 1 < n + 1`. -/
@[simp, grind =]
theorem circleArcUpper_of_lt {n : ℕ} (θ : Fin (n + 1) → ℝ) {i : Fin (n + 1)}
    (hi : i.1 + 1 < n + 1) :
    circleArcUpper θ i = θ ⟨i.1 + 1, hi⟩ := by
  rw [circleArcUpper_def, dite_eq_left_of_eq_true (eq_true hi)]

/-- Evaluation of `circleArcUpper` at the wrap-around index `Fin.last n`. -/
@[simp, grind =]
theorem circleArcUpper_last {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    circleArcUpper θ (Fin.last n) = θ 0 + 2 * Real.pi := by
  rw [circleArcUpper_def, dite_eq_right_of_eq_false (eq_false (by simp))]

/-- Angular width `circleArcUpper θ i - θ i` of the `i`-th periodic arc. -/
noncomputable def circleArcGap {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  circleArcUpper θ i - θ i

/-- Definitional expansion of `Papers.arxiv_2305_03677.circleArcGap`. -/
@[simp, grind =]
theorem circleArcGap_def {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    circleArcGap θ i = circleArcUpper θ i - θ i := by rfl

/-- Each periodic arc has strictly positive angular width when `θ` is strictly increasing on
`[0, 2π)`. -/
theorem circleArcGap_pos {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) (i : Fin (n + 1)) :
    0 < circleArcGap θ i := by
  rw [circleArcGap_def, sub_pos, circleArcUpper_def]
  split_ifs with hi
  · exact hθ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  · have hilast : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hilast]; linarith

/-- If `i < j`, then the upper endpoint of the `i`-th periodic arc is at most `θ j`. -/
theorem circleArcUpper_le_of_lt {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    {i j : Fin (n + 1)} (hij : i < j) :
    circleArcUpper θ i ≤ θ j := by
  have hi : i.1 + 1 < n + 1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.2
  rw [circleArcUpper_of_lt θ hi]
  exact hθ.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij))

/-- Unit-circle support node `exp (θ j * I)` associated with angle `θ j`. -/
noncomputable def circleNode {n : ℕ} (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℂ :=
  Complex.exp ((θ j : ℂ) * Complex.I)

/-- Definitional expansion of `Papers.arxiv_2305_03677.circleNode`. -/
@[simp, grind =]
theorem circleNode_def {n : ℕ} (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    circleNode θ j = Complex.exp ((θ j : ℂ) * Complex.I) := by rfl

/-- Every `circleNode θ j` lies on `Metric.sphere (0 : ℂ) 1`. -/
theorem circleNode_mem_sphere {n : ℕ} (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    circleNode θ j ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, circleNode_def, Complex.norm_exp_ofReal_mul_I]

/-- The `p`-point equispaced periodic sample angles inside `(θ i, circleArcUpper θ i)`. -/
noncomputable def circleSampleAngle {n : ℕ} (θ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) : ℝ :=
  θ ik.1 + (((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1)) * circleArcGap θ ik.1

/-- Definitional expansion of `Papers.arxiv_2305_03677.circleSampleAngle`. -/
@[simp, grind =]
theorem circleSampleAngle_def {n : ℕ} (θ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) :
    circleSampleAngle θ p ik =
      θ ik.1 + (((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1)) * circleArcGap θ ik.1 := by rfl

/-- Every sample angle `circleSampleAngle θ p (i, k)` lies inside `(θ i, circleArcUpper θ i)`. -/
theorem circleSampleAngle_mem_Ioo {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) :
    circleSampleAngle θ p ik ∈ Ioo (θ ik.1) (circleArcUpper θ ik.1) := by
  have hgap : 0 < circleArcGap θ ik.1 := circleArcGap_pos hθ h0 hlast ik.1
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hfrac_pos : 0 < ((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1) := by positivity
  have hfrac_lt : ((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1) < 1 :=
    (div_lt_one hp_pos).mpr (by exact_mod_cast Nat.succ_lt_succ ik.2.2)
  rw [circleSampleAngle_def, mem_Ioo]
  refine ⟨by nlinarith, ?_⟩
  have hlt : (((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1)) * circleArcGap θ ik.1 < circleArcGap θ ik.1 := by
    nlinarith
  linarith [circleArcGap_def θ ik.1]

/-- Every sample angle lies strictly inside `(θ 0, θ 0 + 2 * π)`. -/
theorem circleSampleAngle_mem_Ioo_period {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) :
    circleSampleAngle θ p ik ∈ Ioo (θ 0) (θ 0 + 2 * Real.pi) := by
  have hmem := circleSampleAngle_mem_Ioo hθ h0 hlast p ik
  have hlo : θ 0 ≤ θ ik.1 := hθ.monotone (Fin.zero_le ik.1)
  have hhi : circleArcUpper θ ik.1 ≤ θ 0 + 2 * Real.pi := by
    rw [circleArcUpper_def]; split_ifs with hi
    · linarith [hθ.monotone (Fin.le_last ⟨ik.1.1 + 1, hi⟩)]
    · exact le_rfl
  exact ⟨lt_of_le_of_lt hlo hmem.1, lt_of_lt_of_le hmem.2 hhi⟩

/-- The periodic sample-angle map `circleSampleAngle θ p` is injective. -/
theorem circleSampleAngle_injective {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) (p : ℕ) :
    Function.Injective (circleSampleAngle θ p) := by
  intro a b hab
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · linarith [(circleSampleAngle_mem_Ioo hθ h0 hlast p a).2,
      (circleSampleAngle_mem_Ioo hθ h0 hlast p b).1, circleArcUpper_le_of_lt hθ hlt]
  · rw [circleSampleAngle_def, circleSampleAngle_def, heq] at hab
    have hgap : circleArcGap θ b.1 ≠ 0 := (circleArcGap_pos hθ h0 hlast b.1).ne'
    have hp_ne : ((p : ℝ) + 1) ≠ 0 := by positivity
    have hdiv : ((a.2.1 : ℝ) + 1) / ((p : ℝ) + 1) = ((b.2.1 : ℝ) + 1) / ((p : ℝ) + 1) :=
      mul_right_cancel₀ hgap (by linarith)
    have hnat : (a.2.1 : ℝ) + 1 = (b.2.1 : ℝ) + 1 := (div_left_inj₀ hp_ne).mp hdiv
    exact Prod.ext heq (Fin.ext (by exact_mod_cast add_right_cancel hnat))
  · linarith [(circleSampleAngle_mem_Ioo hθ h0 hlast p b).2,
      (circleSampleAngle_mem_Ioo hθ h0 hlast p a).1, circleArcUpper_le_of_lt hθ hgt]

/-- No sample angle coincides with any support angle `θ j`. -/
theorem circleSampleAngle_ne_support {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) (j : Fin (n + 1)) :
    circleSampleAngle θ p ik ≠ θ j := by
  have hmem := circleSampleAngle_mem_Ioo hθ h0 hlast p ik
  rcases le_or_gt j ik.1 with hle | hlt
  · linarith [hθ.monotone hle, hmem.1]
  · linarith [circleArcUpper_le_of_lt hθ hlt, hmem.2]

private lemma eq_of_exp_ofReal_mul_I_eq_of_mem_Ico {c α β : ℝ}
    (hα : α ∈ Ico c (c + 2 * Real.pi)) (hβ : β ∈ Ico c (c + 2 * Real.pi))
    (hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I)) :
    α = β := by
  rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨k, hk⟩
  have him' : α = β + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hk_lt : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [hα.2, hβ.1])
  have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [hα.1, hβ.2])
  have hk0 : k = 0 := by omega
  rw [hk0] at him'; norm_num at him'; exact him'

/-- The `p`-point periodic unit-circle sample grid `exp (circleSampleAngle θ p ik * I)`. -/
noncomputable def circleSampleGrid {n : ℕ} (θ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) : ℂ :=
  Complex.exp ((circleSampleAngle θ p ik : ℂ) * Complex.I)

/-- Definitional expansion of `Papers.arxiv_2305_03677.circleSampleGrid`. -/
@[simp, grind =]
theorem circleSampleGrid_def {n : ℕ} (θ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) :
    circleSampleGrid θ p ik = Complex.exp ((circleSampleAngle θ p ik : ℂ) * Complex.I) := by rfl

/-- Every periodic circle sample point lies on `Metric.sphere (0 : ℂ) 1`. -/
theorem circleSampleGrid_mem_sphere {n : ℕ} (θ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) :
    circleSampleGrid θ p ik ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, circleSampleGrid_def, Complex.norm_exp_ofReal_mul_I]

/-- The support-node map `circleNode θ` is injective on `Fin (n + 1)`. -/
theorem circleNode_injective {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) :
    Function.Injective (circleNode θ) := by
  intro i j hij
  have hmem : ∀ k : Fin (n + 1), θ k ∈ Ico (θ 0) (θ 0 + 2 * Real.pi) := fun k ↦
    ⟨hθ.monotone (Fin.zero_le k), by linarith [hθ.monotone (Fin.le_last k)]⟩
  exact hθ.injective (eq_of_exp_ofReal_mul_I_eq_of_mem_Ico (hmem i) (hmem j) hij)

/-- The periodic sample-grid map `circleSampleGrid θ p` is injective on `Fin (n + 1) × Fin p`. -/
theorem circleSampleGrid_injective {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) (p : ℕ) :
    Function.Injective (circleSampleGrid θ p) := by
  intro a b hab
  have ha := circleSampleAngle_mem_Ioo_period hθ h0 hlast p a
  have hb := circleSampleAngle_mem_Ioo_period hθ h0 hlast p b
  exact circleSampleAngle_injective hθ h0 hlast p
    (eq_of_exp_ofReal_mul_I_eq_of_mem_Ico ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab)

/-- Strict disjointness: no sample node of `circleSampleGrid θ p` equals any `circleNode θ j`. -/
theorem circleSampleGrid_ne_circleNode {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) (j : Fin (n + 1)) :
    circleSampleGrid θ p ik ≠ circleNode θ j := by
  intro hEq
  have ha := circleSampleAngle_mem_Ioo_period hθ h0 hlast p ik
  have hj : θ j ∈ Ico (θ 0) (θ 0 + 2 * Real.pi) :=
    ⟨hθ.monotone (Fin.zero_le j), by linarith [hθ.monotone (Fin.le_last j)]⟩
  exact circleSampleAngle_ne_support hθ h0 hlast p ik j
    (eq_of_exp_ofReal_mul_I_eq_of_mem_Ico ⟨ha.1.le, ha.2⟩ hj hEq)

/-- Exact cardinality `p * (n + 1)` of the periodic sample grid image on the unit circle. -/
theorem card_image_circleSampleGrid {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) (p : ℕ) :
    (Finset.univ.image (circleSampleGrid θ p)).card = p * (n + 1) := by
  rw [Finset.card_image_of_injective _ (circleSampleGrid_injective hθ h0 hlast p),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Default `p = 3` sample grid cardinality: `3 * (n + 1)`. -/
theorem card_image_circleSampleGrid_three {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : StrictMono θ)
    (h0 : 0 ≤ θ 0) (hlast : θ (Fin.last n) < 2 * Real.pi) :
    (Finset.univ.image (circleSampleGrid θ 3)).card = 3 * (n + 1) :=
  card_image_circleSampleGrid hθ h0 hlast 3

/-- Two-point initial unit-circle support nodes `![1, -1]`. -/
def circleInitNodes : Fin 2 → ℂ := ![1, (-1 : ℂ)]

/-- Two-point initial unit-circle opposite barycentric weights `![1, -1]`. -/
def circleInitWeights : Fin 2 → ℂ := ![1, (-1 : ℂ)]

/-- Definitional expansion of `Papers.arxiv_2305_03677.circleInitNodes`. -/
theorem circleInitNodes_def : circleInitNodes = ![1, (-1 : ℂ)] := by rfl

/-- Definitional expansion of `Papers.arxiv_2305_03677.circleInitWeights`. -/
theorem circleInitWeights_def : circleInitWeights = ![1, (-1 : ℂ)] := by rfl

/-- Both initial fallback support nodes `![1, -1]` lie on `Metric.sphere (0 : ℂ) 1`. -/
theorem circleInitNodes_mem_sphere (j : Fin 2) : circleInitNodes j ∈ sphere (0 : ℂ) 1 := by
  fin_cases j <;> simp [circleInitNodes_def]

/-- The initial fallback support nodes `![1, -1]` are injective. -/
theorem circleInitNodes_injective : Function.Injective circleInitNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [circleInitNodes_def] at hij ⊢ <;> norm_num at hij

/-- The two-point initial circle fallback has constant cleared denominator `C 2`. -/
@[simp, grind =]
theorem clearedDenomPoly_circleInit :
    barycentricDenPoly Finset.univ circleInitNodes circleInitWeights = Polynomial.C 2 := by
  rw [circleInitNodes_def, circleInitWeights_def, barycentricDenPoly_fin_two_one_neg_one]
  norm_num

/-- The two-point initial circle fallback denominator evaluates to `2 ≠ 0` everywhere on `ℂ`. -/
theorem eval_clearedDenomPoly_circleInit (z : ℂ) :
    (barycentricDenPoly Finset.univ circleInitNodes circleInitWeights).eval z = 2 ∧
      (barycentricDenPoly Finset.univ circleInitNodes circleInitWeights).eval z ≠ 0 := by
  rw [clearedDenomPoly_circleInit, Polynomial.eval_C]; exact ⟨rfl, by norm_num⟩

/-- Closed-form affine evaluation of the two-point initial circle fallback. -/
theorem eval_circleInit (f : Fin 2 → ℂ) (z : ℂ) :
    barycentricPolyQuot Finset.univ circleInitNodes circleInitWeights f z =
      (f 0 * (z + 1) - f 1 * (z - 1)) / 2 := by
  rw [circleInitNodes_def, circleInitWeights_def,
    barycentricPolyQuot_fin_two_one_neg_one (by norm_num : (1 : ℂ) ≠ -1)]; ring

end CircleSampleGrid

/-! ### 2. `mero` Disk/Circle Pole Filtering, `DiskAlgebra` Bridge, and Trefethen Bounds -/

section DiskPoleFilteringAndTrefethen

/-- Root of active-support `barycentricDenPoly` in `closedBall 0 1` (`mero = false` pole). -/
def HasBadPoleInClosedDisk {m : ℕ} (s w : Fin m → ℂ) : Prop :=
  ∃ z ∈ closedBall (0 : ℂ) 1, (barycentricDenPoly (activeSupport w) s w).eval z = 0

/-- Definitional expansion of `Papers.arxiv_2305_03677.HasBadPoleInClosedDisk`. -/
theorem hasBadPoleInClosedDisk_def {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleInClosedDisk s w =
      ∃ z ∈ closedBall (0 : ℂ) 1,
        (barycentricDenPoly (activeSupport w) s w).eval z = 0 := by rfl

/-- Characterization of `Papers.arxiv_2305_03677.HasBadPoleInClosedDisk`. -/
@[simp, grind =]
theorem hasBadPoleInClosedDisk_iff {m : ℕ} {s w : Fin m → ℂ} :
    HasBadPoleInClosedDisk s w ↔
      ∃ z ∈ closedBall (0 : ℂ) 1,
        (barycentricDenPoly (activeSupport w) s w).eval z = 0 := Iff.rfl

/-- Root of active-support `barycentricDenPoly` in `ball (0 : ℂ) 1`. -/
def HasBadPoleInOpenDisk {m : ℕ} (s w : Fin m → ℂ) : Prop :=
  ∃ z ∈ ball (0 : ℂ) 1, (barycentricDenPoly (activeSupport w) s w).eval z = 0

/-- Definitional expansion of `Papers.arxiv_2305_03677.HasBadPoleInOpenDisk`. -/
theorem hasBadPoleInOpenDisk_def {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleInOpenDisk s w =
      ∃ z ∈ ball (0 : ℂ) 1, (barycentricDenPoly (activeSupport w) s w).eval z = 0 := by rfl

/-- Characterization of `Papers.arxiv_2305_03677.HasBadPoleInOpenDisk`. -/
@[simp, grind =]
theorem hasBadPoleInOpenDisk_iff {m : ℕ} {s w : Fin m → ℂ} :
    HasBadPoleInOpenDisk s w ↔
      ∃ z ∈ ball (0 : ℂ) 1, (barycentricDenPoly (activeSupport w) s w).eval z = 0 := Iff.rfl

/-- Root of active-support `barycentricDenPoly` on `sphere (0 : ℂ) 1` (`mero = true`). -/
def HasBadPoleOnCircle {m : ℕ} (s w : Fin m → ℂ) : Prop :=
  ∃ z ∈ sphere (0 : ℂ) 1, (barycentricDenPoly (activeSupport w) s w).eval z = 0

/-- Definitional expansion of `Papers.arxiv_2305_03677.HasBadPoleOnCircle`. -/
theorem hasBadPoleOnCircle_def {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleOnCircle s w =
      ∃ z ∈ sphere (0 : ℂ) 1, (barycentricDenPoly (activeSupport w) s w).eval z = 0 := by rfl

/-- Characterization of `Papers.arxiv_2305_03677.HasBadPoleOnCircle`. -/
@[simp, grind =]
theorem hasBadPoleOnCircle_iff {m : ℕ} {s w : Fin m → ℂ} :
    HasBadPoleOnCircle s w ↔
      ∃ z ∈ sphere (0 : ℂ) 1, (barycentricDenPoly (activeSupport w) s w).eval z = 0 := Iff.rfl

/-- A closed-disk bad pole lies either in the open unit disk or on the unit circle. -/
theorem hasBadPoleInClosedDisk_iff_open_or_circle {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleInClosedDisk s w ↔ HasBadPoleInOpenDisk s w ∨ HasBadPoleOnCircle s w := by
  simp only [hasBadPoleInClosedDisk_iff, hasBadPoleInOpenDisk_iff, hasBadPoleOnCircle_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, h0⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · exact Or.inl ⟨z, mem_ball_zero_iff.mpr hlt, h0⟩
    · exact Or.inr ⟨z, mem_sphere_zero_iff_norm.mpr heq, h0⟩
  · rintro (⟨z, hz, h0⟩ | ⟨z, hz, h0⟩)
    · exact ⟨z, ball_subset_closedBall hz, h0⟩
    · exact ⟨z, sphere_subset_closedBall hz, h0⟩

/-- `aaaz` `mero`-selected bad-pole predicate: `HasBadPoleOnCircle` if `mero = true`, and
`HasBadPoleInClosedDisk` if `mero = false`. -/
def HasBadPole (mero : Bool) {m : ℕ} (s w : Fin m → ℂ) : Prop :=
  if mero then HasBadPoleOnCircle s w else HasBadPoleInClosedDisk s w

/-- Definitional expansion of `Papers.arxiv_2305_03677.HasBadPole`. -/
theorem hasBadPole_def (mero : Bool) {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPole mero s w =
      if mero then HasBadPoleOnCircle s w else HasBadPoleInClosedDisk s w := by rfl

/-- When `mero = false`, `HasBadPole false` coincides with `HasBadPoleInClosedDisk`. -/
@[simp, grind =]
theorem hasBadPole_false_iff {m : ℕ} {s w : Fin m → ℂ} :
    HasBadPole false s w ↔ HasBadPoleInClosedDisk s w := by simp [hasBadPole_def]

/-- When `mero = true`, `HasBadPole true` coincides with `HasBadPoleOnCircle`. -/
@[simp, grind =]
theorem hasBadPole_true_iff {m : ℕ} {s w : Fin m → ℂ} :
    HasBadPole true s w ↔ HasBadPoleOnCircle s w := by simp [hasBadPole_def]

/-- The zero weight vector always satisfies `HasBadPoleInClosedDisk`. -/
theorem hasBadPoleInClosedDisk_zero_weights {m : ℕ} (s : Fin m → ℂ) :
    HasBadPoleInClosedDisk s 0 :=
  ⟨0, mem_closedBall_self zero_le_one, by simp [activeSupport_zero]⟩

/-- The zero weight vector always satisfies `HasBadPoleInOpenDisk`. -/
theorem hasBadPoleInOpenDisk_zero_weights {m : ℕ} (s : Fin m → ℂ) :
    HasBadPoleInOpenDisk s 0 :=
  ⟨0, mem_ball_self zero_lt_one, by simp [activeSupport_zero]⟩

/-- The zero weight vector always satisfies `HasBadPoleOnCircle`. -/
theorem hasBadPoleOnCircle_zero_weights {m : ℕ} (s : Fin m → ℂ) :
    HasBadPoleOnCircle s 0 :=
  ⟨1, by simp, by simp [activeSupport_zero]⟩

/-- Absence of closed-disk bad poles forces nonzero weights and nonempty active support. -/
theorem w_ne_zero_of_not_hasBadPoleInClosedDisk {m : ℕ} {s w : Fin m → ℂ}
    (hpole : ¬ HasBadPoleInClosedDisk s w) : w ≠ 0 ∧ (activeSupport w).Nonempty :=
  have hw : w ≠ 0 := fun h0 ↦ hpole (h0 ▸ hasBadPoleInClosedDisk_zero_weights s)
  ⟨hw, activeSupport_nonempty_of_ne_zero hw⟩

/-- Absence of unit-circle bad poles forces nonzero weights and nonempty active support. -/
theorem w_ne_zero_of_not_hasBadPoleOnCircle {m : ℕ} {s w : Fin m → ℂ}
    (hpole : ¬ HasBadPoleOnCircle s w) : w ≠ 0 ∧ (activeSupport w).Nonempty :=
  have hw : w ≠ 0 := fun h0 ↦ hpole (h0 ▸ hasBadPoleOnCircle_zero_weights s)
  ⟨hw, activeSupport_nonempty_of_ne_zero hw⟩

/-- Absence of `mero`-selected bad poles forces nonzero weights and nonempty active support. -/
theorem w_ne_zero_of_not_hasBadPole (mero : Bool) {m : ℕ} {s w : Fin m → ℂ}
    (hpole : ¬ HasBadPole mero s w) : w ≠ 0 ∧ (activeSupport w).Nonempty := by
  cases mero with
  | false => exact w_ne_zero_of_not_hasBadPoleInClosedDisk (by simpa using hpole)
  | true => exact w_ne_zero_of_not_hasBadPoleOnCircle (by simpa using hpole)

/-- Every weight of `circleInitWeights` is nonzero, so `activeSupport circleInitWeights = univ`. -/
theorem activeSupport_circleInitWeights : activeSupport circleInitWeights = Finset.univ := by
  ext j; fin_cases j <;> simp [circleInitWeights_def]

private lemma exists_activeDen_eq_zero_det {m : ℕ} (s w : Fin m → ℂ) (S : Set ℂ) :
    (∃ z ∈ S, (barycentricDenPoly (activeSupport w) s w).eval z = 0) ↔
      ∃ z ∈ S, (z • barycentricArrowheadMass (activeSupport w).card ℂ -
        barycentricArrowheadMatrix (s ∘ activeSupportEmb w)
          (w ∘ activeSupportEmb w)).det = 0 := by
  simp only [← barycentricDenPoly_activeSupport,
    det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_eq_zero_iff]

private lemma exists_activeDen_eq_zero_eig {m : ℕ} (s w : Fin m → ℂ) (S : Set ℂ) :
    (∃ z ∈ S, (barycentricDenPoly (activeSupport w) s w).eval z = 0) ↔
      ∃ z ∈ S, ∃ v : Fin ((activeSupport w).card + 1) → ℂ, v ≠ 0 ∧
        barycentricArrowheadMatrix (s ∘ activeSupportEmb w)
          (w ∘ activeSupportEmb w) *ᵥ v =
          z • (barycentricArrowheadMass (activeSupport w).card ℂ *ᵥ v) := by
  simp only [← barycentricDenPoly_activeSupport,
    exists_barycentricArrowheadMatrix_mulVec_eq_smul_iff]

/-- Active-weight arrowhead-pencil determinant characterization of `HasBadPoleInClosedDisk`. -/
theorem hasBadPoleInClosedDisk_iff_arrowhead_det {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleInClosedDisk s w ↔
      let m' := (activeSupport w).card; let e := activeSupportEmb w
      ∃ z ∈ closedBall (0 : ℂ) 1,
        (z • barycentricArrowheadMass m' ℂ -
          barycentricArrowheadMatrix (s ∘ e) (w ∘ e)).det = 0 :=
  exists_activeDen_eq_zero_det s w _

/-- Active-weight arrowhead-pencil eigenvector characterization of `HasBadPoleInClosedDisk`. -/
theorem hasBadPoleInClosedDisk_iff_arrowhead_eigenvector {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleInClosedDisk s w ↔
      let m' := (activeSupport w).card; let e := activeSupportEmb w
      ∃ z ∈ closedBall (0 : ℂ) 1, ∃ v : Fin (m' + 1) → ℂ, v ≠ 0 ∧
        barycentricArrowheadMatrix (s ∘ e) (w ∘ e) *ᵥ v =
          z • (barycentricArrowheadMass m' ℂ *ᵥ v) :=
  exists_activeDen_eq_zero_eig s w _

/-- Active-weight arrowhead-pencil determinant characterization of `HasBadPoleInOpenDisk`. -/
theorem hasBadPoleInOpenDisk_iff_arrowhead_det {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleInOpenDisk s w ↔
      let m' := (activeSupport w).card; let e := activeSupportEmb w
      ∃ z ∈ ball (0 : ℂ) 1,
        (z • barycentricArrowheadMass m' ℂ -
          barycentricArrowheadMatrix (s ∘ e) (w ∘ e)).det = 0 :=
  exists_activeDen_eq_zero_det s w _

/-- Active-weight arrowhead-pencil eigenvector characterization of `HasBadPoleInOpenDisk`. -/
theorem hasBadPoleInOpenDisk_iff_arrowhead_eigenvector {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleInOpenDisk s w ↔
      let m' := (activeSupport w).card; let e := activeSupportEmb w
      ∃ z ∈ ball (0 : ℂ) 1, ∃ v : Fin (m' + 1) → ℂ, v ≠ 0 ∧
        barycentricArrowheadMatrix (s ∘ e) (w ∘ e) *ᵥ v =
          z • (barycentricArrowheadMass m' ℂ *ᵥ v) :=
  exists_activeDen_eq_zero_eig s w _

/-- Active-weight arrowhead-pencil determinant characterization of `HasBadPoleOnCircle`. -/
theorem hasBadPoleOnCircle_iff_arrowhead_det {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleOnCircle s w ↔
      let m' := (activeSupport w).card; let e := activeSupportEmb w
      ∃ z ∈ sphere (0 : ℂ) 1,
        (z • barycentricArrowheadMass m' ℂ -
          barycentricArrowheadMatrix (s ∘ e) (w ∘ e)).det = 0 :=
  exists_activeDen_eq_zero_det s w _

/-- Active-weight arrowhead-pencil eigenvector characterization of `HasBadPoleOnCircle`. -/
theorem hasBadPoleOnCircle_iff_arrowhead_eigenvector {m : ℕ} (s w : Fin m → ℂ) :
    HasBadPoleOnCircle s w ↔
      let m' := (activeSupport w).card; let e := activeSupportEmb w
      ∃ z ∈ sphere (0 : ℂ) 1, ∃ v : Fin (m' + 1) → ℂ, v ≠ 0 ∧
        barycentricArrowheadMatrix (s ∘ e) (w ∘ e) *ᵥ v =
          z • (barycentricArrowheadMass m' ℂ *ᵥ v) :=
  exists_activeDen_eq_zero_eig s w _

/-- Negative witness: `circleInitNodes`, `circleInitWeights` has no closed-disk bad poles. -/
theorem not_hasBadPoleInClosedDisk_circleInit :
    ¬ HasBadPoleInClosedDisk circleInitNodes circleInitWeights := by
  rintro ⟨z, -, hz⟩
  rw [activeSupport_circleInitWeights] at hz
  exact (eval_clearedDenomPoly_circleInit z).2 hz

/-- Separating witness between `mero = false` and `mero = true`: `s = ![1, -1]`, `w = ![1, 1]` has
a pole at `0 ∈ ball 0 1` and no pole on `sphere 0 1`. -/
theorem interior_pole_mero_separation_witness :
    HasBadPoleInOpenDisk ![1, (-1 : ℂ)] ![1, (1 : ℂ)] ∧
      HasBadPoleInClosedDisk ![1, (-1 : ℂ)] ![1, (1 : ℂ)] ∧
      ¬ HasBadPoleOnCircle ![1, (-1 : ℂ)] ![1, (1 : ℂ)] := by
  have hsupp : activeSupport (![1, (1 : ℂ)]) = Finset.univ := by
    ext j; fin_cases j <;> simp
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hden : ∀ z : ℂ,
      (barycentricDenPoly (activeSupport ![1, (1 : ℂ)]) ![1, (-1 : ℂ)]
        ![1, (1 : ℂ)]).eval z = 2 * z := fun z ↦ by
    rw [hsupp, barycentricDenPoly_def, Fin.sum_univ_two, herase0, herase1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Finset.prod_singleton, Polynomial.eval_sub, Polynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  refine ⟨⟨0, mem_ball_self zero_lt_one, by simp [hden]⟩,
    ⟨0, mem_closedBall_self zero_le_one, by simp [hden]⟩, ?_⟩
  rintro ⟨z, hz, h0⟩; rw [hden] at h0
  rcases mul_eq_zero.mp h0 with h2 | rfl
  · norm_num at h2
  · simp at hz

/-- Circle-pole witness: `s = ![1, -1, I]`, `w = ![1, I, 0]` has `activeSupport w = {0, 1}` and
pole at `I ∈ sphere 0 1`, while `s' = ![1, -1]`, `w' = ![0, 1]` has `activeSupport w' = {1}` and
is pole-free even though its unpruned `Finset.univ` denominator vanishes at `1`. -/
theorem circle_pole_witness :
    let s : Fin 3 → ℂ := ![1, (-1 : ℂ), Complex.I]
    let w : Fin 3 → ℂ := ![1, Complex.I, 0]
    let s' : Fin 2 → ℂ := ![1, (-1 : ℂ)]
    let w' : Fin 2 → ℂ := ![0, (1 : ℂ)]
    (activeSupport w = {0, 1} ∧
      (barycentricDenPoly (activeSupport w) s w).eval Complex.I = 0 ∧
      HasBadPoleOnCircle s w ∧ HasBadPoleInClosedDisk s w ∧ ¬ HasBadPoleInOpenDisk s w) ∧
      (activeSupport w' = {1} ∧ ¬ HasBadPoleInClosedDisk s' w' ∧
        (barycentricDenPoly Finset.univ s' w').eval 1 = 0) := by
  dsimp only
  let s : Fin 3 → ℂ := ![1, (-1 : ℂ), Complex.I]
  let w : Fin 3 → ℂ := ![1, Complex.I, 0]
  let s' : Fin 2 → ℂ := ![1, (-1 : ℂ)]
  let w' : Fin 2 → ℂ := ![0, (1 : ℂ)]
  have hsupp : activeSupport w = {0, 1} := by
    ext j; fin_cases j <;> simp [w, Complex.I_ne_zero]
  have he0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have he1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  have hden : ∀ z : ℂ,
      (barycentricDenPoly (activeSupport w) s w).eval z =
        (1 + Complex.I) * z + (1 - Complex.I) := fun z ↦ by
    rw [hsupp, barycentricDenPoly_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), he0, he1]
    simp [s, w]; ring
  have hdenI : (barycentricDenPoly (activeSupport w) s w).eval Complex.I = 0 := by
    rw [hden]; linear_combination Complex.I_sq
  have hno_open : ¬ HasBadPoleInOpenDisk s w := by
    rintro ⟨z, hz, h0⟩; rw [hden] at h0
    have h1I : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; norm_num at hre
    have hzI : z = Complex.I := mul_left_cancel₀ h1I (by linear_combination h0 - Complex.I_sq)
    subst hzI; simp at hz
  have hsupp' : activeSupport w' = {1} := by ext j; fin_cases j <;> simp [w']
  have hgood' : ¬ HasBadPoleInClosedDisk s' w' := by
    rintro ⟨z, -, h0⟩
    rw [hsupp', barycentricDenPoly_singleton, Polynomial.eval_C] at h0
    norm_num [w'] at h0
  have huniv' : (barycentricDenPoly Finset.univ s' w').eval 1 = 0 := by
    have h01 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have h10 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [barycentricDenPoly_def, Fin.sum_univ_two, h01, h10]; simp [s', w']
  exact ⟨⟨hsupp, hdenI, ⟨Complex.I, by simp, hdenI⟩, ⟨Complex.I, by simp, hdenI⟩, hno_open⟩,
    ⟨hsupp', hgood', huniv'⟩⟩

/-- Equivalent pointwise nonvanishing form of `¬ HasBadPoleInClosedDisk s w`. -/
theorem forall_closedBall_clearedDenomPoly_ne_zero {m : ℕ} {s w : Fin m → ℂ}
    (hpole : ¬ HasBadPoleInClosedDisk s w) :
    ∀ z ∈ closedBall (0 : ℂ) 1, (barycentricDenPoly (activeSupport w) s w).eval z ≠ 0 :=
  fun z hz h0 ↦ hpole ⟨z, hz, h0⟩

/-- **`mero = false` `Complex.DiskAlgebra` bridge**: every barycentric rational function with no
bad pole in `closedBall 0 1` defines an element of `Complex.DiskAlgebra`. -/
noncomputable def barycentricDiskAlgebra {m : ℕ} (s w f : Fin m → ℂ)
    (hpole : ¬ HasBadPoleInClosedDisk s w) : Complex.DiskAlgebra :=
  Complex.diskRational (barycentricNumPoly (activeSupport w) s w f)
    (barycentricDenPoly (activeSupport w) s w)
    (forall_closedBall_clearedDenomPoly_ne_zero hpole)

/-- Definitional expansion of `Papers.arxiv_2305_03677.barycentricDiskAlgebra`. -/
theorem barycentricDiskAlgebra_def {m : ℕ} (s w f : Fin m → ℂ)
    (hpole : ¬ HasBadPoleInClosedDisk s w) :
    barycentricDiskAlgebra s w f hpole =
      Complex.diskRational (barycentricNumPoly (activeSupport w) s w f)
        (barycentricDenPoly (activeSupport w) s w)
        (forall_closedBall_clearedDenomPoly_ne_zero hpole) := by rfl

/-- Pointwise agreement on `closedBall 0 1` between `barycentricDiskAlgebra` and
`barycentricPolyQuot`. -/
@[simp, grind =]
theorem coe_barycentricDiskAlgebra_apply {m : ℕ} (s w f : Fin m → ℂ)
    (hpole : ¬ HasBadPoleInClosedDisk s w) (z : closedBall (0 : ℂ) 1) :
    (barycentricDiskAlgebra s w f hpole).1 z =
      barycentricPolyQuot (activeSupport w) s w f z.1 := by
  rw [barycentricDiskAlgebra_def, Complex.coe_diskRational_apply, barycentricPolyQuot_def]

/-- Boundary agreement on `UnitAddCircle` along `fourier (T := 1) 1`. -/
@[grind =]
theorem diskBoundary_barycentricDiskAlgebra_apply {m : ℕ} (s w f : Fin m → ℂ)
    (hpole : ¬ HasBadPoleInClosedDisk s w) (t : UnitAddCircle) :
    Complex.diskBoundary (barycentricDiskAlgebra s w f hpole) t =
      barycentricPolyQuot (activeSupport w) s w f (fourier (T := 1) 1 t) := by
  rw [barycentricDiskAlgebra_def, Complex.diskBoundary_diskRational_apply,
    barycentricPolyQuot_def]

/-- Every `mero = false` pole-free `m`-node barycentric rational approximant has diagonal type
`(m - 1, m - 1)` in `Complex.DiskAlgebra`. -/
theorem isDiskAnalyticRational_barycentric {m : ℕ} (s w f : Fin m → ℂ)
    (hpole : ¬ HasBadPoleInClosedDisk s w) :
    Complex.IsDiskAnalyticRational (m - 1) (m - 1) (barycentricDiskAlgebra s w f hpole) := by
  rw [Complex.isDiskAnalyticRational_iff]
  have hcard : (activeSupport w).card - 1 ≤ m - 1 :=
    Nat.sub_le_sub_right (by simpa using Finset.card_le_univ (activeSupport w)) 1
  exact ⟨barycentricNumPoly (activeSupport w) s w f, barycentricDenPoly (activeSupport w) s w,
    forall_closedBall_clearedDenomPoly_ne_zero hpole,
    (barycentricNumPoly_natDegree_le (activeSupport w) s w f).trans hcard,
    (barycentricDenPoly_natDegree_le (activeSupport w) s w).trans hcard, rfl⟩

/-- **Trefethen's `≥ 2m - 1` winding near-optimality sandwich** for `mero = false` barycentric
rational approximants (`m ≥ 1`). -/
theorem barycentric_sInf_norm_sub_le_bestDiskRationalError_diagonal {m : ℕ} (hm : 1 ≤ m)
    {s w y : Fin m → ℂ} (hpole : ¬ HasBadPoleInClosedDisk s w) {f : C(UnitAddCircle, ℂ)}
    (hw : 2 * (m : ℤ) - 1 ≤
      TauCeti.circleWindingNumber (f - Complex.diskBoundary (barycentricDiskAlgebra s w y hpole))) :
    0 < sInf (Set.range fun t : UnitAddCircle ↦
          ‖f t - barycentricPolyQuot (activeSupport w) s w y (fourier (T := 1) 1 t)‖) ∧
      sInf (Set.range fun t : UnitAddCircle ↦
          ‖f t - barycentricPolyQuot (activeSupport w) s w y (fourier (T := 1) 1 t)‖) ≤
        Complex.bestDiskRationalError (m - 1) (m - 1) f ∧
      Complex.bestDiskRationalError (m - 1) (m - 1) f ≤
        ‖f - Complex.diskBoundary (barycentricDiskAlgebra s w y hpole)‖ := by
  simpa only [ContinuousMap.sub_apply, diskBoundary_barycentricDiskAlgebra_apply] using
    Complex.sInf_norm_sub_le_bestDiskRationalError_diagonal hm
      (isDiskAnalyticRational_barycentric s w y hpole) hw

/-- **Circular-error global optimality** for `mero = false` barycentric rational approximants. -/
theorem barycentric_bestDiskRationalError_eq_of_forall_norm_sub_eq {m : ℕ} (hm : 1 ≤ m)
    {s w y : Fin m → ℂ} (hpole : ¬ HasBadPoleInClosedDisk s w) {f : C(UnitAddCircle, ℂ)} {E : ℝ}
    (hw : 2 * (m : ℤ) - 1 ≤
      TauCeti.circleWindingNumber (f - Complex.diskBoundary (barycentricDiskAlgebra s w y hpole)))
    (hcirc : ∀ t : UnitAddCircle,
      ‖f t - barycentricPolyQuot (activeSupport w) s w y (fourier (T := 1) 1 t)‖ = E) :
    Complex.bestDiskRationalError (m - 1) (m - 1) f = E ∧
      ‖f - Complex.diskBoundary (barycentricDiskAlgebra s w y hpole)‖ =
        Complex.bestDiskRationalError (m - 1) (m - 1) f :=
  Complex.bestDiskRationalError_eq_of_forall_norm_sub_eq
    (isDiskAnalyticRational_barycentric s w y hpole) (by omega) fun t ↦ by
      simpa only [ContinuousMap.sub_apply, diskBoundary_barycentricDiskAlgebra_apply] using hcirc t

/-- **Near-circularity suboptimality ratio bound** for `mero = false` barycentric approximants. -/
theorem barycentric_div_bestDiskRationalError_le_of_norm_sub_bounds {m : ℕ} (hm : 1 ≤ m)
    {s w y : Fin m → ℂ} (hpole : ¬ HasBadPoleInClosedDisk s w) {f : C(UnitAddCircle, ℂ)}
    {E_min E_max : ℝ}
    (hw : 2 * (m : ℤ) - 1 ≤
      TauCeti.circleWindingNumber (f - Complex.diskBoundary (barycentricDiskAlgebra s w y hpole)))
    (hmin_pos : 0 < E_min)
    (hmin : ∀ t : UnitAddCircle,
      E_min ≤ ‖f t - barycentricPolyQuot (activeSupport w) s w y (fourier (T := 1) 1 t)‖)
    (hmax : ‖f - Complex.diskBoundary (barycentricDiskAlgebra s w y hpole)‖ ≤ E_max) :
    0 < Complex.bestDiskRationalError (m - 1) (m - 1) f ∧
      ‖f - Complex.diskBoundary (barycentricDiskAlgebra s w y hpole)‖ /
        Complex.bestDiskRationalError (m - 1) (m - 1) f ≤ E_max / E_min :=
  Complex.div_bestDiskRationalError_le_of_norm_sub_bounds
    (isDiskAnalyticRational_barycentric s w y hpole) (by omega) hmin_pos (fun t ↦ by
      simpa only [ContinuousMap.sub_apply, diskBoundary_barycentricDiskAlgebra_apply] using hmin t)
    hmax

/-- When `¬ HasBadPoleInClosedDisk s w` (`mero = false`),
`barycentricPolyQuot (activeSupport w) s w f` is analytic near `closedBall 0 1`. -/
theorem analyticOnNhd_eval_of_not_hasBadPoleInClosedDisk {m : ℕ} {s w : Fin m → ℂ}
    (hpole : ¬ HasBadPoleInClosedDisk s w) (f : Fin m → ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧ closedBall (0 : ℂ) 1 ⊆ U ∧
      AnalyticOnNhd ℂ (barycentricPolyQuot (activeSupport w) s w f) U :=
  ⟨{z : ℂ | (barycentricDenPoly (activeSupport w) s w).eval z ≠ 0},
    isOpen_ne.preimage (barycentricDenPoly (activeSupport w) s w).continuous,
    forall_closedBall_clearedDenomPoly_ne_zero hpole,
    fun _ hz ↦ analyticAt_barycentricPolyQuot f hz⟩

/-- When `¬ HasBadPoleOnCircle s w` (`mero = true`),
`barycentricPolyQuot (activeSupport w) s w f` is analytic near `sphere 0 1`. -/
theorem analyticOnNhd_eval_of_not_hasBadPoleOnCircle {m : ℕ} {s w : Fin m → ℂ}
    (hpole : ¬ HasBadPoleOnCircle s w) (f : Fin m → ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧ sphere (0 : ℂ) 1 ⊆ U ∧
      AnalyticOnNhd ℂ (barycentricPolyQuot (activeSupport w) s w f) U :=
  ⟨{z : ℂ | (barycentricDenPoly (activeSupport w) s w).eval z ≠ 0},
    isOpen_ne.preimage (barycentricDenPoly (activeSupport w) s w).continuous,
    fun z hz h0 ↦ hpole ⟨z, hz, h0⟩,
    fun _ hz ↦ analyticAt_barycentricPolyQuot f hz⟩

/-- Best-accepted iterate index maintained by `aaaz` starting from the pole-free fallback `0`. -/
noncomputable def aaazBestIdx (accept : ℕ → Prop) [DecidablePred accept] (err : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := aaazBestIdx accept err k
    if accept (k + 1) ∧ err (k + 1) ≤ err prev then k + 1 else prev

/-- Definitional recursion formula for `Papers.arxiv_2305_03677.aaazBestIdx`. -/
theorem aaazBestIdx_def (accept : ℕ → Prop) [DecidablePred accept] (err : ℕ → ℝ) (N : ℕ) :
    aaazBestIdx accept err N =
      match N with
      | 0 => 0
      | k + 1 =>
        if accept (k + 1) ∧ err (k + 1) ≤ err (aaazBestIdx accept err k) then k + 1
        else aaazBestIdx accept err k := by
  cases N <;> rfl

/-- Definitional base case of `Papers.arxiv_2305_03677.aaazBestIdx`. -/
@[simp, grind =]
theorem aaazBestIdx_zero (accept : ℕ → Prop) [DecidablePred accept] (err : ℕ → ℝ) :
    aaazBestIdx accept err 0 = 0 := by rfl

/-- Definitional step case of `Papers.arxiv_2305_03677.aaazBestIdx`. -/
theorem aaazBestIdx_succ (accept : ℕ → Prop) [DecidablePred accept] (err : ℕ → ℝ) (k : ℕ) :
    aaazBestIdx accept err (k + 1) =
      if accept (k + 1) ∧ err (k + 1) ≤ err (aaazBestIdx accept err k) then k + 1
      else aaazBestIdx accept err k := by rfl

/-- Loop invariant: if `accept 0` holds, `accept (aaazBestIdx accept err N)` holds for all `N`. -/
theorem aaazBestIdx_accept {accept : ℕ → Prop} [DecidablePred accept] (err : ℕ → ℝ)
    (h0 : accept 0) (N : ℕ) :
    accept (aaazBestIdx accept err N) := by
  induction N with
  | zero => exact h0
  | succ k ih => rw [aaazBestIdx_succ]; split_ifs with h; exacts [h.1, ih]

/-- The tracked error `N ↦ err (aaazBestIdx accept err N)` is monotonically nonincreasing. -/
theorem aaazBestIdx_err_antitone (accept : ℕ → Prop) [DecidablePred accept] (err : ℕ → ℝ) :
    Antitone (fun N ↦ err (aaazBestIdx accept err N)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [aaazBestIdx_succ]; split_ifs with h; exacts [h.2, le_rfl]

/-- Optimality among accepted iterates up to step `N`. -/
theorem aaazBestIdx_err_le_of_accept {accept : ℕ → Prop} [DecidablePred accept] (err : ℕ → ℝ)
    {k N : ℕ} (hk : accept k) (hkn : k ≤ N) :
    err (aaazBestIdx accept err N) ≤ err k := by
  have hstep : err (aaazBestIdx accept err k) ≤ err k := by
    cases k with
    | zero => exact le_rfl
    | succ j =>
      rw [aaazBestIdx_succ]; split_ifs with h
      · exact le_rfl
      · by_contra hgt; exact h ⟨hk, (not_le.mp hgt).le⟩
  exact (aaazBestIdx_err_antitone accept err hkn).trans hstep

/-- **`aaaz` `mero = false` pole-free termination invariant**: starting from a closed-disk pole-free
initial fallback, the returned iterate at any step `N` is pole-free in `closedBall 0 1`. -/
theorem not_hasBadPoleInClosedDisk_aaazBestIdx {m : ℕ → ℕ}
    (s w : ∀ k : ℕ, Fin (m k) → ℂ) (err : ℕ → ℝ)
    [DecidablePred fun k ↦ ¬ HasBadPole false (s k) (w k)]
    (h0 : ¬ HasBadPoleInClosedDisk (s 0) (w 0)) (N : ℕ) :
    ¬ HasBadPoleInClosedDisk (s (aaazBestIdx (fun k ↦ ¬ HasBadPole false (s k) (w k)) err N))
      (w (aaazBestIdx (fun k ↦ ¬ HasBadPole false (s k) (w k)) err N)) := by
  simpa only [hasBadPole_false_iff] using
    aaazBestIdx_accept (accept := fun k ↦ ¬ HasBadPole false (s k) (w k)) err
      (by simpa only [hasBadPole_false_iff] using h0) N

end DiskPoleFilteringAndTrefethen

end Papers.arxiv_2305_03677
