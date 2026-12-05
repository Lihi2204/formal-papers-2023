/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Rational deformations of the
   set of multiple zeta-star values", arXiv:2309.10259v1, https://arxiv.org/abs/2309.10259v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.QuantitativeSard.SharpExamples
public import PaperLib.Dynamics.ConformalIFS.HausdorffDim
public import PaperLib.MeasureTheory.Geometric.OneLipschitzContent
public import Papers.arxiv_2309_10259.BinaryEncoding

import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# Cantor Set Properties and Hausdorff Dimension

Hausdorff content and dimension foundations, Euclidean countable and unit-cube dimension examples,
bi-Lipschitz invariance of Hausdorff dimension via `BiLipschitzOnWith`, generalized Cantor sets
$C_{1/m}$ and $C_{1/m}^b$ with sequence encoding on $C_{1/m} \setminus C_{1/m}^b$, and the
golden-ratio Hausdorff dimension of the Cantor set $E_2$ via a countable conformal iterated
function system, supporting `arXiv:2309.10259v1` (Section 2, Lemma 3.5,
Theorem 1.1(iii), and Lemma 4.4 / Theorem 1.2).

## Main declarations

- **Hausdorff content and dimension (`Section 2`)**:
  `MultipleZeta.RationalDeformation.hausdorffContent_zero_eq_zero_iff`,
  `MultipleZeta.RationalDeformation.hausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero`,
  `MultipleZeta.RationalDeformation.dimH_eq_iInf_hausdorffContent`,
  `MultipleZeta.RationalDeformation.dimH_eq_iInf_real_hausdorffContent`.
- **Euclidean examples and bi-Lipschitz invariance (Section 2, Theorem 1.1, Lemma 4.4)**:
  `MultipleZeta.RationalDeformation.hausdorffContent_countable_eq_zero`,
  `MultipleZeta.RationalDeformation.dimH_countable_euclidean`,
  `MultipleZeta.RationalDeformation.unitCube`,
  `MultipleZeta.RationalDeformation.unitCube_def`,
  `MultipleZeta.RationalDeformation.mem_unitCube_iff`,
  `MultipleZeta.RationalDeformation.dimH_unitCube_euclidean`,
  `MultipleZeta.RationalDeformation.biLipschitzOnWith_of_dist_bounds`,
  `MultipleZeta.RationalDeformation.dimH_image_of_biLipschitzOnWith`,
  `MultipleZeta.RationalDeformation.dimH_eq_of_biLipschitzOnWith_bijOn`.
- **Generalized Cantor sets $C_{1/m}$, $C_{1/m}^b$, and $C_{1/m} \setminus C_{1/m}^b$**:
  `MultipleZeta.RationalDeformation.cantorSetGen`,
  `MultipleZeta.RationalDeformation.cantorSetGen_def`,
  `MultipleZeta.RationalDeformation.mem_cantorSetGen_iff`,
  `MultipleZeta.RationalDeformation.cantorSetGenFinite`,
  `MultipleZeta.RationalDeformation.cantorSetGenFinite_def`,
  `MultipleZeta.RationalDeformation.mem_cantorSetGenFinite_iff`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_def`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_apply`,
  `MultipleZeta.RationalDeformation.cantorSetGen_eq_selfSimilarCantorSet`,
  `MultipleZeta.RationalDeformation.cantorSetGen_subset_Icc`,
  `MultipleZeta.RationalDeformation.isCompact_cantorSetGen`,
  `MultipleZeta.RationalDeformation.isClosed_cantorSetGen`,
  `MultipleZeta.RationalDeformation.isTotallyDisconnected_cantorSetGen`,
  `MultipleZeta.RationalDeformation.dimH_cantorSetGen`,
  `MultipleZeta.RationalDeformation.cantorSetGenFinite_subset_cantorSetGen`,
  `MultipleZeta.RationalDeformation.countable_cantorSetGenFinite`,
  `MultipleZeta.RationalDeformation.dimH_cantorSetGenFinite`,
  `MultipleZeta.RationalDeformation.summable_cantorSeriesEval`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_split`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_succ_shift`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_pos_of_mem`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_le_one_of_mem`,
  `MultipleZeta.RationalDeformation.cantorSetGen_sdiff_finite_eq`,
  `MultipleZeta.RationalDeformation.cantorSetGen_sdiff_finite_eq_setOf`,
  `MultipleZeta.RationalDeformation.dimH_cantorSetGen_sdiff_finite`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_sub_bounds`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_lt_cantorSeriesEval_iff`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_injOn`,
  `MultipleZeta.RationalDeformation.cantorSeriesInv`,
  `MultipleZeta.RationalDeformation.cantorSeriesInv_def`,
  `MultipleZeta.RationalDeformation.cantorSeriesInv_mem_infIndexSet`,
  `MultipleZeta.RationalDeformation.cantorSeriesEval_cantorSeriesInv`,
  `MultipleZeta.RationalDeformation.cantorSeriesInv_cantorSeriesEval`,
  `MultipleZeta.RationalDeformation.biLipschitzOnWith_of_cantorSeriesEval_bounds`,
  `MultipleZeta.RationalDeformation.dimH_image_of_cantorSeriesEval_bounds`.
- **Cantor set $E_2$ and golden-ratio dimension (Lemma 3.5, Theorem 1.1(iii))**:
  `MultipleZeta.RationalDeformation.cantorSetE2`,
  `MultipleZeta.RationalDeformation.cantorSetE2_def`,
  `MultipleZeta.RationalDeformation.mem_cantorSetE2_iff`,
  `MultipleZeta.RationalDeformation.cantorSetE2_eq`,
  `MultipleZeta.RationalDeformation.cantorE2Branch`,
  `MultipleZeta.RationalDeformation.cantorE2Branch_def`,
  `MultipleZeta.RationalDeformation.cantorE2Branch_apply`,
  `MultipleZeta.RationalDeformation.isConformalIFS_cantorE2`,
  `MultipleZeta.RationalDeformation.cantorSetE2_eq_limitSet`,
  `MultipleZeta.RationalDeformation.dimH_cantorSetE2`,
  `MultipleZeta.RationalDeformation.biLipschitzOnWith_of_tau_sub_bounds_ge_two`,
  `MultipleZeta.RationalDeformation.dimH_image_of_tau_sub_bounds_ge_two`.

## Source correspondence

In `main.tex`:
- **Section 2 (`lines 160–190`)**: Hausdorff content (`MeasureTheory.hausdorffContent`) and
  dimension (`dimH_eq_iInf_hausdorffContent`, `dimH_eq_iInf_real_hausdorffContent`), countable
  Euclidean sets (`dimH_countable_euclidean`, `hausdorffContent_countable_eq_zero`), Euclidean unit
  cube (`unitCube`, `dimH_unitCube_euclidean`), generalized Cantor sets $C_{1/m}$ (`cantorSetGen`,
  `isClosed_cantorSetGen`, `isTotallyDisconnected_cantorSetGen`, `dimH_cantorSetGen`) and
  $C_{1/m}^b$ (`cantorSetGenFinite`, `countable_cantorSetGenFinite`, `dimH_cantorSetGenFinite`).
- **Section 3 (`lines 386–407`, Lemma 3.5)**: $E_2$ (`cantorSetE2`, `cantorSetE2_eq`),
  countable conformal IFS (`cantorE2Branch`, `isConformalIFS_cantorE2`, `cantorSetE2_eq_limitSet`),
  and $\dim_{\mathrm{H}} E_2 = \log((1 + \sqrt{5})/2) / \log 2$ (`dimH_cantorSetE2`).
- **Section 3 (`lines 503–554`, Theorem 1.1(iii))**: bi-Lipschitz transfer from prefix bounds
  on $\widehat{\mathcal{T}}_2$ (`biLipschitzOnWith_of_tau_sub_bounds_ge_two`,
  `dimH_image_of_tau_sub_bounds_ge_two`).
- **Section 4 (`lines 663–722`, Lemma 4.4, Theorem 1.2)**: encoding of
  $C_{1/m} \setminus C_{1/m}^b$ (`cantorSetGen_sdiff_finite_eq`, `dimH_cantorSetGen_sdiff_finite`),
  gap estimates (`cantorSeriesEval_sub_bounds`), and bi-Lipschitz transfer
  (`biLipschitzOnWith_of_cantorSeriesEval_bounds`, `dimH_image_of_cantorSeriesEval_bounds`).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation

/-! ### Section 1: Hausdorff Content and Dimension Characterization -/

section HausdorffContentAPI

/-- At exponent `0`, `MeasureTheory.hausdorffContent 0 F = 0` holds if and only if `F = ∅`. -/
theorem hausdorffContent_zero_eq_zero_iff {X : Type*} [EMetricSpace X] {F : Set X} :
    MeasureTheory.hausdorffContent 0 F = 0 ↔ F = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ MeasureTheory.hausdorffContent_empty 0⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hlt : MeasureTheory.hausdorffContent 0 F < 1 := h ▸ zero_lt_one
  rw [MeasureTheory.hausdorffContent_def] at hlt
  obtain ⟨U, hlt'⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hcov, hsum⟩ := iInf_lt_iff.mp hlt'
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hx)
  have hterm : (1 : ℝ≥0∞) ≤ ⨆ _ : (U k).Nonempty, Metric.ediam (U k) ^ (0 : ℝ) := by
    have hne_k : (U k).Nonempty := ⟨x, hk⟩
    simp [hne_k]
  exact (hterm.trans (le_tsum
    (fun n ↦ ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ (0 : ℝ)) k)).not_gt hsum

/-- For `0 ≤ s`, vanishing of `MeasureTheory.hausdorffContent s F` is equivalent to vanishing of
the `s`-dimensional Hausdorff measure `μH[s] F`. -/
theorem hausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s) (F : Set X) :
    MeasureTheory.hausdorffContent s F = 0 ↔ μH[s] F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ nonpos_iff_eq_zero.mp
    ((MeasureTheory.hausdorffContent_le_hausdorffMeasure s F).trans_eq h)⟩
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [hausdorffContent_zero_eq_zero_iff.mp h, measure_empty]
  · rw [MeasureTheory.Measure.hausdorffMeasure_apply]
    refine nonpos_iff_eq_zero.mp (iSup₂_le fun r hr ↦ ?_)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hrpow : (0 : ℝ≥0∞) < r ^ s := by
      rcases eq_or_ne r ⊤ with rfl | hr_top
      · simp [ENNReal.top_rpow_of_pos hs_pos]
      · exact ENNReal.rpow_pos hr hr_top
    let δ : ℝ≥0∞ := min (ε : ℝ≥0∞) (r ^ s)
    have hδ : 0 < δ := lt_min (ENNReal.coe_pos.mpr hε) hrpow
    have hlt : MeasureTheory.hausdorffContent s F < δ := h ▸ hδ
    rw [MeasureTheory.hausdorffContent_def] at hlt
    obtain ⟨U, hlt'⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hcov, hsum⟩ := iInf_lt_iff.mp hlt'
    have hdiam : ∀ n : ℕ, Metric.ediam (U n) ≤ r := fun n ↦ by
      by_cases hne : (U n).Nonempty
      · have hle : Metric.ediam (U n) ^ s ≤ ∑' k, ⨆ _ : (U k).Nonempty, Metric.ediam (U k) ^ s := by
          have h1 : Metric.ediam (U n) ^ s = ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s := by
            simp [hne]
          exact h1 ▸ le_tsum (fun k ↦ ⨆ _ : (U k).Nonempty, Metric.ediam (U k) ^ s) n
        have hlt_pow : Metric.ediam (U n) ^ s < r ^ s :=
          (hle.trans_lt hsum).trans_le (min_le_right _ _)
        exact ((ENNReal.rpow_lt_rpow_iff hs_pos).mp hlt_pow).le
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.ediam_empty]
        exact zero_le
    have hle_sum : (∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) ≤ (ε : ℝ≥0∞) :=
      hsum.le.trans (min_le_left _ _)
    exact (iInf₂_le_of_le U hcov (iInf_le _ hdiam)).trans (hle_sum.trans le_add_self)

/-- Hausdorff dimension equals `⨅ (s : ℝ≥0) (_ : MeasureTheory.hausdorffContent s F = 0), s`. -/
theorem dimH_eq_iInf_hausdorffContent {X : Type*} [EMetricSpace X] (F : Set X) :
    dimH F = ⨅ (s : ℝ≥0) (_ : MeasureTheory.hausdorffContent (s : ℝ) F = 0), (s : ℝ≥0∞) := by
  borelize X
  rw [dimH_eq_iInf]
  exact iInf_congr fun s ↦ by
    rw [hausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero s.coe_nonneg]

/-- Hausdorff dimension equals the real infimum over `s ≥ 0` with zero `s`-dimensional Hausdorff
content: $\dim_{\mathrm{H}} F = \inf \{s \ge 0 : \mathcal{H}_\infty^s(F) = 0\}$. -/
theorem dimH_eq_iInf_real_hausdorffContent {X : Type*} [EMetricSpace X] (F : Set X) :
    dimH F =
      ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : MeasureTheory.hausdorffContent s F = 0), ENNReal.ofReal s := by
  rw [dimH_eq_iInf_hausdorffContent]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun s hs ↦ le_iInf fun hzero ↦ ?_
    have hzero' : MeasureTheory.hausdorffContent ((Real.toNNReal s : ℝ≥0) : ℝ) F = 0 := by
      rwa [Real.coe_toNNReal s hs]
    rw [← Real.coe_toNNReal s hs, ENNReal.ofReal_coe_nnreal]
    exact iInf₂_le (Real.toNNReal s) hzero'
  · refine le_iInf₂ fun s hs ↦ ?_
    have hle : (⨅ (r : ℝ) (_ : 0 ≤ r) (_ : MeasureTheory.hausdorffContent r F = 0),
        ENNReal.ofReal r) ≤ ENNReal.ofReal (s : ℝ) :=
      iInf₂_le_of_le (s : ℝ) s.coe_nonneg (iInf_le _ hs)
    simpa [ENNReal.ofReal_coe_nnreal] using hle

end HausdorffContentAPI

/-! ### Section 2: Countable Sets, Euclidean Unit Cube, and Bi-Lipschitz Invariance -/

section ExamplesAndBiLipschitz

/-- Every countable subset of an extended metric space has zero `s`-dimensional Hausdorff content
for every `s > 0`. -/
theorem hausdorffContent_countable_eq_zero {X : Type*} [EMetricSpace X] {s : ℝ} (hs : 0 < s)
    {F : Set X} (hF : F.Countable) :
    MeasureTheory.hausdorffContent s F = 0 := by
  have _ : Countable F := hF.to_subtype
  have hcov : F ⊆ ⋃ x : F, ({(x : X)} : Set X) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
  refine nonpos_iff_eq_zero.mp
    ((MeasureTheory.hausdorffContent_le_tsum_of_countable s hcov).trans_eq ?_)
  simp [ENNReal.zero_rpow_of_pos hs]

/-- Every countable subset of Euclidean space $\mathbb{R}^m$ has Hausdorff dimension $0$. -/
theorem dimH_countable_euclidean {m : ℕ} {F : Set (EuclideanSpace ℝ (Fin m))}
    (hF : F.Countable) : dimH F = 0 := by
  rw [dimH_eq_iInf_hausdorffContent]
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  have h0 : MeasureTheory.hausdorffContent (ε : ℝ) F = 0 :=
    hausdorffContent_countable_eq_zero (NNReal.coe_pos.mpr hε) hF
  exact (iInf₂_le ε h0).trans le_add_self

/-- The unit cube $[0, 1]^m \subseteq \mathbb{R}^m$. -/
def unitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional formula for `MultipleZeta.RationalDeformation.unitCube`. -/
theorem unitCube_def (m : ℕ) :
    unitCube m = {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `MultipleZeta.RationalDeformation.unitCube`. -/
@[simp, grind =]
theorem mem_unitCube_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ unitCube m ↔ ∀ i : Fin m, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The unit cube $[0, 1]^m \subseteq \mathbb{R}^m$ has Hausdorff dimension $m$. -/
theorem dimH_unitCube_euclidean (m : ℕ) : dimH (unitCube m) = m := by
  rw [unitCube_def]
  exact MeasureTheory.dimH_euclideanUnitCube m

/-- Constructor for `BiLipschitzOnWith` from positive real lower and upper distance scaling
constants `c₁, c₂ > 0`. -/
theorem biLipschitzOnWith_of_dist_bounds {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {S : Set X} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      c₁ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ c₂ * dist x y) :
    BiLipschitzOnWith (Real.toNNReal c₁⁻¹) (Real.toNNReal c₂) f S := by
  rw [biLipschitzOnWith_iff_dist, Real.coe_toNNReal _ (inv_nonneg.mpr hc₁.le),
    Real.coe_toNNReal _ hc₂.le]
  exact fun x hx y hy ↦ ⟨(le_inv_mul_iff₀ hc₁).mpr (h x hx y hy).1, (h x hx y hy).2⟩

/-- Bi-Lipschitz mappings between extended metric spaces preserve Hausdorff dimension:
`dimH (f '' S) = dimH S`. -/
theorem dimH_image_of_biLipschitzOnWith {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {K₁ K₂ : ℝ≥0} {f : X → Y} {S : Set X} (hf : BiLipschitzOnWith K₁ K₂ f S) :
    dimH (f '' S) = dimH S := by
  refine le_antisymm hf.lipschitzOnWith.dimH_image_le ?_
  have hanti : AntilipschitzWith K₁ (S.domRestrict f) :=
    (biLipschitzOnWith_iff_restrict.mp hf).antilipschitzWith
  calc
    dimH S = dimH ((Subtype.val : S → X) '' Set.univ) := by simp
    _ = dimH (Set.univ : Set S) := isometry_subtype_coe.dimH_image Set.univ
    _ ≤ dimH (S.domRestrict f '' Set.univ) := hanti.le_dimH_image Set.univ
    _ = dimH (f '' S) := by congr 1; ext y; simp [Set.domRestrict]

/-- Bi-Lipschitz bijections preserve Hausdorff dimension: if `BiLipschitzOnWith K₁ K₂ f S` and
`Set.BijOn f S T`, then `dimH T = dimH S`. -/
theorem dimH_eq_of_biLipschitzOnWith_bijOn {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {K₁ K₂ : ℝ≥0} {f : X → Y} {S : Set X} {T : Set Y}
    (hf : BiLipschitzOnWith K₁ K₂ f S) (hbij : Set.BijOn f S T) :
    dimH T = dimH S :=
  hbij.image_eq ▸ dimH_image_of_biLipschitzOnWith hf

private lemma biLipschitzOnWith_of_prefix_bounds {S : Set (ℕ → ℕ)}
    {eval f : (ℕ → ℕ) → ℝ} {inv : ℝ → (ℕ → ℕ)} {w : (ℕ → ℕ) → ℕ → ℝ}
    {e₁ e₂ c₁ c₂ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hinv_mem : ∀ x ∈ eval '' S, inv x ∈ S)
    (heval_inv : ∀ x ∈ eval '' S, eval (inv x) = x)
    (hw_nonneg : ∀ k r₀, 0 ≤ w k r₀)
    (heval_bd : ∀ k ∈ S, ∀ l ∈ S, ∀ r₀ : ℕ, (∀ i < r₀, k i = l i) → k r₀ < l r₀ →
      e₁ * w k r₀ ≤ eval k - eval l ∧ eval k - eval l ≤ e₂ * w k r₀)
    (hf_bd : ∀ k ∈ S, ∀ l ∈ S, ∀ r₀ : ℕ, (∀ i < r₀, k i = l i) → k r₀ < l r₀ →
      c₁ * w k r₀ ≤ f k - f l ∧ f k - f l ≤ c₂ * w k r₀) :
    BiLipschitzOnWith (Real.toNNReal (e₂ / c₁)) (Real.toNNReal (c₂ / e₁))
      (f ∘ inv) (eval '' S) := by
  have hpair : ∀ k l : ℕ → ℕ, k ∈ S → l ∈ S → RevLexGt k l →
      (c₁ / e₂) * dist (eval k) (eval l) ≤ dist (f k) (f l) ∧
        dist (f k) (f l) ≤ (c₂ / e₁) * dist (eval k) (eval l) := by
    rintro k l hk hl ⟨r₀, hpre, hlt⟩
    obtain ⟨he_lo, he_hi⟩ := heval_bd k hk l hl r₀ hpre hlt
    obtain ⟨hf_lo, hf_hi⟩ := hf_bd k hk l hl r₀ hpre hlt
    have hw0 := hw_nonneg k r₀
    have hde : dist (eval k) (eval l) = eval k - eval l := by
      rw [Real.dist_eq, abs_of_nonneg (le_trans (mul_nonneg he₁.le hw0) he_lo)]
    have hdf : dist (f k) (f l) = f k - f l := by
      rw [Real.dist_eq, abs_of_nonneg (le_trans (mul_nonneg hc₁.le hw0) hf_lo)]
    rw [hde, hdf]
    refine ⟨?_, ?_⟩
    · calc (c₁ / e₂) * (eval k - eval l) ≤ (c₁ / e₂) * (e₂ * w k r₀) :=
          mul_le_mul_of_nonneg_left he_hi (div_nonneg hc₁.le he₂.le)
        _ = c₁ * w k r₀ := by field_simp [he₂.ne']
        _ ≤ f k - f l := hf_lo
    · calc f k - f l ≤ c₂ * w k r₀ := hf_hi
        _ = (c₂ / e₁) * (e₁ * w k r₀) := by field_simp [he₁.ne']
        _ ≤ (c₂ / e₁) * (eval k - eval l) :=
          mul_le_mul_of_nonneg_left he_lo (div_nonneg hc₂.le he₁.le)
  have hbi := biLipschitzOnWith_of_dist_bounds (div_pos hc₁ he₂) (div_pos hc₂ he₁)
    fun x hx y hy ↦ by
      have hk := hinv_mem x hx
      have hl := hinv_mem y hy
      have hkx := heval_inv x hx
      have hly := heval_inv y hy
      rcases revLexGt_trichotomous (inv x) (inv y) with hgt | heq | hlt
      · simpa only [hkx, hly, Function.comp_apply] using hpair (inv x) (inv y) hk hl hgt
      · have hxy : x = y := by rw [← hkx, ← hly, heq]
        simp [hxy]
      · simpa only [hkx, hly, Function.comp_apply, dist_comm x y, dist_comm (f (inv x)) (f (inv y))]
          using hpair (inv y) (inv x) hl hk hlt
  rwa [inv_div] at hbi

end ExamplesAndBiLipschitz

/-! ### Section 3: Generalized Cantor Sets $C_{1/m}$ and $C_{1/m}^b$ -/

section GeneralizedCantorSets

/-- The generalized $m$-th Cantor set
$C_{1/m} = \{ x \in [0, 1] \mid x = \sum_{r=0}^\infty a_r / m^{r+1},\, a_r \in \{0, m - 1\} \}$. -/
def cantorSetGen (m : ℕ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | ∃ a : ℕ → ℕ, (∀ r, a r = 0 ∨ a r = m - 1) ∧
    x = ∑' r : ℕ, (a r : ℝ) / (m : ℝ) ^ (r + 1)}

/-- Definitional formula for `MultipleZeta.RationalDeformation.cantorSetGen`. -/
theorem cantorSetGen_def (m : ℕ) :
    cantorSetGen m = {x ∈ Set.Icc (0 : ℝ) 1 | ∃ a : ℕ → ℕ, (∀ r, a r = 0 ∨ a r = m - 1) ∧
      x = ∑' r : ℕ, (a r : ℝ) / (m : ℝ) ^ (r + 1)} := rfl

/-- Membership characterization for `MultipleZeta.RationalDeformation.cantorSetGen`. -/
@[simp, grind =]
theorem mem_cantorSetGen_iff {m : ℕ} {x : ℝ} :
    x ∈ cantorSetGen m ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ a : ℕ → ℕ, (∀ r, a r = 0 ∨ a r = m - 1) ∧
        x = ∑' r : ℕ, (a r : ℝ) / (m : ℝ) ^ (r + 1) := Iff.rfl

/-- The countable finite-digit subset $C_{1/m}^b \subseteq C_{1/m}$ consisting of points with
terminating base-$m$ expansions in $\{0, m - 1\}$. -/
def cantorSetGenFinite (m : ℕ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | ∃ (r : ℕ) (a : Fin r → ℕ), (∀ i, a i = 0 ∨ a i = m - 1) ∧
    x = ∑ i : Fin r, (a i : ℝ) / (m : ℝ) ^ (i.1 + 1)}

/-- Definitional formula for `MultipleZeta.RationalDeformation.cantorSetGenFinite`. -/
theorem cantorSetGenFinite_def (m : ℕ) :
    cantorSetGenFinite m = {x ∈ Set.Icc (0 : ℝ) 1 |
      ∃ (r : ℕ) (a : Fin r → ℕ), (∀ i, a i = 0 ∨ a i = m - 1) ∧
        x = ∑ i : Fin r, (a i : ℝ) / (m : ℝ) ^ (i.1 + 1)} := rfl

/-- Membership characterization for `MultipleZeta.RationalDeformation.cantorSetGenFinite`. -/
@[simp, grind =]
theorem mem_cantorSetGenFinite_iff {m : ℕ} {x : ℝ} :
    x ∈ cantorSetGenFinite m ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ (r : ℕ) (a : Fin r → ℕ), (∀ i, a i = 0 ∨ a i = m - 1) ∧
        x = ∑ i : Fin r, (a i : ℝ) / (m : ℝ) ^ (i.1 + 1) := Iff.rfl

/-- Infinite-gap base-$m$ Cantor series evaluation
$k \mapsto \sum_{r=0}^\infty \frac{m - 1}{m^{k_0 + \dots + k_r}}$. -/
noncomputable def cantorSeriesEval (m : ℕ) (k : ℕ → ℕ) : ℝ :=
  ∑' r : ℕ, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (r + 1)

/-- Definitional formula for `MultipleZeta.RationalDeformation.cantorSeriesEval`. -/
theorem cantorSeriesEval_def (m : ℕ) (k : ℕ → ℕ) :
    cantorSeriesEval m k = ∑' r : ℕ, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (r + 1) := rfl

/-- Pointwise evaluation formula for `MultipleZeta.RationalDeformation.cantorSeriesEval`. -/
theorem cantorSeriesEval_apply (m : ℕ) (k : ℕ → ℕ) :
    cantorSeriesEval m k = ∑' r : ℕ, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (r + 1) := rfl

private lemma cantorBoolTerm_eq_selfSimilar {m : ℕ} (hm : 1 ≤ m) (b : Bool) (r : ℕ) :
    (((if b then m - 1 else 0 : ℕ) : ℝ) / (m : ℝ) ^ (r + 1)) =
      if b then (1 - (m : ℝ)⁻¹) * (m : ℝ)⁻¹ ^ r else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases b
  · simp
  · simp only [↓reduceIte, Nat.cast_sub hm, Nat.cast_one]
    rw [pow_succ', inv_pow, div_eq_mul_inv]
    field_simp [hm0]

private lemma inv_nat_bounds_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    (0 : ℝ) < (m : ℝ)⁻¹ ∧ (m : ℝ)⁻¹ < 1 / 2 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  refine ⟨inv_pos.mpr hm_pos, ?_⟩
  rw [one_div, inv_lt_inv₀ hm_pos zero_lt_two]
  exact_mod_cast (by omega : 2 < m)

/-- For $m \ge 3$, `cantorSetGen m` coincides with `selfSimilarCantorSet (m : ℝ)⁻¹`. -/
theorem cantorSetGen_eq_selfSimilarCantorSet {m : ℕ} (hm : 3 ≤ m) :
    cantorSetGen m = selfSimilarCantorSet ((m : ℝ)⁻¹) := by
  ext x
  rw [mem_cantorSetGen_iff, selfSimilarCantorSet_def, Set.mem_range]
  have hm1 : 1 ≤ m := by omega
  have hm_ne : m - 1 ≠ 0 := by omega
  constructor
  · rintro ⟨_, a, ha, rfl⟩
    refine ⟨fun r ↦ decide (a r = m - 1), ?_⟩
    rw [selfSimilarCantorEval_def]
    refine tsum_congr fun r ↦ ?_
    rw [← cantorBoolTerm_eq_selfSimilar hm1 _ r]
    rcases ha r with hr0 | hrm
    · simp [hr0, hm_ne.symm]
    · simp [hrm]
  · rintro ⟨s, rfl⟩
    have hρ := inv_nat_bounds_of_three_le hm
    refine ⟨selfSimilarCantorEval_mem_Icc hρ.1.le (by linarith [hρ.2]) s,
      fun r ↦ if s r then m - 1 else 0,
      fun r ↦ by cases h : s r <;> simp [h], ?_⟩
    rw [selfSimilarCantorEval_def]
    exact tsum_congr fun r ↦ (cantorBoolTerm_eq_selfSimilar hm1 (s r) r).symm

/-- `cantorSetGen m` is contained in `[0, 1]`. -/
theorem cantorSetGen_subset_Icc (m : ℕ) : cantorSetGen m ⊆ Set.Icc (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- For $m \ge 3$, `cantorSetGen m` is compact. -/
theorem isCompact_cantorSetGen {m : ℕ} (hm : 3 ≤ m) : IsCompact (cantorSetGen m) := by
  have hρ := inv_nat_bounds_of_three_le hm
  rw [cantorSetGen_eq_selfSimilarCantorSet hm, selfSimilarCantorSet_def]
  exact isCompact_range (continuous_selfSimilarCantorEval hρ.1.le (by linarith [hρ.2]))

/-- For $m \ge 3$, `cantorSetGen m` is a closed subset of $\mathbb{R}$. -/
theorem isClosed_cantorSetGen {m : ℕ} (hm : 3 ≤ m) : IsClosed (cantorSetGen m) :=
  (isCompact_cantorSetGen hm).isClosed

/-- For $m \ge 3$, `cantorSetGen m` is totally disconnected. -/
theorem isTotallyDisconnected_cantorSetGen {m : ℕ} (hm : 3 ≤ m) :
    IsTotallyDisconnected (cantorSetGen m) := by
  have hρ := inv_nat_bounds_of_three_le hm
  have hρ₁ : (m : ℝ)⁻¹ < 1 := by linarith [hρ.2]
  have hcont := continuous_selfSimilarCantorEval hρ.1.le hρ₁
  have hinj := injective_selfSimilarCantorEval hρ.1 hρ.2
  rw [cantorSetGen_eq_selfSimilarCantorSet hm, selfSimilarCantorSet_def]
  intro T hT_sub hT_pre x hx y hy
  obtain ⟨s₁, hs₁⟩ := hT_sub hx
  obtain ⟨s₂, hs₂⟩ := hT_sub hy
  suffices hs_eq : s₁ = s₂ by rw [← hs₁, ← hs₂, hs_eq]
  ext k
  let A₀ : Set (ℕ → Bool) := {s | s k = false}
  let A₁ : Set (ℕ → Bool) := {s | s k = true}
  have hK₀ : IsCompact (selfSimilarCantorEval (m : ℝ)⁻¹ '' A₀) :=
    ((isClosed_eq (continuous_apply k) continuous_const).isCompact).image hcont
  have hK₁ : IsCompact (selfSimilarCantorEval (m : ℝ)⁻¹ '' A₁) :=
    ((isClosed_eq (continuous_apply k) continuous_const).isCompact).image hcont
  have hdisj : Disjoint (selfSimilarCantorEval (m : ℝ)⁻¹ '' A₀)
      (selfSimilarCantorEval (m : ℝ)⁻¹ '' A₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hEq := hinj hab.symm
    have : false = true := ha.symm.trans (congr_fun hEq k ▸ hb)
    cases this
  have hT_cov : T ⊆ selfSimilarCantorEval (m : ℝ)⁻¹ '' A₀ ∪
      selfSimilarCantorEval (m : ℝ)⁻¹ '' A₁ := by
    intro z hz
    obtain ⟨s, rfl⟩ := hT_sub hz
    cases hsk : s k
    · exact Or.inl ⟨s, hsk, rfl⟩
    · exact Or.inr ⟨s, hsk, rfl⟩
  have hcov_compl : T ⊆ (selfSimilarCantorEval (m : ℝ)⁻¹ '' A₁)ᶜ ∪
      (selfSimilarCantorEval (m : ℝ)⁻¹ '' A₀)ᶜ := fun z _ ↦ by
    by_cases hz1 : z ∈ selfSimilarCantorEval (m : ℝ)⁻¹ '' A₁
    · exact Or.inr (Set.disjoint_right.mp hdisj hz1)
    · exact Or.inl hz1
  have hsplit : T ⊆ selfSimilarCantorEval (m : ℝ)⁻¹ '' A₀ ∨
      T ⊆ selfSimilarCantorEval (m : ℝ)⁻¹ '' A₁ := by
    by_cases hne1 : (T ∩ (selfSimilarCantorEval (m : ℝ)⁻¹ '' A₁)ᶜ).Nonempty
    · by_cases hne0 : (T ∩ (selfSimilarCantorEval (m : ℝ)⁻¹ '' A₀)ᶜ).Nonempty
      · obtain ⟨z, hzT, hz1, hz0⟩ := hT_pre _ _
          hK₁.isClosed.isOpen_compl hK₀.isClosed.isOpen_compl hcov_compl hne1 hne0
        exact False.elim ((hT_cov hzT).elim hz0 hz1)
      · exact Or.inl fun z hz ↦ by_contra fun hz0 ↦ hne0 ⟨z, hz, hz0⟩
    · exact Or.inr fun z hz ↦ by_contra fun hz1 ↦ hne1 ⟨z, hz, hz1⟩
  rcases hsplit with hsub0 | hsub1
  · obtain ⟨a₁, ha₁, heq₁⟩ := hsub0 hx
    obtain ⟨a₂, ha₂, heq₂⟩ := hsub0 hy
    rw [← hinj (heq₁.trans hs₁.symm), ← hinj (heq₂.trans hs₂.symm), ha₁, ha₂]
  · obtain ⟨a₁, ha₁, heq₁⟩ := hsub1 hx
    obtain ⟨a₂, ha₂, heq₂⟩ := hsub1 hy
    rw [← hinj (heq₁.trans hs₁.symm), ← hinj (heq₂.trans hs₂.symm), ha₁, ha₂]

/-- For $m \ge 3$, $\dim_{\mathrm{H}} C_{1/m} = \log 2 / \log m$. -/
theorem dimH_cantorSetGen {m : ℕ} (hm : 3 ≤ m) :
    dimH (cantorSetGen m) = ENNReal.ofReal (Real.log 2 / Real.log (m : ℝ)) := by
  have hρ := inv_nat_bounds_of_three_le hm
  rw [cantorSetGen_eq_selfSimilarCantorSet hm, dimH_selfSimilarCantorSet hρ.1 hρ.2,
    selfSimilarCantorDim_def, inv_inv]

/-- `cantorSetGenFinite m` is contained in `cantorSetGen m`. -/
theorem cantorSetGenFinite_subset_cantorSetGen (m : ℕ) :
    cantorSetGenFinite m ⊆ cantorSetGen m := by
  rintro x ⟨hx_Icc, r, a, ha, rfl⟩
  refine ⟨hx_Icc, fun i ↦ if hi : i < r then a ⟨i, hi⟩ else 0, fun i ↦ by
    dsimp only; split_ifs with hi
    · exact ha ⟨i, hi⟩
    · exact Or.inl rfl, ?_⟩
  rw [tsum_eq_sum (s := Finset.range r) fun i hi ↦ by
    have hni : ¬ i < r := by simpa [Finset.mem_range] using hi
    simp [hni]]
  rw [← Fin.sum_univ_eq_sum_range fun i : ℕ ↦
    ((if hi : i < r then a ⟨i, hi⟩ else 0 : ℕ) : ℝ) / (m : ℝ) ^ (i + 1)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-- `cantorSetGenFinite m` is countable. -/
theorem countable_cantorSetGenFinite (m : ℕ) : (cantorSetGenFinite m).Countable := by
  let evalFin : (Σ r : ℕ, (Fin r → Bool)) → ℝ := fun ⟨r, b⟩ ↦
    ∑ i : Fin r, ((if b i then m - 1 else 0 : ℕ) : ℝ) / (m : ℝ) ^ (i.1 + 1)
  have hsub : cantorSetGenFinite m ⊆ Set.range evalFin := by
    rintro x ⟨_, r, a, ha, rfl⟩
    refine ⟨⟨r, fun i ↦ decide (a i = m - 1)⟩, ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases ha i with hi0 | him
    · by_cases hm1 : m - 1 = 0
      · simp [hi0, hm1]
      · simp [hi0, Ne.symm hm1]
    · simp [him]
  exact (Set.countable_range evalFin).mono hsub

/-- `cantorSetGenFinite m` has Hausdorff dimension $0$. -/
theorem dimH_cantorSetGenFinite (m : ℕ) : dimH (cantorSetGenFinite m) = 0 :=
  (countable_cantorSetGenFinite m).dimH_zero

private lemma summable_inv_nat_pow_succ {m : ℕ} (hm : 2 ≤ m) :
    Summable fun r : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ (r + 1) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlt : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < m))
  have hgeom := (summable_geometric_of_lt_one (by positivity) hlt).mul_left
    (((m - 1 : ℕ) : ℝ) * (m : ℝ)⁻¹)
  refine hgeom.congr fun r ↦ ?_
  rw [pow_succ', inv_pow, div_eq_mul_inv]
  ring

private lemma tsum_inv_nat_pow_succ {m : ℕ} (hm : 2 ≤ m) :
    (∑' r : ℕ, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ (r + 1)) = 1 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1 : 1 ≤ m := by omega
  have hsub_ne : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  have hlt : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < m))
  have hrew : (fun r : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ (r + 1)) =
      fun r : ℕ ↦ (((m - 1 : ℕ) : ℝ) * (m : ℝ)⁻¹) * (m : ℝ)⁻¹ ^ r := by
    ext r; rw [pow_succ', inv_pow, div_eq_mul_inv]; ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt, Nat.cast_sub hm1,
    Nat.cast_one]
  field_simp [hm_pos.ne', hsub_ne]

/-- Summability of `cantorSeriesEval m k` for `2 ≤ m` and `k ∈ infIndexSet`. -/
theorem summable_cantorSeriesEval {m : ℕ} (hm : 2 ≤ m) {k : ℕ → ℕ} (hk : k ∈ infIndexSet) :
    Summable fun r : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (r + 1) := by
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    (summable_inv_nat_pow_succ hm)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ hm_ge1 (le_prefixSumSeq_of_mem hk (r + 1)))

/-- Splitting `cantorSeriesEval m k` after `r₀` terms. -/
theorem cantorSeriesEval_split {m : ℕ} (hm : 2 ≤ m) {k : ℕ → ℕ} (hk : k ∈ infIndexSet)
    (r₀ : ℕ) :
    cantorSeriesEval m k =
      (∑ r ∈ Finset.range r₀, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (r + 1)) +
        (m : ℝ)⁻¹ ^ prefixSumSeq k r₀ * cantorSeriesEval m (fun i ↦ k (r₀ + i)) := by
  rw [cantorSeriesEval_apply, ← (summable_cantorSeriesEval hm hk).sum_add_tsum_nat_add r₀]
  congr 1
  rw [cantorSeriesEval_apply, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [add_comm i r₀, Nat.add_assoc, prefixSumSeq_add, pow_add, inv_pow, div_eq_mul_inv,
    div_eq_mul_inv]
  ring

/-- Single-step shift identity for `cantorSeriesEval m k`. -/
theorem cantorSeriesEval_succ_shift {m : ℕ} (hm : 2 ≤ m) {k : ℕ → ℕ} (hk : k ∈ infIndexSet) :
    cantorSeriesEval m k =
      (m : ℝ)⁻¹ ^ k 0 * (((m - 1 : ℕ) : ℝ) + cantorSeriesEval m (fun i ↦ k (i + 1))) := by
  have h := cantorSeriesEval_split hm hk 1
  simp only [Finset.sum_range_one, prefixSumSeq_zero, prefixSumSeq_succ, zero_add] at h
  rw [h, show (fun i ↦ k (1 + i)) = fun i ↦ k (i + 1) from funext fun i ↦ by rw [add_comm],
    div_eq_mul_inv, inv_pow]
  ring

/-- Positivity of `cantorSeriesEval m k` for `2 ≤ m` and `k ∈ infIndexSet`. -/
theorem cantorSeriesEval_pos_of_mem {m : ℕ} (hm : 2 ≤ m) {k : ℕ → ℕ} (hk : k ∈ infIndexSet) :
    0 < cantorSeriesEval m k := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : (0 : ℝ) < m := by positivity
  have hterm0 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (0 + 1) := by positivity
  exact hterm0.trans_le ((summable_cantorSeriesEval hm hk).le_tsum 0 fun _ _ ↦ by positivity)

/-- Upper bound `cantorSeriesEval m k ≤ 1` for `2 ≤ m` and `k ∈ infIndexSet`. -/
theorem cantorSeriesEval_le_one_of_mem {m : ℕ} (hm : 2 ≤ m) {k : ℕ → ℕ} (hk : k ∈ infIndexSet) :
    cantorSeriesEval m k ≤ 1 := by
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  rw [← tsum_inv_nat_pow_succ hm, cantorSeriesEval_apply]
  refine (summable_cantorSeriesEval hm hk).tsum_le_tsum (fun r ↦ ?_) (summable_inv_nat_pow_succ hm)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ hm_ge1 (le_prefixSumSeq_of_mem hk (r + 1)))

private noncomputable def trueIdx (s : ℕ → Bool) (hs : ∀ N : ℕ, ∃ j ≥ N, s j = true) : ℕ → ℕ
  | 0 => Nat.find (hs 0)
  | r + 1 => Nat.find (hs (trueIdx s hs r + 1))

private lemma trueIdx_spec (s : ℕ → Bool) (hs : ∀ N : ℕ, ∃ j ≥ N, s j = true) (r : ℕ) :
    s (trueIdx s hs r) = true := by
  cases r with
  | zero => exact (Nat.find_spec (hs 0)).2
  | succ r => exact (Nat.find_spec (hs (trueIdx s hs r + 1))).2

private lemma trueIdx_lt_succ (s : ℕ → Bool) (hs : ∀ N : ℕ, ∃ j ≥ N, s j = true) (r : ℕ) :
    trueIdx s hs r < trueIdx s hs (r + 1) :=
  Nat.lt_of_succ_le (Nat.find_spec (hs (trueIdx s hs r + 1))).1

private lemma trueIdx_strictMono (s : ℕ → Bool) (hs : ∀ N : ℕ, ∃ j ≥ N, s j = true) :
    StrictMono (trueIdx s hs) :=
  strictMono_nat_of_lt_succ (trueIdx_lt_succ s hs)

private lemma exists_trueIdx_of_true (s : ℕ → Bool) (hs : ∀ N : ℕ, ∃ j ≥ N, s j = true)
    {j : ℕ} (hj : s j = true) : ∃ r : ℕ, trueIdx s hs r = j := by
  classical
  have hex : ∃ r : ℕ, j ≤ trueIdx s hs r := ⟨j, (trueIdx_strictMono s hs).id_le j⟩
  let r := Nat.find hex
  have hr : j ≤ trueIdx s hs r := Nat.find_spec hex
  cases hr_eq : r with
  | zero =>
    have hle : trueIdx s hs 0 ≤ j := Nat.find_min' (hs 0) ⟨Nat.zero_le j, hj⟩
    exact ⟨0, le_antisymm hle (hr_eq ▸ hr)⟩
  | succ r' =>
    have hlt : trueIdx s hs r' < j := not_le.mp (Nat.find_min hex (by omega))
    have hle : trueIdx s hs (r' + 1) ≤ j :=
      Nat.find_min' (hs (trueIdx s hs r' + 1)) ⟨Nat.succ_le_of_lt hlt, hj⟩
    exact ⟨r' + 1, le_antisymm hle (hr_eq ▸ hr)⟩

private noncomputable def seqOfInfTrue (s : ℕ → Bool) (hs : ∀ N : ℕ, ∃ j ≥ N, s j = true) :
    ℕ → ℕ
  | 0 => trueIdx s hs 0 + 1
  | r + 1 => trueIdx s hs (r + 1) - trueIdx s hs r

private lemma seqOfInfTrue_mem_infIndexSet (s : ℕ → Bool) (hs : ∀ N : ℕ, ∃ j ≥ N, s j = true) :
    seqOfInfTrue s hs ∈ infIndexSet := by
  intro r
  cases r with
  | zero => simp [seqOfInfTrue]
  | succ r =>
    have hlt := trueIdx_lt_succ s hs r
    simp [seqOfInfTrue]; omega

private lemma prefixSumSeq_seqOfInfTrue (s : ℕ → Bool) (hs : ∀ N : ℕ, ∃ j ≥ N, s j = true)
    (r : ℕ) : prefixSumSeq (seqOfInfTrue s hs) (r + 1) = trueIdx s hs r + 1 := by
  induction r with
  | zero => simp [prefixSumSeq_succ, seqOfInfTrue]
  | succ r ih =>
    have hlt := trueIdx_lt_succ s hs r
    rw [prefixSumSeq_succ, ih]
    simp only [seqOfInfTrue]; omega

private noncomputable def indicatorOfPrefixSum (k : ℕ → ℕ) (j : ℕ) : Bool := by
  classical
  exact decide (∃ r : ℕ, prefixSumSeq k (r + 1) = j + 1)

private lemma indicatorOfPrefixSum_eq_true_iff (k : ℕ → ℕ) (j : ℕ) :
    indicatorOfPrefixSum k j = true ↔ ∃ r : ℕ, prefixSumSeq k (r + 1) = j + 1 := by
  classical
  unfold indicatorOfPrefixSum
  simp

private lemma indicatorOfPrefixSum_eq_false_iff (k : ℕ → ℕ) (j : ℕ) :
    indicatorOfPrefixSum k j = false ↔ ¬ ∃ r : ℕ, prefixSumSeq k (r + 1) = j + 1 := by
  rw [Bool.eq_false_iff, ne_eq, indicatorOfPrefixSum_eq_true_iff]

private lemma indicatorOfPrefixSum_inf {k : ℕ → ℕ} (hk : k ∈ infIndexSet) (N : ℕ) :
    ∃ j ≥ N, indicatorOfPrefixSum k j = true := by
  have hge : N + 1 ≤ prefixSumSeq k (N + 1) := le_prefixSumSeq_of_mem hk (N + 1)
  refine ⟨prefixSumSeq k (N + 1) - 1, by omega, ?_⟩
  rw [indicatorOfPrefixSum_eq_true_iff]
  exact ⟨N, by omega⟩

private lemma indicatorOfPrefixSum_seqOfInfTrue (s : ℕ → Bool)
    (hs : ∀ N : ℕ, ∃ j ≥ N, s j = true) :
    indicatorOfPrefixSum (seqOfInfTrue s hs) = s := by
  ext j
  rw [Bool.eq_iff_iff, indicatorOfPrefixSum_eq_true_iff]
  simp only [prefixSumSeq_seqOfInfTrue]
  constructor
  · rintro ⟨r, hr⟩
    have heq : trueIdx s hs r = j := by omega
    rw [← heq]
    exact trueIdx_spec s hs r
  · intro hj
    obtain ⟨r, hr⟩ := exists_trueIdx_of_true s hs hj
    exact ⟨r, by omega⟩

private lemma cantorSeriesEval_eq_selfSimilarCantorEval {m : ℕ} (hm : 3 ≤ m)
    {k : ℕ → ℕ} (hk : k ∈ infIndexSet) :
    cantorSeriesEval m k = selfSimilarCantorEval ((m : ℝ)⁻¹) (indicatorOfPrefixSum k) := by
  classical
  let s := indicatorOfPrefixSum k
  let idx : ℕ → ℕ := fun r ↦ prefixSumSeq k (r + 1) - 1
  have hidx_inj : Function.Injective idx := by
    have hsm : StrictMono idx := fun a b hab ↦ by
      have ha1 : 1 ≤ prefixSumSeq k (a + 1) :=
        (Nat.le_add_left 1 a).trans (le_prefixSumSeq_of_mem hk (a + 1))
      have hb1 : 1 ≤ prefixSumSeq k (b + 1) :=
        (Nat.le_add_left 1 b).trans (le_prefixSumSeq_of_mem hk (b + 1))
      have hlt : prefixSumSeq k (a + 1) < prefixSumSeq k (b + 1) :=
        prefixSumSeq_strictMono_of_mem hk (by omega)
      dsimp [idx]; omega
    exact hsm.injective
  have hm1 : 1 ≤ m := by omega
  let g : ℕ → ℝ := fun j ↦ if s j then (1 - (m : ℝ)⁻¹) * (m : ℝ)⁻¹ ^ j else 0
  have hsupp : Function.support g ⊆ Set.range idx := fun j hj ↦ by
    by_contra hnot
    apply hj
    have hfalse : s j = false := (indicatorOfPrefixSum_eq_false_iff k j).mpr fun ⟨r, hr⟩ ↦ by
      have hr1 : 1 ≤ prefixSumSeq k (r + 1) :=
        (Nat.le_add_left 1 r).trans (le_prefixSumSeq_of_mem hk (r + 1))
      exact hnot ⟨r, by dsimp [idx]; omega⟩
    simp [g, hfalse]
  have hterm : ∀ r : ℕ,
      ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (r + 1) = g (idx r) := fun r ↦ by
    have hr1 : 1 ≤ prefixSumSeq k (r + 1) :=
      (Nat.le_add_left 1 r).trans (le_prefixSumSeq_of_mem hk (r + 1))
    have hsr : s (idx r) = true := (indicatorOfPrefixSum_eq_true_iff k (idx r)).mpr ⟨r, by
      dsimp [idx]; omega⟩
    have hid_eq : idx r + 1 = prefixSumSeq k (r + 1) := by dsimp [idx]; omega
    rw [← hid_eq]
    have hcb := cantorBoolTerm_eq_selfSimilar hm1 true (idx r)
    simpa [g, hsr] using hcb
  rw [cantorSeriesEval_apply, selfSimilarCantorEval_def]
  change (∑' r : ℕ, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (r + 1)) = ∑' j : ℕ, g j
  simp_rw [hterm]
  exact hidx_inj.tsum_eq hsupp

/-- Exact sequence parameterization of $C_{1/m} \setminus C_{1/m}^b$ for $m \ge 3$:
$C_{1/m} \setminus C_{1/m}^b = \mathrm{cantorSeriesEval}\,m\,''\,\widehat{\mathcal{T}}$. -/
theorem cantorSetGen_sdiff_finite_eq {m : ℕ} (hm : 3 ≤ m) :
    cantorSetGen m \ cantorSetGenFinite m = cantorSeriesEval m '' infIndexSet := by
  have hρ := inv_nat_bounds_of_three_le hm
  have hρ₁ : (m : ℝ)⁻¹ < 1 := by linarith [hρ.2]
  have hinj := injective_selfSimilarCantorEval hρ.1 hρ.2
  have hm1 : 1 ≤ m := by omega
  ext x
  constructor
  · rintro ⟨hx_gen, hx_notFin⟩
    rw [cantorSetGen_eq_selfSimilarCantorSet hm, selfSimilarCantorSet_def, Set.mem_range] at hx_gen
    obtain ⟨s, rfl⟩ := hx_gen
    have hs_inf : ∀ N : ℕ, ∃ j ≥ N, s j = true := by
      by_contra hnot
      push Not at hnot
      obtain ⟨N, hN⟩ := hnot
      apply hx_notFin
      refine ⟨selfSimilarCantorEval_mem_Icc hρ.1.le hρ₁ s, N,
        fun i ↦ if s i.1 then m - 1 else 0,
        fun i ↦ by cases h : s i.1 <;> simp [h], ?_⟩
      rw [selfSimilarCantorEval_def,
        ← (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun j ↦ by
          split_ifs with hsi
          · exact le_rfl
          · exact mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ.1.le j))
          ((summable_geometric_of_lt_one hρ.1.le hρ₁).mul_left
            (1 - (m : ℝ)⁻¹))).sum_add_tsum_nat_add N]
      have htail :
          (∑' j : ℕ, if s (j + N) then (1 - (m : ℝ)⁻¹) * (m : ℝ)⁻¹ ^ (j + N) else 0) = 0 := by
        have hfun : (fun j : ℕ ↦ if s (j + N) then (1 - (m : ℝ)⁻¹) * (m : ℝ)⁻¹ ^ (j + N) else 0) =
            fun _ ↦ 0 := funext fun j ↦ by
          have hf : s (j + N) = false := Bool.eq_false_iff.mpr (hN (j + N) (Nat.le_add_left N j))
          simp [hf]
        rw [hfun, tsum_zero]
      rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ (cantorBoolTerm_eq_selfSimilar hm1 (s i.1) i.1).symm
    let k := seqOfInfTrue s hs_inf
    refine ⟨k, seqOfInfTrue_mem_infIndexSet s hs_inf, ?_⟩
    rw [cantorSeriesEval_eq_selfSimilarCantorEval hm (seqOfInfTrue_mem_infIndexSet s hs_inf),
      indicatorOfPrefixSum_seqOfInfTrue s hs_inf]
  · rintro ⟨k, hk, rfl⟩
    have hs_eq := cantorSeriesEval_eq_selfSimilarCantorEval hm hk
    refine ⟨?_, ?_⟩
    · rw [cantorSetGen_eq_selfSimilarCantorSet hm, selfSimilarCantorSet_def]
      exact ⟨indicatorOfPrefixSum k, hs_eq.symm⟩
    · rintro ⟨_, r, a, ha, ha_eq⟩
      let s' : ℕ → Bool := fun j ↦ if hj : j < r then decide (a ⟨j, hj⟩ = m - 1) else false
      have hs'_eq : selfSimilarCantorEval ((m : ℝ)⁻¹) s' = cantorSeriesEval m k := by
        rw [selfSimilarCantorEval_def, tsum_eq_sum (s := Finset.range r) fun j hj ↦ by
          have hnj : ¬ j < r := by simpa [Finset.mem_range] using hj
          simp [s', hnj]]
        rw [← Fin.sum_univ_eq_sum_range, ha_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : s' i.1 = decide (a i = m - 1) := by simp [s', i.2]
        rw [hi, ← cantorBoolTerm_eq_selfSimilar hm1 _ i.1]
        rcases ha i with h0 | hm_eq
        · have hne : m - 1 ≠ 0 := by omega
          simp [h0, hne.symm]
        · simp [hm_eq]
      have hss' : s' = indicatorOfPrefixSum k := hinj (hs'_eq.trans hs_eq)
      obtain ⟨j, hj_ge, hj_true⟩ := indicatorOfPrefixSum_inf hk r
      rw [← hss'] at hj_true
      simp [s', Nat.not_lt_of_ge hj_ge] at hj_true

/-- Explicit set-builder form of `cantorSetGen_sdiff_finite_eq`. -/
theorem cantorSetGen_sdiff_finite_eq_setOf {m : ℕ} (hm : 3 ≤ m) :
    cantorSetGen m \ cantorSetGenFinite m =
      {x : ℝ | ∃ k ∈ infIndexSet,
        x = ∑' r : ℕ, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (r + 1)} := by
  rw [cantorSetGen_sdiff_finite_eq hm]
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, cantorSeriesEval_apply m k⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, (cantorSeriesEval_apply m k).symm⟩

/-- For $m \ge 3$, $\dim_{\mathrm{H}}(C_{1/m} \setminus C_{1/m}^b) = \log 2 / \log m$. -/
theorem dimH_cantorSetGen_sdiff_finite {m : ℕ} (hm : 3 ≤ m) :
    dimH (cantorSetGen m \ cantorSetGenFinite m) =
      ENNReal.ofReal (Real.log 2 / Real.log (m : ℝ)) := by
  have hunion : cantorSetGen m =
      (cantorSetGen m \ cantorSetGenFinite m) ∪ cantorSetGenFinite m :=
    (Set.sdiff_union_of_subset (cantorSetGenFinite_subset_cantorSetGen m)).symm
  have hdim := dimH_cantorSetGen hm
  rw [hunion, dimH_union, dimH_cantorSetGenFinite m] at hdim
  simpa using hdim

private lemma cantorSeriesEval_prefix_sum_eq {m : ℕ} {k l : ℕ → ℕ} {r : ℕ}
    (h : ∀ i < r, k i = l i) :
    (∑ i ∈ Finset.range r, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq k (i + 1)) =
      ∑ i ∈ Finset.range r, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq l (i + 1) :=
  Finset.sum_congr rfl fun _ hi ↦ congrArg (fun d ↦ ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ d) <|
    prefixSumSeq_congr fun j hj ↦
      h j (lt_of_lt_of_le hj (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))

/-- Two-sided difference bounds on `cantorSeriesEval m` when `3 ≤ m`, `k, l ∈ infIndexSet`,
`k` and `l` agree strictly before `r₀`, and `k r₀ < l r₀`. -/
theorem cantorSeriesEval_sub_bounds {m : ℕ} (hm : 3 ≤ m) {k l : ℕ → ℕ}
    (hk : k ∈ infIndexSet) (hl : l ∈ infIndexSet) {r₀ : ℕ} (hpre : ∀ i < r₀, k i = l i)
    (hlt : k r₀ < l r₀) :
    ((m : ℝ) - 2) * (m : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) ≤
        cantorSeriesEval m k - cantorSeriesEval m l ∧
      cantorSeriesEval m k - cantorSeriesEval m l ≤
        (m : ℝ) * (m : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  rw [cantorSeriesEval_split hm2 hk r₀, cantorSeriesEval_split hm2 hl r₀,
    cantorSeriesEval_prefix_sum_eq hpre, ← prefixSumSeq_congr hpre]
  have hsub :
      (∑ i ∈ Finset.range r₀, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq l (i + 1) +
        (m : ℝ)⁻¹ ^ prefixSumSeq k r₀ * cantorSeriesEval m fun i ↦ k (r₀ + i)) -
      (∑ i ∈ Finset.range r₀, ((m - 1 : ℕ) : ℝ) / (m : ℝ) ^ prefixSumSeq l (i + 1) +
        (m : ℝ)⁻¹ ^ prefixSumSeq k r₀ * cantorSeriesEval m fun i ↦ l (r₀ + i)) =
      (m : ℝ)⁻¹ ^ prefixSumSeq k r₀ *
        (cantorSeriesEval m (fun i ↦ k (r₀ + i)) - cantorSeriesEval m (fun i ↦ l (r₀ + i))) := by
    ring
  rw [hsub, prefixSumSeq_succ, pow_add]
  let k' := fun i ↦ k (r₀ + i)
  let l' := fun i ↦ l (r₀ + i)
  have hk' : k' ∈ infIndexSet := fun i ↦ hk (r₀ + i)
  have hl' : l' ∈ infIndexSet := fun i ↦ hl (r₀ + i)
  have hk'_pos : 0 < cantorSeriesEval m fun i ↦ k' (i + 1) :=
    cantorSeriesEval_pos_of_mem hm2 fun i ↦ hk (r₀ + (i + 1))
  have hk'_le : cantorSeriesEval m (fun i ↦ k' (i + 1)) ≤ 1 :=
    cantorSeriesEval_le_one_of_mem hm2 fun i ↦ hk (r₀ + (i + 1))
  have hl'_pos : 0 < cantorSeriesEval m fun i ↦ l' (i + 1) :=
    cantorSeriesEval_pos_of_mem hm2 fun i ↦ hl (r₀ + (i + 1))
  have hl'_le : cantorSeriesEval m (fun i ↦ l' (i + 1)) ≤ 1 :=
    cantorSeriesEval_le_one_of_mem hm2 fun i ↦ hl (r₀ + (i + 1))
  have hpow : (m : ℝ)⁻¹ ^ l r₀ ≤ (m : ℝ)⁻¹ ^ (k r₀ + 1) :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hm_ge1) hlt
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have hk'0 : k' 0 = k r₀ := rfl
  have hk'_ge : ((m : ℝ) - 1) * (m : ℝ)⁻¹ ^ k r₀ ≤ cantorSeriesEval m k' := by
    rw [cantorSeriesEval_succ_shift hm2 hk', hcast]
    have hmul := mul_le_mul_of_nonneg_left (show (m : ℝ) - 1 ≤
        (m : ℝ) - 1 + cantorSeriesEval m fun i ↦ k' (i + 1) by linarith)
      (by positivity : 0 ≤ (m : ℝ)⁻¹ ^ k' 0)
    exact hmul.trans_eq' (by rw [hk'0]; ring)
  have hk'_hi : cantorSeriesEval m k' ≤ (m : ℝ) * (m : ℝ)⁻¹ ^ k r₀ := by
    rw [cantorSeriesEval_succ_shift hm2 hk', hcast]
    have hmul := mul_le_mul_of_nonneg_left (show (m : ℝ) - 1 +
        cantorSeriesEval m (fun i ↦ k' (i + 1)) ≤ (m : ℝ) by linarith)
      (by positivity : 0 ≤ (m : ℝ)⁻¹ ^ k' 0)
    exact hmul.trans_eq (by rw [hk'0]; ring)
  have hl'_hi : cantorSeriesEval m l' ≤ (m : ℝ)⁻¹ ^ k r₀ := by
    rw [cantorSeriesEval_succ_shift hm2 hl', hcast]
    have hl'0 : l' 0 = l r₀ := rfl
    rw [hl'0]
    calc (m : ℝ)⁻¹ ^ l r₀ * ((m : ℝ) - 1 + cantorSeriesEval m fun i ↦ l' (i + 1))
        ≤ (m : ℝ)⁻¹ ^ (k r₀ + 1) * (m : ℝ) :=
          mul_le_mul hpow (by linarith) (by linarith) (by positivity)
      _ = (m : ℝ)⁻¹ ^ k r₀ := by rw [pow_succ]; field_simp [hm_pos.ne']
  have hl'_nonneg : 0 ≤ cantorSeriesEval m l' := (cantorSeriesEval_pos_of_mem hm2 hl').le
  have hlo : ((m : ℝ) - 2) * (m : ℝ)⁻¹ ^ k r₀ ≤ cantorSeriesEval m k' - cantorSeriesEval m l' := by
    linarith
  have hhi : cantorSeriesEval m k' - cantorSeriesEval m l' ≤ (m : ℝ) * (m : ℝ)⁻¹ ^ k r₀ := by
    linarith
  refine ⟨?_, ?_⟩
  · calc ((m : ℝ) - 2) * ((m : ℝ)⁻¹ ^ prefixSumSeq k r₀ * (m : ℝ)⁻¹ ^ k r₀)
        = (m : ℝ)⁻¹ ^ prefixSumSeq k r₀ * (((m : ℝ) - 2) * (m : ℝ)⁻¹ ^ k r₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  · exact (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq (by ring)

/-- Order-reversing property of `cantorSeriesEval m` on $\widehat{\mathcal{T}}$ for $m \ge 3$:
`RevLexGt k l ↔ cantorSeriesEval m l < cantorSeriesEval m k`. -/
theorem cantorSeriesEval_lt_cantorSeriesEval_iff {m : ℕ} (hm : 3 ≤ m) {k l : ℕ → ℕ}
    (hk : k ∈ infIndexSet) (hl : l ∈ infIndexSet) :
    RevLexGt k l ↔ cantorSeriesEval m l < cantorSeriesEval m k := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
    linarith
  have hfwd : ∀ {a b : ℕ → ℕ}, a ∈ infIndexSet → b ∈ infIndexSet → RevLexGt a b →
      cantorSeriesEval m b < cantorSeriesEval m a := by
    intro a b ha hb ⟨r₀, hpre, hlt⟩
    have hlo := (cantorSeriesEval_sub_bounds hm ha hb hpre hlt).1
    have hpos : 0 < ((m : ℝ) - 2) * (m : ℝ)⁻¹ ^ prefixSumSeq a (r₀ + 1) := by positivity
    linarith
  refine ⟨hfwd hk hl, fun hlt ↦ ?_⟩
  rcases revLexGt_trichotomous k l with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (lt_trans hlt (hfwd hl hk h)) (lt_irrefl _)

/-- Injectivity of `cantorSeriesEval m` on $\widehat{\mathcal{T}}$ for $m \ge 3$. -/
theorem cantorSeriesEval_injOn {m : ℕ} (hm : 3 ≤ m) :
    Set.InjOn (cantorSeriesEval m) infIndexSet := by
  intro k hk l hl hEq
  rcases revLexGt_trichotomous k l with h | rfl | h
  · exact absurd ((cantorSeriesEval_lt_cantorSeriesEval_iff hm hk hl).mp h)
      (by rw [hEq]; exact lt_irrefl _)
  · rfl
  · exact absurd ((cantorSeriesEval_lt_cantorSeriesEval_iff hm hl hk).mp h)
      (by rw [hEq]; exact lt_irrefl _)

/-- Canonical inverse of `cantorSeriesEval m` on $C_{1/m} \setminus C_{1/m}^b$, defaulting to
`constOneSeq` outside `cantorSeriesEval m '' infIndexSet`. -/
noncomputable def cantorSeriesInv (m : ℕ) (x : ℝ) : ℕ → ℕ := by
  classical
  exact if x ∈ cantorSeriesEval m '' infIndexSet then
    Function.invFunOn (cantorSeriesEval m) infIndexSet x
  else constOneSeq

/-- Definitional formula for `MultipleZeta.RationalDeformation.cantorSeriesInv`. -/
theorem cantorSeriesInv_def (m : ℕ) (x : ℝ) :
    cantorSeriesInv m x =
      (by classical
        exact if x ∈ cantorSeriesEval m '' infIndexSet then
          Function.invFunOn (cantorSeriesEval m) infIndexSet x
        else constOneSeq) := rfl

/-- Every value of `cantorSeriesInv m` belongs to $\widehat{\mathcal{T}}$. -/
theorem cantorSeriesInv_mem_infIndexSet (m : ℕ) (x : ℝ) :
    cantorSeriesInv m x ∈ infIndexSet := by
  classical
  rw [cantorSeriesInv_def]
  split_ifs with hx
  · obtain ⟨k, hk, rfl⟩ := hx
    exact Function.invFunOn_mem
      (⟨k, hk, rfl⟩ : ∃ y ∈ infIndexSet, cantorSeriesEval m y = cantorSeriesEval m k)
  · exact constOneSeq_mem_infIndexSet

/-- Right-inverse identity for `cantorSeriesInv m` on `cantorSeriesEval m '' infIndexSet`. -/
@[simp]
theorem cantorSeriesEval_cantorSeriesInv {m : ℕ} {x : ℝ}
    (hx : x ∈ cantorSeriesEval m '' infIndexSet) :
    cantorSeriesEval m (cantorSeriesInv m x) = x := by
  classical
  rw [cantorSeriesInv_def]
  split_ifs
  exact Function.invFunOn_eq (by obtain ⟨k, hk, rfl⟩ := hx; exact ⟨k, hk, rfl⟩)

/-- Left-inverse identity for `cantorSeriesInv m` on $\widehat{\mathcal{T}}$ for $m \ge 3$. -/
@[simp]
theorem cantorSeriesInv_cantorSeriesEval {m : ℕ} (hm : 3 ≤ m) {k : ℕ → ℕ}
    (hk : k ∈ infIndexSet) :
    cantorSeriesInv m (cantorSeriesEval m k) = k :=
  cantorSeriesEval_injOn hm (cantorSeriesInv_mem_infIndexSet m _) hk
    (cantorSeriesEval_cantorSeriesInv ⟨k, hk, rfl⟩)

/-- Quantitative bi-Lipschitz transfer from prefix-difference bounds on $\widehat{\mathcal{T}}$
to `BiLipschitzOnWith` on $C_{1/m} \setminus C_{1/m}^b$ for $m \ge 3$. -/
theorem biLipschitzOnWith_of_cantorSeriesEval_bounds {m : ℕ} (hm : 3 ≤ m)
    {f : (ℕ → ℕ) → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf : ∀ k ∈ infIndexSet, ∀ l ∈ infIndexSet, ∀ r₀ : ℕ,
      (∀ i < r₀, k i = l i) → k r₀ < l r₀ →
      c₁ * (m : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) ≤ f k - f l ∧
        f k - f l ≤ c₂ * (m : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1)) :
    BiLipschitzOnWith (Real.toNNReal ((m : ℝ) / c₁)) (Real.toNNReal (c₂ / ((m : ℝ) - 2)))
      (f ∘ cantorSeriesInv m) (cantorSetGen m \ cantorSetGenFinite m) := by
  rw [cantorSetGen_sdiff_finite_eq hm]
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
    linarith
  exact biLipschitzOnWith_of_prefix_bounds hm_sub_pos hm_pos hc₁ hc₂
    (fun x _ ↦ cantorSeriesInv_mem_infIndexSet m x)
    (fun _ hx ↦ cantorSeriesEval_cantorSeriesInv hx)
    (fun _ _ ↦ by positivity)
    (fun k hk l hl r₀ hpre hlt ↦ cantorSeriesEval_sub_bounds hm hk hl hpre hlt) hf

/-- Dimension transfer from prefix-difference bounds on $\widehat{\mathcal{T}}$: if $m \ge 3$ and
$f : \widehat{\mathcal{T}} \to \mathbb{R}$ satisfies two-sided $(m)^{-1}$-prefix bounds, then
$\dim_{\mathrm{H}} f(\widehat{\mathcal{T}}) = \log 2 / \log m$. -/
theorem dimH_image_of_cantorSeriesEval_bounds {m : ℕ} (hm : 3 ≤ m)
    {f : (ℕ → ℕ) → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf : ∀ k ∈ infIndexSet, ∀ l ∈ infIndexSet, ∀ r₀ : ℕ,
      (∀ i < r₀, k i = l i) → k r₀ < l r₀ →
      c₁ * (m : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) ≤ f k - f l ∧
        f k - f l ≤ c₂ * (m : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1)) :
    dimH (f '' infIndexSet) = ENNReal.ofReal (Real.log 2 / Real.log (m : ℝ)) := by
  have himg : (f ∘ cantorSeriesInv m) '' (cantorSetGen m \ cantorSetGenFinite m) =
      f '' infIndexSet := by
    rw [cantorSetGen_sdiff_finite_eq hm]
    ext y
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by simp [cantorSeriesInv_cantorSeriesEval hm hk]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨cantorSeriesEval m k, ⟨k, hk, rfl⟩, by simp [cantorSeriesInv_cantorSeriesEval hm hk]⟩
  rw [← himg,
    dimH_image_of_biLipschitzOnWith (biLipschitzOnWith_of_cantorSeriesEval_bounds hm hc₁ hc₂ hf),
    dimH_cantorSetGen_sdiff_finite hm]

end GeneralizedCantorSets

/-! ### Section 4: Cantor Set $E_2$ and Golden-Ratio Dimension (Lemma 3.5) -/

section GoldenRatioCantorE2

/-- The Cantor set $E_2 = \tau(\widehat{\mathcal{T}}_2) \subseteq (0, 1]$ of binary encodings
of index sequences bounded below by $2$. -/
noncomputable def cantorSetE2 : Set ℝ := tau '' infIndexSetGe 2

/-- Definitional formula for `MultipleZeta.RationalDeformation.cantorSetE2`. -/
theorem cantorSetE2_def : cantorSetE2 = tau '' infIndexSetGe 2 := rfl

/-- Membership characterization for `MultipleZeta.RationalDeformation.cantorSetE2`. -/
@[simp, grind =]
theorem mem_cantorSetE2_iff {x : ℝ} :
    x ∈ cantorSetE2 ↔ ∃ k ∈ infIndexSetGe 2, tau k = x := Iff.rfl

/-- Explicit series form of $E_2$ matching Lemma 3.5:
$E_2 = \{ \sum_{r=0}^\infty 2^{-(k_0 + \dots + k_r)} \mid k \in \widehat{\mathcal{T}}_2 \}$. -/
theorem cantorSetE2_eq :
    cantorSetE2 = {x : ℝ | ∃ k ∈ infIndexSetGe 2,
      x = ∑' r : ℕ, (2 : ℝ)⁻¹ ^ prefixSumSeq k (r + 1)} := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, tau_apply k⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, (tau_apply k).symm⟩

/-- Branch maps $S_k(x) = \frac{1 + x}{2^{k+2}}$ ($k \in \mathbb{N}$) of the countable conformal IFS
generating $E_2$. -/
noncomputable def cantorE2Branch (k : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) * x

/-- Definitional formula for `MultipleZeta.RationalDeformation.cantorE2Branch`. -/
theorem cantorE2Branch_def (k : ℕ) :
    cantorE2Branch k = fun x : ℝ ↦ (2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) * x := rfl

/-- Pointwise evaluation formula for `MultipleZeta.RationalDeformation.cantorE2Branch`. -/
@[simp, grind =]
theorem cantorE2Branch_apply (k : ℕ) (x : ℝ) :
    cantorE2Branch k x = (2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) * x := rfl

private lemma fderiv_cantorE2Branch (k : ℕ) (x : ℝ) :
    HasFDerivAt (cantorE2Branch k) (((2 : ℝ)⁻¹ ^ (k + 2)) • ContinuousLinearMap.id ℝ ℝ) x :=
  (((hasFDerivAt_id x).const_smul ((2 : ℝ)⁻¹ ^ (k + 2))).const_add
    ((2 : ℝ)⁻¹ ^ (k + 2))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma wordMap_cantorE2Branch_fderiv (w : Dynamics.Word ℕ) (x : ℝ) :
    HasFDerivAt (Dynamics.wordMap cantorE2Branch w)
      ((Dynamics.wordProd (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 2)) w) • ContinuousLinearMap.id ℝ ℝ) x := by
  induction w with
  | nil => simpa [Dynamics.wordMap_nil, Dynamics.wordProd_nil] using hasFDerivAt_id x
  | cons k u ih =>
    rw [Dynamics.wordMap_cons, Dynamics.wordProd_cons]
    have hcomp :
        (((2 : ℝ)⁻¹ ^ (k + 2)) • ContinuousLinearMap.id ℝ ℝ).comp
          ((Dynamics.wordProd (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 2)) u) • ContinuousLinearMap.id ℝ ℝ) =
          (((2 : ℝ)⁻¹ ^ (k + 2) * Dynamics.wordProd (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 2)) u) •
            ContinuousLinearMap.id ℝ ℝ) := by
      ext; simp; ring
    exact hcomp ▸ (fderiv_cantorE2Branch k (Dynamics.wordMap cantorE2Branch u x)).comp x ih

/-- The countable affine system $\{S_k\}_{k \in \mathbb{N}}$ on $X = [0, 1]$ with ambient open
neighborhood $V = (-1/2, 3/2)$ is a conformal IFS (`Dynamics.IsConformalIFS`). -/
theorem isConformalIFS_cantorE2 :
    Dynamics.IsConformalIFS cantorE2Branch (Set.Icc (0 : ℝ) 1) (Set.Ioo (-1 / 2 : ℝ) (3 / 2)) := by
  have hpow_le : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) ≤ 1 / 4 := fun k ↦
    (pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
      (Nat.le_add_left 2 k)).trans_eq (by norm_num)
  refine ⟨inferInstance, ⟨0⟩, isCompact_Icc, isConnected_Icc zero_le_one,
    ⟨1 / 2, by rw [interior_Icc]; norm_num⟩,
    fun k x hx ↦ ?_,
    fun k x hx ↦ ?_,
    fun i j hij ↦ ?_,
    ⟨1 / 2, by norm_num, fun x hx r hr ↦ ?_⟩,
    isOpen_Ioo, isBounded_Ioo _ _, isConnected_Ioo (by norm_num),
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun k _ hx ↦ ?_,
    fun k ↦ ?_,
    fun k x _ y _ hxy ↦ ?_,
    fun k ↦ ?_,
    ⟨1, zero_lt_one, fun k ↦ ⟨0, fun x _ y _ ↦ ?_⟩⟩,
    fun k x _ ↦ ⟨((2 : ℝ)⁻¹ ^ (k + 2)) • ContinuousLinearMap.id ℝ ℝ, fderiv_cantorE2Branch k x,
      (2 : ℝ)⁻¹ ^ (k + 2), by positivity, LinearIsometry.id, rfl⟩,
    ⟨1 / 2, by norm_num, fun k x _ ↦ ?_⟩,
    ⟨1, le_rfl, fun w x _ y _ ↦ ?_⟩⟩
  · have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
    have h14 := hpow_le k
    rw [cantorE2Branch_apply]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · rw [interior_Icc] at hx ⊢
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
    have h14 := hpow_le k
    rw [cantorE2Branch_apply]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · dsimp only
    rw [interior_Icc, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ (i + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (by omega)
      have hi_gt : (2 : ℝ)⁻¹ ^ (i + 2) < cantorE2Branch i x := by
        rw [cantorE2Branch_apply]
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (i + 2) := by positivity
        nlinarith [hx.1]
      have hj_lt : cantorE2Branch j y < (2 : ℝ)⁻¹ ^ (j + 1) := by
        have hpos_j1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1) := by positivity
        calc cantorE2Branch j y
            = (2 : ℝ)⁻¹ ^ (j + 1) * (1 + y) / 2 := by rw [cantorE2Branch_apply, pow_succ']; ring
          _ < (2 : ℝ)⁻¹ ^ (j + 1) * 2 / 2 := by gcongr; linarith [hy.2]
          _ = (2 : ℝ)⁻¹ ^ (j + 1) := by ring
      linarith
    · have hle : (2 : ℝ)⁻¹ ^ (i + 1) ≤ (2 : ℝ)⁻¹ ^ (j + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (by omega)
      have hj_gt : (2 : ℝ)⁻¹ ^ (j + 2) < cantorE2Branch j y := by
        rw [cantorE2Branch_apply]
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 2) := by positivity
        nlinarith [hy.1]
      have hi_lt : cantorE2Branch i x < (2 : ℝ)⁻¹ ^ (i + 1) := by
        have hpos_i1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (i + 1) := by positivity
        calc cantorE2Branch i x
            = (2 : ℝ)⁻¹ ^ (i + 1) * (1 + x) / 2 := by rw [cantorE2Branch_apply, pow_succ']; ring
          _ < (2 : ℝ)⁻¹ ^ (i + 1) * 2 / 2 := by gcongr; linarith [hx.2]
          _ = (2 : ℝ)⁻¹ ^ (i + 1) := by ring
      linarith
  · rw [Module.finrank_self, pow_one, interior_Icc]
    have hvol : ∀ a b : ℝ, Set.Ioo a b ⊆ Metric.ball x r ∩ Set.Ioo (0 : ℝ) 1 → b - a = r / 2 →
        (1 / 2 : ℝ) * r ≤
          (volume (Metric.ball x r ∩ Set.Ioo (0 : ℝ) 1)).toReal := fun a b hs hba ↦ by
      have htr : (volume (Set.Ioo a b)).toReal ≤
          (volume (Metric.ball x r ∩ Set.Ioo (0 : ℝ) 1)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
          (measure_mono Set.inter_subset_left)) (measure_mono hs)
      rw [Real.volume_Ioo, hba, ENNReal.toReal_ofReal (by linarith [hr.1])] at htr
      linarith
    rcases le_or_gt x (1 / 2) with hx_le | hx_gt
    · exact hvol x (x + r / 2) (fun y hy ↦ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
        ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hr.2]⟩⟩) (by ring)
    · exact hvol (x - r / 2) x (fun y hy ↦ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
        ⟨by linarith [hy.1, hr.2], by linarith [hx.2, hy.2]⟩⟩) (by ring)
  · have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
    have h14 := hpow_le k
    rw [cantorE2Branch_apply]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · have h2inv : (2 : ℝ) ^ (k + 2) * (2 : ℝ)⁻¹ ^ (k + 2) = 1 := by rw [← mul_pow]; norm_num
    convert isOpen_Ioo (a := cantorE2Branch k (-1 / 2)) (b := cantorE2Branch k (3 / 2)) using 1
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(2 : ℝ) ^ (k + 2) * y - 1, ⟨?_, ?_⟩, ?_⟩⟩
    · rw [← hxy, cantorE2Branch_apply, cantorE2Branch_apply, cantorE2Branch_apply]
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · simp only [cantorE2Branch_apply, Set.mem_Ioo] at hy
      have hmul := mul_lt_mul_of_pos_left hy.1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 2))
      have hcancel : (2 : ℝ) ^ (k + 2) * ((2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) * (-1 / 2)) =
          1 / 2 := by
        calc (2 : ℝ) ^ (k + 2) * ((2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) * (-1 / 2))
            = (2 : ℝ) ^ (k + 2) * (2 : ℝ)⁻¹ ^ (k + 2) * (1 - 1 / 2) := by ring
          _ = 1 / 2 := by rw [h2inv]; norm_num
      linarith
    · simp only [cantorE2Branch_apply, Set.mem_Ioo] at hy
      have hmul := mul_lt_mul_of_pos_left hy.2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 2))
      have hcancel : (2 : ℝ) ^ (k + 2) * ((2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) * (3 / 2)) =
          5 / 2 := by
        calc (2 : ℝ) ^ (k + 2) * ((2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) * (3 / 2))
            = (2 : ℝ) ^ (k + 2) * (2 : ℝ)⁻¹ ^ (k + 2) * (1 + 3 / 2) := by ring
          _ = 5 / 2 := by rw [h2inv]; norm_num
      linarith
    · calc (2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) * ((2 : ℝ) ^ (k + 2) * y - 1)
          = ((2 : ℝ) ^ (k + 2) * (2 : ℝ)⁻¹ ^ (k + 2)) * y := by ring
        _ = y := by rw [h2inv, one_mul]
  · rw [cantorE2Branch_apply, cantorE2Branch_apply] at hxy
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
    nlinarith
  · have hfderiv_eq : fderiv ℝ (cantorE2Branch k) =
        fun _ ↦ ((2 : ℝ)⁻¹ ^ (k + 2)) • ContinuousLinearMap.id ℝ ℝ :=
      funext fun x ↦ (fderiv_cantorE2Branch k x).fderiv
    exact (contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (fderiv_cantorE2Branch k x).differentiableAt,
      by rw [hfderiv_eq]; exact continuous_const⟩).contDiffOn
  · simp [(fderiv_cantorE2Branch k x).fderiv, (fderiv_cantorE2Branch k y).fderiv]
  · change ‖fderiv ℝ (cantorE2Branch k) x‖ < 1 / 2
    rw [(fderiv_cantorE2Branch k x).fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith [hpow_le k]
  · rw [(wordMap_cantorE2Branch_fderiv w y).fderiv, (wordMap_cantorE2Branch_fderiv w x).fderiv,
      one_mul]

private lemma wordMap_cantorE2Branch_seqRestrict_zero (ω : ℕ → ℕ) (n : ℕ) :
    Dynamics.wordMap cantorE2Branch (Dynamics.seqRestrict ω n) 0 =
      ∑ r ∈ Finset.range n, (2 : ℝ)⁻¹ ^ prefixSumSeq (fun i ↦ ω i + 2) (r + 1) := by
  induction n generalizing ω with
  | zero => simp [Dynamics.seqRestrict_zero, Dynamics.wordMap_nil]
  | succ n ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.wordMap_cons, Function.comp_apply,
      cantorE2Branch_apply, ih (Dynamics.seqShift ω), Finset.sum_range_succ',
      prefixSumSeq_succ, prefixSumSeq_zero, zero_add, Finset.mul_sum]
    rw [add_comm ((2 : ℝ)⁻¹ ^ (ω 0 + 2))]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show prefixSumSeq (fun i ↦ ω i + 2) (r + 1 + 1) =
        (ω 0 + 2) + prefixSumSeq (fun i ↦ Dynamics.seqShift ω i + 2) (r + 1) by
      rw [show r + 1 + 1 = 1 + (r + 1) by ring, prefixSumSeq_add, prefixSumSeq_succ,
        prefixSumSeq_zero, zero_add]
      congr 1
      refine prefixSumSeq_congr fun j _ ↦ ?_
      rw [Dynamics.seqShift_apply, add_comm 1 j], ← pow_add]

/-- The Cantor set $E_2$ equals the limit set of `isConformalIFS_cantorE2`. -/
theorem cantorSetE2_eq_limitSet :
    cantorSetE2 = isConformalIFS_cantorE2.limitSet := by
  have hcoding : ∀ ω : ℕ → ℕ, isConformalIFS_cantorE2.codingMap ω = tau (fun i ↦ ω i + 2) := by
    intro ω
    have hk : (fun i ↦ ω i + 2) ∈ infIndexSet := mem_infIndexSet_iff.mpr fun i ↦ by omega
    obtain ⟨C, _, ξ, hξ, hdiam⟩ := isConformalIFS_cantorE2.exists_diam_wordMap_le_pow
    have h0_mem : ∀ n : ℕ,
        Dynamics.wordMap cantorE2Branch (Dynamics.seqRestrict ω n) 0 ∈
          Dynamics.wordMap cantorE2Branch (Dynamics.seqRestrict ω n) '' Set.Icc (0 : ℝ) 1 :=
      fun n ↦ Set.mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
    have hdist_le : ∀ n : ℕ,
        dist (isConformalIFS_cantorE2.codingMap ω)
          (Dynamics.wordMap cantorE2Branch (Dynamics.seqRestrict ω n) 0) ≤ C * ξ ^ n := fun n ↦ by
      have hmem1 := isConformalIFS_cantorE2.codingMap_mem_wordMap_image ω n
      have hmem2 := h0_mem n
      have hle := Metric.dist_le_diam_of_mem
        (isConformalIFS_cantorE2.isCompact_wordMap_image_X (Dynamics.seqRestrict ω n)).isBounded
        hmem1 hmem2
      refine hle.trans ?_
      simpa [Dynamics.length_seqRestrict] using hdiam (Dynamics.seqRestrict ω n)
    have hzero_tend : Tendsto (fun n : ℕ ↦ C * ξ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
    have htend_coding : Tendsto (fun n : ℕ ↦
        Dynamics.wordMap cantorE2Branch (Dynamics.seqRestrict ω n) 0) atTop
        (𝓝 (isConformalIFS_cantorE2.codingMap ω)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hzero_tend
      rw [dist_comm]
      exact hdist_le n
    have htend_tau : Tendsto (fun n : ℕ ↦
        Dynamics.wordMap cantorE2Branch (Dynamics.seqRestrict ω n) 0) atTop
        (𝓝 (tau (fun i ↦ ω i + 2))) := by
      simp_rw [wordMap_cantorE2Branch_seqRestrict_zero]
      rw [tau_apply]
      exact (summable_tau hk).tendsto_sum_tsum_nat
    exact tendsto_nhds_unique htend_coding htend_tau
  rw [Dynamics.IsConformalIFS.limitSet_def]
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun i ↦ k i - 2, ?_⟩
    rw [hcoding]
    congr 1
    ext i
    have := mem_infIndexSetGe_iff.mp hk i
    omega
  · rintro ⟨ω, rfl⟩
    exact ⟨fun i ↦ ω i + 2, mem_infIndexSetGe_iff.mpr fun i ↦ by omega, (hcoding ω).symm⟩

/-- The Hausdorff dimension of $E_2$ is $\frac{\log((1 + \sqrt{5})/2)}{\log 2}$. -/
theorem dimH_cantorSetE2 :
    dimH cantorSetE2 = ENNReal.ofReal (Real.log ((1 + Real.sqrt 5) / 2) / Real.log 2) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let s : ℝ := Real.log φ / Real.log 2
  have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [← Real.sqrt_sq zero_le_two]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ_gt1 : 1 < φ := by dsimp [φ]; linarith
  have hφ_pos : 0 < φ := zero_lt_one.trans hφ_gt1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs_nn : 0 ≤ s := div_nonneg (Real.log_pos hφ_gt1).le hlog2.le
  have hφ_sq : φ ^ 2 = φ + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [φ]; nlinarith
  have h2s : (2 : ℝ) ^ s = φ := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    dsimp [s]
    rw [mul_div_cancel₀ _ hlog2.ne', Real.exp_log hφ_pos]
  have hsim : ∀ k : ℕ, ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2),
      ‖fderiv ℝ (cantorE2Branch k) x‖ = (2 : ℝ)⁻¹ ^ (k + 2) := fun k x _ ↦ by
    rw [(fderiv_cantorE2Branch k x).fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg (by positivity)]
  rw [cantorSetE2_eq_limitSet]
  refine isConformalIFS_cantorE2.dimH_limitSet_eq_of_similarity_tsum_eq_one hsim hs_nn ?_
  have hterm : (fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ (k + 2)) ^ s) =
      fun k : ℕ ↦ (φ⁻¹ ^ 2) * (φ⁻¹) ^ k := by
    ext k
    rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (k + 2), ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.inv_rpow zero_le_two, h2s, Real.rpow_natCast, inv_pow,
      ← inv_pow, pow_add, mul_comm (φ⁻¹ ^ k)]
  have hφ_inv_lt : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ_gt1
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hφ_inv_lt]
  have hprod : φ ^ 2 * (1 - φ⁻¹) = 1 := by
    have h1 : φ ^ 2 * φ⁻¹ = φ := by rw [sq, mul_assoc, mul_inv_cancel₀ hφ_pos.ne', mul_one]
    linarith [show φ ^ 2 * (1 - φ⁻¹) = φ ^ 2 - φ ^ 2 * φ⁻¹ by ring]
  rw [inv_pow, ← mul_inv, hprod, inv_one]

/-- Quantitative bi-Lipschitz transfer for functions on $\widehat{\mathcal{T}}_2$ satisfying
two-sided $2^{-(k_1+\dots+k_{r_0})}$ prefix-difference bounds. -/
theorem biLipschitzOnWith_of_tau_sub_bounds_ge_two {f : (ℕ → ℕ) → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf : ∀ k ∈ infIndexSetGe 2, ∀ l ∈ infIndexSetGe 2, ∀ r₀ : ℕ,
      (∀ i < r₀, k i = l i) → k r₀ < l r₀ →
      c₁ * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) ≤ f k - f l ∧
        f k - f l ≤ c₂ * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1)) :
    BiLipschitzOnWith (Real.toNNReal ((4 / 3 : ℝ) / c₁)) (Real.toNNReal (c₂ / (1 / 3 : ℝ)))
      (f ∘ tauInv) cantorSetE2 := by
  rw [cantorSetE2_def]
  exact biLipschitzOnWith_of_prefix_bounds (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (0 : ℝ) < 4 / 3) hc₁ hc₂
    (fun _ ⟨k, hk, hkx⟩ ↦ by
      rw [← hkx, tauInv_tau (infIndexSetGe_subset_infIndexSet (by decide) hk)]
      exact hk)
    (fun _ ⟨k, hk, hkx⟩ ↦ by
      rw [← hkx, tauInv_tau (infIndexSetGe_subset_infIndexSet (by decide) hk)])
    (fun _ _ ↦ by positivity)
    (fun k hk l hl r₀ hpre hlt ↦ tau_sub_tau_bounds_ge_two hk hl hpre hlt) hf

/-- Any function on $\widehat{\mathcal{T}}_2$ satisfying two-sided $2^{-(k_1+\dots+k_{r_0})}$
prefix-difference bounds has image Hausdorff dimension $\frac{\log((1 + \sqrt{5})/2)}{\log 2}$. -/
theorem dimH_image_of_tau_sub_bounds_ge_two {f : (ℕ → ℕ) → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf : ∀ k ∈ infIndexSetGe 2, ∀ l ∈ infIndexSetGe 2, ∀ r₀ : ℕ,
      (∀ i < r₀, k i = l i) → k r₀ < l r₀ →
      c₁ * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) ≤ f k - f l ∧
        f k - f l ≤ c₂ * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1)) :
    dimH (f '' infIndexSetGe 2) =
      ENNReal.ofReal (Real.log ((1 + Real.sqrt 5) / 2) / Real.log 2) := by
  have himg : (f ∘ tauInv) '' cantorSetE2 = f '' infIndexSetGe 2 := by
    rw [cantorSetE2_def]
    ext y
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by
        simp [tauInv_tau (infIndexSetGe_subset_infIndexSet (by decide) hk)]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨tau k, ⟨k, hk, rfl⟩, by
        simp [tauInv_tau (infIndexSetGe_subset_infIndexSet (by decide) hk)]⟩
  rw [← himg,
    dimH_image_of_biLipschitzOnWith (biLipschitzOnWith_of_tau_sub_bounds_ge_two hc₁ hc₂ hf),
    dimH_cantorSetE2]

end GoldenRatioCantorE2

end Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation
