module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, Yeshwanth Cherapanamjeri,
   "Statistical Barriers to Affine-equivariant Estimation", arXiv:2310.10758,
   https://arxiv.org/abs/2310.10758v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2310_10758.IntrinsicBarycenter

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# High-Dimensional Median, Directional Outlyingness, and Existence

Formalizes Section 4 (`content/algorithm.tex`, `alg:gentuk`, `thm:gen_tuk_existence`) together
with the one-dimensional outlyingness and Tukey depth definitions from Section 2
(`content/related_work.tex`) and Section 4 (`content/algorithm.tex`) for Chen–Cherapanamjeri
(`arXiv:2310.10758v1`), building on `IntrinsicBarycenter`.

## Main declarations

- **Motivating depth and outlyingness definitions**: `tukeyDepth1D`, `tukeyDepth`, `empMedian`,
  `empMad`, `stahelDonohoOutlyingness1D`, `stahelDonohoOutlyingness`, `minTrimmedSubset`,
  `minTrimmedOutlyingness1D`, `minTrimmedOutlyingness`.
- **Generalized Tukey median (`alg:gentuk`) & existence (`thm:gen_tuk_existence`)**:
  `subsetMean`, `subsetAbsDev`, `trimmedValidSets`, `trimmedBand`, `trimmedMedianSet`,
  `highDimMedian`, `genTuk_intersection_dim_one_counterexample`, `trimmedMedianSet_convex`,
  `trimmedMedianSet_isCompact`, `trimmedMedianSet_nonempty` (for all `d ≥ 1`, `k ≥ 1`),
  `highDimMedian_mem_trimmedMedianSet`, `highDimMedian_trimmed_bound`,
  `minTrimmedOutlyingness_highDimMedian_le_two`, and `highDimMedian_affineEquiv`.
-/

public section

open scoped RealInnerProductSpace Pointwise ENNReal

namespace Papers.arxiv_2310_10758

section OutlyingnessAndDepth

/-- One-dimensional Tukey depth of `y : ℝ` relative to a finite sample `Y : Fin k → ℝ`. -/
noncomputable def tukeyDepth1D {k : ℕ} (y : ℝ) (Y : Fin k → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * min
    ((Finset.univ.filter fun i : Fin k ↦ y ≤ Y i).card : ℝ)
    ((Finset.univ.filter fun i : Fin k ↦ Y i ≤ y).card : ℝ)

/-- Definitional unfolding lemma for `tukeyDepth1D`. -/
theorem tukeyDepth1D_def {k : ℕ} (y : ℝ) (Y : Fin k → ℝ) :
    tukeyDepth1D y Y = (k : ℝ)⁻¹ * min
      ((Finset.univ.filter fun i : Fin k ↦ y ≤ Y i).card : ℝ)
      ((Finset.univ.filter fun i : Fin k ↦ Y i ≤ y).card : ℝ) := by rfl

/-- High-dimensional Tukey depth `D^d_τ(x; X)` as the infimum of directional 1D Tukey depths
over unit directions `u ∈ S^{d-1}`. -/
noncomputable def tukeyDepth {d k : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (X : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    tukeyDepth1D ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫
      (fun i ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), X i⟫)

/-- Definitional unfolding lemma for `tukeyDepth`. -/
theorem tukeyDepth_def {d k : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    tukeyDepth x X = ⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      tukeyDepth1D ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫
        (fun i ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), X i⟫) := by rfl

/-- Empirical one-dimensional median `Med(Y)` of a sample `Y : Fin k → ℝ` (using
`ProbabilityTheory.centralSampleMedian` for `k ≥ 1`, and `0` when `k = 0`). -/
noncomputable def empMedian {k : ℕ} (Y : Fin k → ℝ) : ℝ :=
  if h : 0 < k then
    have : NeZero k := ⟨h.ne'⟩
    ProbabilityTheory.centralSampleMedian Y
  else 0

/-- Definitional unfolding lemma for `empMedian`. -/
theorem empMedian_def {k : ℕ} (Y : Fin k → ℝ) :
    empMedian Y = if h : 0 < k then
      have : NeZero k := ⟨h.ne'⟩
      ProbabilityTheory.centralSampleMedian Y
    else 0 := by rfl

/-- For nonempty samples (`[NeZero k]`), `empMedian` coincides with
`ProbabilityTheory.centralSampleMedian`. -/
@[simp]
lemma empMedian_eq_centralSampleMedian {k : ℕ} [NeZero k] (Y : Fin k → ℝ) :
    empMedian Y = ProbabilityTheory.centralSampleMedian Y := by
  simp [empMedian, NeZero.pos k]

/-- Empirical median absolute deviation `MAD(Y) = Med({|y_i - Med(Y)|}_{i=1}^k)`. -/
noncomputable def empMad {k : ℕ} (Y : Fin k → ℝ) : ℝ :=
  empMedian (fun i ↦ |Y i - empMedian Y|)

/-- Definitional unfolding lemma for `empMad`. -/
theorem empMad_def {k : ℕ} (Y : Fin k → ℝ) :
    empMad Y = empMedian (fun i ↦ |Y i - empMedian Y|) := by rfl

/-- One-dimensional Stahel–Donoho outlyingness `D^1_SD(y; Y) = |y - Med(Y)| / MAD(Y)` in `ℝ≥0∞`,
taking `⊤` when `MAD(Y) = 0` and `y ≠ Med(Y)`, and `0` when `y = Med(Y)`. -/
noncomputable def stahelDonohoOutlyingness1D {k : ℕ} (y : ℝ) (Y : Fin k → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |y - empMedian Y| / ENNReal.ofReal (empMad Y)

/-- Definitional unfolding lemma for `stahelDonohoOutlyingness1D`. -/
theorem stahelDonohoOutlyingness1D_def {k : ℕ} (y : ℝ) (Y : Fin k → ℝ) :
    stahelDonohoOutlyingness1D y Y =
      ENNReal.ofReal |y - empMedian Y| / ENNReal.ofReal (empMad Y) := by rfl

/-- Stahel–Donoho outlyingness `D^d_SD(x; X)` as the supremum of directional 1D Stahel–Donoho
outlyingness over unit directions `u ∈ S^{d-1}`. -/
noncomputable def stahelDonohoOutlyingness {d k : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (X : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    stahelDonohoOutlyingness1D ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫
      (fun i ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), X i⟫)

/-- Definitional unfolding lemma for `stahelDonohoOutlyingness`. -/
theorem stahelDonohoOutlyingness_def {d k : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    stahelDonohoOutlyingness x X = ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      stahelDonohoOutlyingness1D ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫
        (fun i ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), X i⟫) := by rfl

end OutlyingnessAndDepth

section HighDimMedian

/-- Subset empirical mean `μ_S(Y) = |S|⁻¹ ∑_{i ∈ S} y_i`. -/
noncomputable def subsetMean {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ i ∈ S, y i

/-- Definitional unfolding lemma for `subsetMean`. -/
theorem subsetMean_def {k : ℕ} (S : Finset (Fin k)) :
    subsetMean S = fun y ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, y i := by rfl

/-- Pointwise evaluation of `subsetMean`. -/
@[simp]
theorem subsetMean_apply {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ℝ) :
    subsetMean S y = (S.card : ℝ)⁻¹ * ∑ i ∈ S, y i := by rfl

/-- Subset mean absolute deviation `σ_{1,S}(Y) = |S|⁻¹ ∑_{i ∈ S} |y_i - μ_S(Y)|`. -/
noncomputable def subsetAbsDev {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ i ∈ S, |y i - subsetMean S y|

/-- Definitional unfolding lemma for `subsetAbsDev`. -/
theorem subsetAbsDev_def {k : ℕ} (S : Finset (Fin k)) :
    subsetAbsDev S = fun y ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, |y i - subsetMean S y| := by rfl

/-- Pointwise evaluation of `subsetAbsDev`. -/
@[simp]
theorem subsetAbsDev_apply {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ℝ) :
    subsetAbsDev S y = (S.card : ℝ)⁻¹ * ∑ i ∈ S, |y i - subsetMean S y| := by rfl

lemma subsetAbsDev_nonneg {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ℝ) :
    0 ≤ subsetAbsDev S y := by
  rw [subsetAbsDev_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma subsetMean_affine {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) (a b : ℝ)
    (y : Fin k → ℝ) :
    subsetMean S (fun i ↦ a * y i + b) = a * subsetMean S y + b := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simp only [subsetMean_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, mul_add]
  field_simp [hcard]

lemma subsetAbsDev_affine {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) (a b : ℝ)
    (y : Fin k → ℝ) :
    subsetAbsDev S (fun i ↦ a * y i + b) = |a| * subsetAbsDev S y := by
  simp only [subsetAbsDev_apply, subsetMean_affine hS a b y]
  have hsub : ∀ i ∈ S, |(a * y i + b) - (a * subsetMean S y + b)| =
      |a| * |y i - subsetMean S y| := fun i _ ↦ by
    rw [show (a * y i + b) - (a * subsetMean S y + b) = a * (y i - subsetMean S y) by ring,
      abs_mul]
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
  ring

/-- Valid high-retention subset family `𝓢 = {S ⊆ [k] : |S| ≥ (1 - 1/(3d)) k}` (`alg:gentuk`). -/
def trimmedValidSets (d k : ℕ) : Set (Finset (Fin k)) :=
  {S : Finset (Fin k) | (1 - 1 / (3 * (d : ℝ))) * (k : ℝ) ≤ (S.card : ℝ)}

/-- Definitional unfolding lemma for `trimmedValidSets`. -/
theorem trimmedValidSets_def (d k : ℕ) :
    trimmedValidSets d k =
      {S : Finset (Fin k) | (1 - 1 / (3 * (d : ℝ))) * (k : ℝ) ≤ (S.card : ℝ)} := by rfl

/-- Membership characterization for `trimmedValidSets`. -/
@[simp]
theorem mem_trimmedValidSets_iff {d k : ℕ} {S : Finset (Fin k)} :
    S ∈ trimmedValidSets d k ↔ (1 - 1 / (3 * (d : ℝ))) * (k : ℝ) ≤ (S.card : ℝ) := by rfl

lemma univ_mem_trimmedValidSets (d k : ℕ) :
    (Finset.univ : Finset (Fin k)) ∈ trimmedValidSets d k := by
  rw [mem_trimmedValidSets_iff, Finset.card_univ, Fintype.card_fin]
  have h1 : 1 - 1 / (3 * (d : ℝ)) ≤ 1 := by
    have : 0 ≤ 1 / (3 * (d : ℝ)) := by positivity
    linarith
  exact mul_le_of_le_one_left (Nat.cast_nonneg k) h1

lemma nonempty_of_mem_trimmedValidSets {d k : ℕ} [NeZero d] [NeZero k]
    {S : Finset (Fin k)} (hS : S ∈ trimmedValidSets d k) : S.Nonempty := by
  rw [mem_trimmedValidSets_iff] at hS
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have h1 : 1 / (3 * (d : ℝ)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpos : (0 : ℝ) < S.card := by nlinarith
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

/-- Minimizing subset `S ∈ trimmedValidSets d k` for `subsetAbsDev S Y`. -/
noncomputable def minTrimmedSubset (d : ℕ) {k : ℕ} (Y : Fin k → ℝ) : Finset (Fin k) := by
  classical
  let valid : Finset (Finset (Fin k)) := Finset.univ.filter (· ∈ trimmedValidSets d k)
  have hvalid : valid.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, univ_mem_trimmedValidSets d k⟩⟩
  exact (Finset.exists_min_image valid (fun S ↦ subsetAbsDev S Y) hvalid).choose

lemma minTrimmedSubset_mem (d : ℕ) {k : ℕ} (Y : Fin k → ℝ) :
    minTrimmedSubset d Y ∈ trimmedValidSets d k := by
  classical
  let valid : Finset (Finset (Fin k)) := Finset.univ.filter (· ∈ trimmedValidSets d k)
  have hvalid : valid.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, univ_mem_trimmedValidSets d k⟩⟩
  exact (Finset.mem_filter.mp
    (Finset.exists_min_image valid (fun S ↦ subsetAbsDev S Y) hvalid).choose_spec.1).2

lemma subsetAbsDev_minTrimmedSubset_le (d : ℕ) {k : ℕ} (Y : Fin k → ℝ)
    {S : Finset (Fin k)} (hS : S ∈ trimmedValidSets d k) :
    subsetAbsDev (minTrimmedSubset d Y) Y ≤ subsetAbsDev S Y := by
  classical
  let valid : Finset (Finset (Fin k)) := Finset.univ.filter (· ∈ trimmedValidSets d k)
  have hvalid : valid.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, univ_mem_trimmedValidSets d k⟩⟩
  exact (Finset.exists_min_image valid (fun T ↦ subsetAbsDev T Y) hvalid).choose_spec.2
    S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)

/-- One-dimensional trimmed outlyingness `D^1_{Ours}(y; Y)` (`content/algorithm.tex:15-20`). -/
noncomputable def minTrimmedOutlyingness1D (d : ℕ) {k : ℕ} (y : ℝ) (Y : Fin k → ℝ) : ℝ≥0∞ :=
  let S := minTrimmedSubset d Y
  ENNReal.ofReal |y - subsetMean S Y| / ENNReal.ofReal (subsetAbsDev S Y)

/-- Definitional unfolding lemma for `minTrimmedOutlyingness1D`. -/
theorem minTrimmedOutlyingness1D_def (d : ℕ) {k : ℕ} (y : ℝ) (Y : Fin k → ℝ) :
    minTrimmedOutlyingness1D d y Y =
      let S := minTrimmedSubset d Y
      ENNReal.ofReal |y - subsetMean S Y| / ENNReal.ofReal (subsetAbsDev S Y) := by rfl

/-- Directional trimmed outlyingness `D^d_{Ours}(x; X)` (`content/algorithm.tex:21`). -/
noncomputable def minTrimmedOutlyingness {d k : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (X : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    minTrimmedOutlyingness1D d ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫
      (fun i ↦ ⟪(v : EuclideanSpace ℝ (Fin d)), X i⟫)

/-- Definitional unfolding lemma for `minTrimmedOutlyingness`. -/
theorem minTrimmedOutlyingness_def {d k : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    minTrimmedOutlyingness x X = ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      minTrimmedOutlyingness1D d ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫
        (fun i ↦ ⟪(v : EuclideanSpace ℝ (Fin d)), X i⟫) := by rfl

/-- Directional trimmed convex compact band `T_{v,S}` in Algorithm 1 (`alg:gentuk`). -/
def trimmedBand {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin k)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) |
      |⟪x, v⟫ - subsetMean S (fun i ↦ ⟪v, X i⟫)| ≤
        2 * subsetAbsDev S (fun i ↦ ⟪v, X i⟫)} ∩
    convexHull ℝ (Set.range X)

/-- Definitional unfolding lemma for `trimmedBand`. -/
theorem trimmedBand_def {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin k)) :
    trimmedBand X v S =
      {x : EuclideanSpace ℝ (Fin d) |
          |⟪x, v⟫ - subsetMean S (fun i ↦ ⟪v, X i⟫)| ≤
            2 * subsetAbsDev S (fun i ↦ ⟪v, X i⟫)} ∩
        convexHull ℝ (Set.range X) := by rfl

/-- Membership characterization for `trimmedBand`. -/
@[simp]
theorem mem_trimmedBand_iff {d k : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {S : Finset (Fin k)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ trimmedBand X v S ↔
      |⟪x, v⟫ - subsetMean S (fun i ↦ ⟪v, X i⟫)| ≤
        2 * subsetAbsDev S (fun i ↦ ⟪v, X i⟫) ∧
        x ∈ convexHull ℝ (Set.range X) := by rfl

private lemma trimmedBand_slab_convex {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin k)) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) |
      |⟪x, v⟫ - subsetMean S (fun i ↦ ⟪v, X i⟫)| ≤
        2 * subsetAbsDev S (fun i ↦ ⟪v, X i⟫)} := by
  let μ := subsetMean S (fun i ↦ ⟪v, X i⟫)
  let σ := subsetAbsDev S (fun i ↦ ⟪v, X i⟫)
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ⟪x, v⟫
      map_add' := fun x y ↦ inner_add_left x y v
      map_smul' := fun r x ↦ by simp [inner_smul_left] }
  have hpre : {x : EuclideanSpace ℝ (Fin d) | |⟪x, v⟫ - μ| ≤ 2 * σ} =
      L ⁻¹' Set.Icc (μ - 2 * σ) (μ + 2 * σ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, L, LinearMap.coe_mk, AddHom.coe_mk,
      abs_sub_le_iff]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hpre]
  exact (convex_Icc _ _).linear_preimage L

private lemma trimmedBand_slab_isClosed {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin k)) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) |
      |⟪x, v⟫ - subsetMean S (fun i ↦ ⟪v, X i⟫)| ≤
        2 * subsetAbsDev S (fun i ↦ ⟪v, X i⟫)} := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      |⟪x, v⟫ - subsetMean S (fun i ↦ ⟪v, X i⟫)|) :=
    ((continuous_id.inner continuous_const).sub continuous_const).abs
  exact isClosed_Iic.preimage hcont

lemma trimmedBand_convex {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin k)) :
    Convex ℝ (trimmedBand X v S) :=
  (trimmedBand_slab_convex X v S).inter (convex_convexHull ℝ _)

lemma trimmedBand_isCompact {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin k)) :
    IsCompact (trimmedBand X v S) :=
  ((Set.finite_range X).isCompact_convexHull ℝ).inter_left (trimmedBand_slab_isClosed X v S)

/-- Generalized Tukey median set `T = ⋂_{v ∈ S^{d-1}, S ∈ 𝓢} T_{v,S}` (`alg:gentuk`). -/
def trimmedMedianSet {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    ⋂ S ∈ trimmedValidSets d k, trimmedBand X v S

/-- Definitional unfolding lemma for `trimmedMedianSet`. -/
theorem trimmedMedianSet_def {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    trimmedMedianSet X =
      ⋂ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⋂ S ∈ trimmedValidSets d k, trimmedBand X v S := by rfl

lemma mem_trimmedMedianSet_iff {d k : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ trimmedMedianSet X ↔
      ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ S ∈ trimmedValidSets d k, x ∈ trimmedBand X v S := by
  simp [trimmedMedianSet]

/-- Output `μ̂(X) = affineBarycenter T` of Algorithm 1 (`alg:gentuk`). -/
noncomputable def highDimMedian {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  affineBarycenter (trimmedMedianSet X)

/-- Definitional unfolding lemma for `highDimMedian`. -/
theorem highDimMedian_def {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    highDimMedian X = affineBarycenter (trimmedMedianSet X) := by rfl

/-- The feasible set `T` in Algorithm 1 is convex. -/
theorem trimmedMedianSet_convex {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (trimmedMedianSet X) :=
  convex_iInter fun v ↦ convex_iInter fun S ↦ convex_iInter fun _ ↦ trimmedBand_convex X v S

private lemma exists_unit_sphere (d : ℕ) [NeZero d] :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  exact ⟨EuclideanSpace.single i₀ 1, by simp [PiLp.norm_single]⟩

/-- For `d ≥ 1`, the feasible set `T` in Algorithm 1 is compact. -/
theorem trimmedMedianSet_isCompact {d k : ℕ} [NeZero d] (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsCompact (trimmedMedianSet X) := by
  obtain ⟨v₀, hv₀⟩ := exists_unit_sphere d
  have hsub : trimmedMedianSet X ⊆ trimmedBand X v₀ Finset.univ := by
    intro x hx
    exact (mem_trimmedMedianSet_iff.mp hx) ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩
      Finset.univ (univ_mem_trimmedValidSets d k)
  have hclosed : IsClosed (trimmedMedianSet X) :=
    isClosed_iInter fun v ↦ isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
      (trimmedBand_isCompact X v S).isClosed
  exact (trimmedBand_isCompact X v₀ Finset.univ).of_isClosed_subset hclosed hsub

/-- **Counterexample to `|R| ≥ k/2` at `d = 1`** (`content/algorithm.tex:60`): for `d = 1`
and `k = 3`, `S₀ = {0, 1}` and `S₁ = {1, 2}` belong to `trimmedValidSets 1 3`, yet
`|(S₀ ∩ S₁)| = 1 < 3 / 2`. -/
theorem genTuk_intersection_dim_one_counterexample :
    ∃ S₀ S₁ : Finset (Fin 3),
      S₀ ∈ trimmedValidSets 1 3 ∧ S₁ ∈ trimmedValidSets 1 3 ∧
        ((S₀ ∩ S₁).card : ℝ) < (3 : ℝ) / 2 := by
  refine ⟨{0, 1}, {1, 2}, ?_, ?_, ?_⟩
  · rw [mem_trimmedValidSets_iff]; norm_num
  · rw [mem_trimmedValidSets_iff]; norm_num
  · have h : (({0, 1} : Finset (Fin 3)) ∩ {1, 2}).card = 1 := by decide
    rw [h]; norm_num

/-- **Existence part of `thm:gen_tuk_existence`**: for all `d ≥ 1` and `k ≥ 1`, the feasible
intersection `T = trimmedMedianSet X` is nonempty. The proof strengthens the paper's `|R| ≥ k/2`
estimate (`content/algorithm.tex:60`, which fails for `d = 1`) via the sharp intersection
estimate `|R| ≥ |S| - d · ν · k ≥ |S|/2` valid for every `d ≥ 1`. -/
theorem trimmedMedianSet_nonempty {d k : ℕ} [NeZero d] [NeZero k]
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    (trimmedMedianSet X).Nonempty := by
  let ι := {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Finset (Fin k) //
    p.2 ∈ trimmedValidSets d k}
  let F : ι → Set (EuclideanSpace ℝ (Fin d)) := fun p ↦ trimmedBand X p.1.1 p.1.2
  have hEq : trimmedMedianSet X = ⋂ p : ι, F p := by
    ext x
    simp [trimmedMedianSet, F, ι]
  rw [hEq]
  refine Convex.helly_theorem_compact' (𝕜 := ℝ)
    (fun p ↦ trimmedBand_convex X p.1.1 p.1.2)
    (fun p ↦ trimmedBand_isCompact X p.1.1 p.1.2) fun I hI ↦ ?_
  rw [finrank_euclideanSpace_fin] at hI
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp
  obtain ⟨p₀, hp₀I⟩ := hIne
  let R : Finset (Fin k) := Finset.univ.filter fun i ↦ ∀ p ∈ I, i ∈ p.1.2
  have hR_sub : ∀ p ∈ I, R ⊆ p.1.2 := fun p hp i hi ↦
    (Finset.mem_filter.mp hi).2 p hp
  have hR_card : (p₀.1.2.card : ℝ) ≤ 2 * (R.card : ℝ) := by
    have hdiff_sub : p₀.1.2 \ R ⊆ (I.erase p₀).biUnion (fun p ↦ p.1.2ᶜ) := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      have hex : ∃ p ∈ I, i ∉ p.1.2 := by
        by_contra hnone
        push Not at hnone
        exact hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩)
      obtain ⟨p, hpI, hip⟩ := hex
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_erase.mpr ⟨?_, hpI⟩, Finset.mem_compl.mpr hip⟩
      rintro rfl
      exact hip hi.1
    have hcomp_bound : ∀ p : ι, ((p.1.2ᶜ).card : ℝ) ≤ 1 / (3 * (d : ℝ)) * (k : ℝ) := by
      intro p
      have hp := p.2
      rw [mem_trimmedValidSets_iff] at hp
      have hcard_c : p.1.2ᶜ.card + p.1.2.card = k := by
        simp [Finset.card_compl_add_card]
      have hcast : ((p.1.2ᶜ).card : ℝ) = (k : ℝ) - (p.1.2.card : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hcard_c
        push_cast at this
        linarith
      linarith
    have hdiff_card : ((p₀.1.2 \ R).card : ℝ) ≤ (k : ℝ) / 3 := by
      have h1 : ((p₀.1.2 \ R).card : ℝ) ≤
          ((I.erase p₀).biUnion (fun p ↦ p.1.2ᶜ)).card := by
        exact_mod_cast Finset.card_le_card hdiff_sub
      have h2 : (((I.erase p₀).biUnion (fun p ↦ p.1.2ᶜ)).card : ℝ) ≤
          ∑ p ∈ I.erase p₀, ((p.1.2ᶜ).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h3 : ∑ p ∈ I.erase p₀, ((p.1.2ᶜ).card : ℝ) ≤
          ((I.erase p₀).card : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) := by
        calc
          ∑ p ∈ I.erase p₀, ((p.1.2ᶜ).card : ℝ) ≤
              ∑ _p ∈ I.erase p₀, (1 / (3 * (d : ℝ)) * (k : ℝ)) :=
            Finset.sum_le_sum fun p _ ↦ hcomp_bound p
          _ = ((I.erase p₀).card : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) := by
            simp [nsmul_eq_mul]
      have hIerase : ((I.erase p₀).card : ℝ) ≤ d := by
        have := Finset.card_erase_lt_of_mem hp₀I
        exact_mod_cast (show (I.erase p₀).card ≤ d by omega)
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h4 : ((I.erase p₀).card : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) ≤ (k : ℝ) / 3 := by
        calc
          ((I.erase p₀).card : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) ≤
              (d : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) := by
            gcongr
          _ = (k : ℝ) / 3 := by
            field_simp [hdpos.ne']
      linarith
    have hsplit : R.card + (p₀.1.2 \ R).card = p₀.1.2.card := by
      have h := Finset.card_sdiff_add_card_inter p₀.1.2 R
      rw [Finset.inter_eq_right.mpr (hR_sub p₀ hp₀I)] at h
      omega
    have hR_eq : (R.card : ℝ) = (p₀.1.2.card : ℝ) - ((p₀.1.2 \ R).card : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hsplit
      push_cast at this
      linarith
    have hp₀_valid := p₀.2
    rw [mem_trimmedValidSets_iff] at hp₀_valid
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h13d : 1 / (3 * (d : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hp₀_ge : (2 / 3 : ℝ) * (k : ℝ) ≤ (p₀.1.2.card : ℝ) := by nlinarith
    linarith
  have hR_ne : R.Nonempty := by
    have hp₀_ne := nonempty_of_mem_trimmedValidSets p₀.2
    have hpos : (0 : ℝ) < R.card := by
      have : (0 : ℝ) < p₀.1.2.card := Nat.cast_pos.mpr hp₀_ne.card_pos
      linarith
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  let μ_R : EuclideanSpace ℝ (Fin d) := (R.card : ℝ)⁻¹ • ∑ i ∈ R, X i
  refine ⟨μ_R, Set.mem_iInter₂.mpr fun p hpI ↦ ?_⟩
  rw [mem_trimmedBand_iff]
  refine ⟨?_, ?_⟩
  · have hsum_w : ∑ _i ∈ R, (R.card : ℝ)⁻¹ = 1 := by
      have hcard : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_ne.card_ne_zero
      simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
    let y : Fin k → ℝ := fun i ↦ ⟪(p.1.1 : EuclideanSpace ℝ (Fin d)), X i⟫
    let μ_S : ℝ := subsetMean p.1.2 y
    have hinner : ⟪μ_R, (p.1.1 : EuclideanSpace ℝ (Fin d))⟫ - μ_S =
        (R.card : ℝ)⁻¹ * ∑ i ∈ R, (y i - μ_S) := by
      have hdot : ⟪μ_R, (p.1.1 : EuclideanSpace ℝ (Fin d))⟫ =
          (R.card : ℝ)⁻¹ * ∑ i ∈ R, y i := by
        simp only [μ_R, y, real_inner_smul_left, sum_inner]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
      have hcard : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_ne.card_ne_zero
      rw [hdot, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
      congr 1
      field_simp [hcard]
    have hR_sub_p : R ⊆ p.1.2 := hR_sub p hpI
    have hp_ne : p.1.2.Nonempty := nonempty_of_mem_trimmedValidSets p.2
    have hp_card : (p.1.2.card : ℝ) ≤ 2 * (R.card : ℝ) := by
      have hp_valid := p.2
      have hR_diff_p : ((p.1.2 \ R).card : ℝ) ≤ (k : ℝ) / 3 := by
        have hdiff_sub : p.1.2 \ R ⊆ (I.erase p).biUnion (fun q ↦ q.1.2ᶜ) := by
          intro i hi
          rw [Finset.mem_sdiff] at hi
          have hex : ∃ q ∈ I, i ∉ q.1.2 := by
            by_contra hnone
            push Not at hnone
            exact hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩)
          obtain ⟨q, hqI, hiq⟩ := hex
          refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_erase.mpr ⟨?_, hqI⟩,
            Finset.mem_compl.mpr hiq⟩
          rintro rfl
          exact hiq hi.1
        have h1 : ((p.1.2 \ R).card : ℝ) ≤ ((I.erase p).biUnion (fun q ↦ q.1.2ᶜ)).card := by
          exact_mod_cast Finset.card_le_card hdiff_sub
        have h2 : (((I.erase p).biUnion (fun q ↦ q.1.2ᶜ)).card : ℝ) ≤
            ∑ q ∈ I.erase p, ((q.1.2ᶜ).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have hcomp_bound : ∀ q : ι, ((q.1.2ᶜ).card : ℝ) ≤ 1 / (3 * (d : ℝ)) * (k : ℝ) := by
          intro q
          have hq := q.2
          rw [mem_trimmedValidSets_iff] at hq
          have hcard_c : q.1.2ᶜ.card + q.1.2.card = k := by
            simp [Finset.card_compl_add_card]
          have hcast : ((q.1.2ᶜ).card : ℝ) = (k : ℝ) - (q.1.2.card : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hcard_c
            push_cast at this
            linarith
          linarith
        have h3 : ∑ q ∈ I.erase p, ((q.1.2ᶜ).card : ℝ) ≤
            ((I.erase p).card : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) := by
          calc
            ∑ q ∈ I.erase p, ((q.1.2ᶜ).card : ℝ) ≤
                ∑ _q ∈ I.erase p, (1 / (3 * (d : ℝ)) * (k : ℝ)) :=
              Finset.sum_le_sum fun q _ ↦ hcomp_bound q
            _ = ((I.erase p).card : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) := by
              simp [nsmul_eq_mul]
        have hIerase : ((I.erase p).card : ℝ) ≤ d := by
          have := Finset.card_erase_lt_of_mem hpI
          exact_mod_cast (show (I.erase p).card ≤ d by omega)
        have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h4 : ((I.erase p).card : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) ≤ (k : ℝ) / 3 := by
          calc
            ((I.erase p).card : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) ≤
                (d : ℝ) * (1 / (3 * (d : ℝ)) * (k : ℝ)) := by gcongr
            _ = (k : ℝ) / 3 := by field_simp [hdpos.ne']
        linarith
      have hsplit : R.card + (p.1.2 \ R).card = p.1.2.card := by
        have h := Finset.card_sdiff_add_card_inter p.1.2 R
        rw [Finset.inter_eq_right.mpr hR_sub_p] at h
        omega
      have hR_eq : (R.card : ℝ) = (p.1.2.card : ℝ) - ((p.1.2 \ R).card : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hsplit
        push_cast at this
        linarith
      rw [mem_trimmedValidSets_iff] at hp_valid
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h13d : 1 / (3 * (d : ℝ)) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hp_ge : (2 / 3 : ℝ) * (k : ℝ) ≤ (p.1.2.card : ℝ) := by nlinarith
      linarith
    have hR_pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr hR_ne.card_pos
    have hpc : (p.1.2.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne.card_ne_zero
    calc
      |⟪μ_R, (p.1.1 : EuclideanSpace ℝ (Fin d))⟫ - μ_S| =
          |(R.card : ℝ)⁻¹ * ∑ i ∈ R, (y i - μ_S)| := by rw [hinner]
      _ = (R.card : ℝ)⁻¹ * |∑ i ∈ R, (y i - μ_S)| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      _ ≤ (R.card : ℝ)⁻¹ * ∑ i ∈ R, |y i - μ_S| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (R.card : ℝ)⁻¹ * ∑ i ∈ p.1.2, |y i - μ_S| := by
          gcongr
      _ = ((p.1.2.card : ℝ) / (R.card : ℝ)) * subsetAbsDev p.1.2 y := by
          rw [subsetAbsDev_apply]
          dsimp only [μ_S]
          field_simp [hpc, hR_pos.ne']
      _ ≤ 2 * subsetAbsDev p.1.2 y := by
          gcongr
          · exact subsetAbsDev_nonneg p.1.2 y
          · exact (div_le_iff₀ hR_pos).mpr hp_card
  · have hcm : μ_R = R.centerMass (fun _ ↦ (R.card : ℝ)⁻¹) X := by
      rw [R.centerMass_eq_of_sum_1 _]
      · simp only [μ_R, Finset.smul_sum]
      · have hcard : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_ne.card_ne_zero
        simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
    rw [hcm]
    refine R.centerMass_mem_convexHull (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
      fun i _ ↦ Set.mem_range_self i
    have hcard : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_ne.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]

/-- `highDimMedian X` lies in `trimmedMedianSet X` for all `d ≥ 1`, `k ≥ 1`. -/
theorem highDimMedian_mem_trimmedMedianSet {d k : ℕ} [NeZero d] [NeZero k]
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    highDimMedian X ∈ trimmedMedianSet X :=
  affineBarycenter_mem (trimmedMedianSet_convex X) (trimmedMedianSet_isCompact X)
    (trimmedMedianSet_nonempty X)

/-- Directional trimmed residual bound for `highDimMedian X` (`thm:gen_tuk_existence`). -/
theorem highDimMedian_trimmed_bound {d k : ℕ} [NeZero d] [NeZero k]
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    {S : Finset (Fin k)} (hS : S ∈ trimmedValidSets d k) :
    |⟪highDimMedian X, v⟫ - subsetMean S (fun i ↦ ⟪v, X i⟫)| ≤
      2 * subsetAbsDev S (fun i ↦ ⟪v, X i⟫) :=
  ((mem_trimmedMedianSet_iff.mp (highDimMedian_mem_trimmedMedianSet X))
    ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ S hS).1

/-- `highDimMedian X` has directional trimmed outlyingness at most `2`
(`content/algorithm.tex:25`). -/
theorem minTrimmedOutlyingness_highDimMedian_le_two {d k : ℕ} [NeZero d] [NeZero k]
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    minTrimmedOutlyingness (highDimMedian X) X ≤ 2 := by
  rw [minTrimmedOutlyingness_def]
  refine iSup_le fun v ↦ ?_
  let y : Fin k → ℝ := fun i ↦ ⟪(v : EuclideanSpace ℝ (Fin d)), X i⟫
  let S := minTrimmedSubset d y
  have hS : S ∈ trimmedValidSets d k := minTrimmedSubset_mem d y
  have hbound : |⟪(v : EuclideanSpace ℝ (Fin d)), highDimMedian X⟫ - subsetMean S y| ≤
      2 * subsetAbsDev S y := by
    rw [real_inner_comm]
    exact highDimMedian_trimmed_bound X v (mem_sphere_zero_iff_norm.mp v.2) hS
  rw [minTrimmedOutlyingness1D_def]
  dsimp only
  by_cases hσ : subsetAbsDev S y = 0
  · have hzero : |⟪(v : EuclideanSpace ℝ (Fin d)), highDimMedian X⟫ - subsetMean S y| = 0 :=
      le_antisymm (by linarith) (abs_nonneg _)
    rw [hzero, hσ]
    simp
  · have hσ_pos : 0 < subsetAbsDev S y :=
      lt_of_le_of_ne (subsetAbsDev_nonneg S y) (Ne.symm hσ)
    rw [← ENNReal.ofReal_div_of_pos hσ_pos]
    calc
      ENNReal.ofReal (|⟪(v : EuclideanSpace ℝ (Fin d)), highDimMedian X⟫ - subsetMean S y| /
          subsetAbsDev S y) ≤ ENNReal.ofReal 2 :=
        ENNReal.ofReal_le_ofReal ((div_le_iff₀ hσ_pos).mpr hbound)
      _ = 2 := by norm_num

private lemma image_trimmedMedianSet_subset {d k : ℕ} [NeZero d] [NeZero k]
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) '' trimmedMedianSet X ⊆
      trimmedMedianSet (fun i ↦ f (X i)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_trimmedMedianSet_iff]
  intro v S hS
  rw [mem_trimmedBand_iff]
  have hx_mem := mem_trimmedMedianSet_iff.mp hx
  have hx_hull : x ∈ convexHull ℝ (Set.range X) := by
    obtain ⟨v₀, hv₀⟩ := exists_unit_sphere d
    exact (hx_mem ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩ Finset.univ
      (univ_mem_trimmedValidSets d k)).2
  refine ⟨?_, ?_⟩
  · let A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := f.linear
    let w : EuclideanSpace ℝ (Fin d) :=
      LinearMap.adjoint A.toLinearMap (v : EuclideanSpace ℝ (Fin d))
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 : ⟪w, A.symm (v : EuclideanSpace ℝ (Fin d))⟫ = 0 := by rw [hw0, inner_zero_left]
      rw [LinearMap.adjoint_inner_left] at h1
      have h2 : A.toLinearMap (A.symm (v : EuclideanSpace ℝ (Fin d))) =
          (v : EuclideanSpace ℝ (Fin d)) := A.apply_symm_apply _
      rw [h2, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2] at h1
      norm_num at h1
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let v' : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ hwn_pos.ne']⟩
    have hf_apply : ∀ z : EuclideanSpace ℝ (Fin d), f z = A z + f 0 := fun z ↦ by
      have h := f.map_vadd 0 z
      simpa [A, vadd_eq_add, add_comm] using h
    have hproj : ∀ z : EuclideanSpace ℝ (Fin d),
        ⟪(v : EuclideanSpace ℝ (Fin d)), f z⟫ =
          ‖w‖ * ⟪(v' : EuclideanSpace ℝ (Fin d)), z⟫ +
            ⟪(v : EuclideanSpace ℝ (Fin d)), f 0⟫ := fun z ↦ by
      rw [hf_apply z, inner_add_right]
      change ⟪(v : EuclideanSpace ℝ (Fin d)), A.toLinearMap z⟫ +
          ⟪(v : EuclideanSpace ℝ (Fin d)), f 0⟫ = _
      rw [← LinearMap.adjoint_inner_left A.toLinearMap z (v : EuclideanSpace ℝ (Fin d))]
      change ⟪w, z⟫ + ⟪(v : EuclideanSpace ℝ (Fin d)), f 0⟫ = _
      simp only [v', real_inner_smul_left]
      field_simp [hwn_pos.ne']
    have hS_ne : S.Nonempty := nonempty_of_mem_trimmedValidSets hS
    let y : Fin k → ℝ := fun i ↦ ⟪(v' : EuclideanSpace ℝ (Fin d)), X i⟫
    let y' : Fin k → ℝ := fun i ↦ ⟪(v : EuclideanSpace ℝ (Fin d)), f (X i)⟫
    have hy' : y' = fun i ↦ ‖w‖ * y i + ⟪(v : EuclideanSpace ℝ (Fin d)), f 0⟫ :=
      funext fun i ↦ hproj (X i)
    have hmean : subsetMean S y' = ‖w‖ * subsetMean S y +
        ⟪(v : EuclideanSpace ℝ (Fin d)), f 0⟫ := by
      rw [hy']
      exact subsetMean_affine hS_ne ‖w‖ ⟪(v : EuclideanSpace ℝ (Fin d)), f 0⟫ y
    have hdev : subsetAbsDev S y' = ‖w‖ * subsetAbsDev S y := by
      rw [hy', subsetAbsDev_affine hS_ne ‖w‖ _ y, abs_of_nonneg (norm_nonneg w)]
    have hfx_inner : ⟪f x, (v : EuclideanSpace ℝ (Fin d))⟫ =
        ‖w‖ * ⟪x, (v' : EuclideanSpace ℝ (Fin d))⟫ +
          ⟪(v : EuclideanSpace ℝ (Fin d)), f 0⟫ := by
      rw [real_inner_comm _ (f x), real_inner_comm _ x]
      exact hproj x
    change |⟪f x, (v : EuclideanSpace ℝ (Fin d))⟫ - subsetMean S y'| ≤ 2 * subsetAbsDev S y'
    rw [hfx_inner, hmean, hdev, show (‖w‖ * ⟪x, (v' : EuclideanSpace ℝ (Fin d))⟫ +
        ⟪(v : EuclideanSpace ℝ (Fin d)), f 0⟫) -
        (‖w‖ * subsetMean S y + ⟪(v : EuclideanSpace ℝ (Fin d)), f 0⟫) =
        ‖w‖ * (⟪x, (v' : EuclideanSpace ℝ (Fin d))⟫ - subsetMean S y) by ring,
      abs_mul, abs_of_nonneg (norm_nonneg w)]
    calc
      ‖w‖ * |⟪x, (v' : EuclideanSpace ℝ (Fin d))⟫ - subsetMean S y| ≤
          ‖w‖ * (2 * subsetAbsDev S y) := by
        gcongr
        exact (hx_mem v' S hS).1
      _ = 2 * (‖w‖ * subsetAbsDev S y) := by ring
  · have himg_range : (f.toAffineMap '' Set.range X) =
        Set.range (fun i ↦ f (X i)) := by
      ext z
      simp [Set.mem_image, Set.mem_range]
    change f x ∈ convexHull ℝ (Set.range (fun i ↦ f (X i)))
    rw [← himg_range, ← AffineMap.image_convexHull]
    exact Set.mem_image_of_mem f.toAffineMap hx_hull

lemma trimmedMedianSet_affineEquiv {d k : ℕ} [NeZero d] [NeZero k]
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    trimmedMedianSet (fun i ↦ e (X i)) = e '' trimmedMedianSet X := by
  apply Set.Subset.antisymm
  · intro z hz
    have hback := image_trimmedMedianSet_subset (fun i ↦ e (X i)) e.symm
      (Set.mem_image_of_mem e.symm hz)
    have hcomp : (fun i ↦ e.symm (e (X i))) = X := by
      ext i
      simp
    rw [hcomp] at hback
    exact ⟨e.symm z, hback, e.apply_symm_apply z⟩
  · exact image_trimmedMedianSet_subset X e

/-- **Affine equivariance part of `thm:gen_tuk_existence`**: for all `d ≥ 1`, `k ≥ 1`, and every
invertible affine transformation `e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)`,
`highDimMedian (fun i ↦ e (X i)) = e (highDimMedian X)`. -/
theorem highDimMedian_affineEquiv {d k : ℕ} [NeZero d] [NeZero k]
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    highDimMedian (fun i ↦ e (X i)) = e (highDimMedian X) := by
  rw [highDimMedian_def, highDimMedian_def, trimmedMedianSet_affineEquiv X e]
  exact affineBarycenter_affineEquiv (trimmedMedianSet_convex X) (trimmedMedianSet_isCompact X)
    (trimmedMedianSet_nonempty X) e

end HighDimMedian

end Papers.arxiv_2310_10758
