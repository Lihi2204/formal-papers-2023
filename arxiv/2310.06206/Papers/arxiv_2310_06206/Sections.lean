module

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2310_06206.HomothetyGroup

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Complex Homothetic Sections and Counterexamples

This module formalizes Section 4 (complex homothetic sections) of Arocha–Bracho–Montejano,
*Complex homothetic sections and projections through a Helly type theorem for cosets of
$\mathbb{S}^1$* (`main.tex`), together with the complex
ellipsoids line counterexample, an unbounded Vandermonde-prime counterexample for Lemma 4 and
Theorem 1, the repaired plane-section theorems under boundedness (or unit-circle homotheties), and
a concrete asymmetric non-convex witness in `EuclideanSpace ℂ (Fin 3)`.

## Main declarations

- **Complex ellipsoids line counterexample (lines 247–251)**:
  `ellipsoidBall`, `ellipsoidBall_def`, `mem_ellipsoidBall_iff`,
  `ellipsoidStretched`, `ellipsoidStretched_def`, `mem_ellipsoidStretched_iff`,
  `isClosed_ellipsoidBall`, `isClosed_ellipsoidStretched`,
  `isCompact_ellipsoidBall`, `isCompact_ellipsoidStretched`,
  `convex_real_ellipsoidBall`, `convex_real_ellipsoidStretched`,
  `zero_mem_ellipsoidBall`, `zero_mem_ellipsoidStretched`,
  `forall_line_homothetic_ellipsoids`, `not_exists_global_homothety_ellipsoids`,
  `ellipsoids_line_counterexample`, `ellipsoids_line_counterexample_three`.
- **Unbounded Vandermonde-prime counterexample (Lemma 4, Theorem 1)**:
  `erratumRawVec`, `erratumRawVec_def`, `erratumVec`, `erratumVec_def`, `norm_erratumVec`,
  `erratumPrime`, `erratumPrime_def`, `prime_erratumPrime`, `strictMono_erratumPrime`,
  `erratumBaseExp`, `erratumBaseExp_def`, `erratumShift`, `erratumShift_def`,
  `erratumSectionsSet₁`, `erratumSectionsSet₁_def`,
  `erratumSectionsSet₂`, `erratumSectionsSet₂_def`,
  `isClosed_erratumSectionsSet₁`, `isClosed_erratumSectionsSet₂`,
  `linearIndependent_erratumVec`, `forall_plane_homothetic_erratumSections`,
  `not_exists_const_norm_erratumSections`, `not_exists_global_homothety_erratumSections`,
  `lemwlg_counterexample_unbounded`, `mainsec_counterexample_unbounded`.
- **Repaired constant-modulus lemma and plane-section theorems**:
  `inter_subset_singleton_zero_iff_of_forall_plane`, `lemwlg_pos_or_degenerate`, `lemwlg`,
  `mainsec_circle`, `mainsec`, `mainsec_compact`.
- **Concrete non-convex witness in `EuclideanSpace ℂ (Fin 3)`**:
  `witnessRot`, `witnessRot_def`, `norm_witnessRot`,
  `witnessHomothety`, `witnessHomothety_def`,
  `witnessNonconvex₁`, `witnessNonconvex₁_def`,
  `witnessNonconvex₂`, `witnessNonconvex₂_def`,
  `isClosed_witnessNonconvex₁`, `isClosed_witnessNonconvex₂`,
  `isCompact_witnessNonconvex₁`, `isCompact_witnessNonconvex₂`,
  `not_convex_real_witnessNonconvex₁`, `not_convex_real_witnessNonconvex₂`,
  `neg_one_smul_witnessNonconvex₁_ne`, `homothetySubgroup_witnessNonconvex₁`,
  `not_exists_real_homothety_witnessNonconvex`, `witnessNonconvex_satisfies_mainsec`.

## Source correspondence

- `main.tex`:
  - Lines 247–251 (complex ellipsoids line counterexample): `ellipsoidBall`,
    `ellipsoidStretched`, `ellipsoids_line_counterexample`,
    `ellipsoids_line_counterexample_three`.
  - Lemma 4 (lines 255–271): `inter_subset_singleton_zero_iff_of_forall_plane`,
    `lemwlg_pos_or_degenerate`, `lemwlg`; disproved without boundedness by
    `lemwlg_counterexample_unbounded`.
  - Theorem 1 (lines 113–119, 275–283): `mainsec`, `mainsec_compact`,
    `mainsec_circle`; disproved without boundedness by `mainsec_counterexample_unbounded`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2310_06206

/-! ### Complex ellipsoids line counterexample (lines 247–251) -/

section Ellipsoids

/-- Centered closed unit ball `{x | ‖x‖ ≤ 1}` in `EuclideanSpace ℂ (Fin n)`. -/
def ellipsoidBall (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {x | ‖x‖ ≤ 1}

lemma ellipsoidBall_def (n : ℕ) :
    ellipsoidBall n = {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ 1} := by
  rfl

@[simp, grind =]
theorem mem_ellipsoidBall_iff {n : ℕ} {x : EuclideanSpace ℂ (Fin n)} :
    x ∈ ellipsoidBall n ↔ ‖x‖ ≤ 1 := by
  rfl

private lemma ellipsoidBall_eq_closedBall (n : ℕ) :
    ellipsoidBall n = Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  ext x
  simp [mem_ellipsoidBall_iff, dist_eq_norm]

/-- Centered complex ellipsoid `{x | ‖x‖^2 + 3 * ‖x 0‖^2 ≤ 4}` (taking the `0`-th coordinate
term to be `0` when `n = 0`) in `EuclideanSpace ℂ (Fin n)`. -/
def ellipsoidStretched (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {x | ‖x‖ ^ 2 + (if h : 0 < n then 3 * ‖x ⟨0, h⟩‖ ^ 2 else 0) ≤ 4}

lemma ellipsoidStretched_def (n : ℕ) :
    ellipsoidStretched n =
      {x : EuclideanSpace ℂ (Fin n) |
        ‖x‖ ^ 2 + (if h : 0 < n then 3 * ‖x ⟨0, h⟩‖ ^ 2 else 0) ≤ 4} := by
  rfl

@[simp, grind =]
theorem mem_ellipsoidStretched_iff {n : ℕ} [NeZero n] {x : EuclideanSpace ℂ (Fin n)} :
    x ∈ ellipsoidStretched n ↔ ‖x‖ ^ 2 + 3 * ‖x 0‖ ^ 2 ≤ 4 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp [ellipsoidStretched, hpos]

private lemma mem_ellipsoidStretched_of_pos {n : ℕ} (h : 0 < n)
    {x : EuclideanSpace ℂ (Fin n)} :
    x ∈ ellipsoidStretched n ↔ ‖x‖ ^ 2 + 3 * ‖x ⟨0, h⟩‖ ^ 2 ≤ 4 := by
  simp [ellipsoidStretched, h]

private lemma mem_ellipsoidStretched_of_not_pos {n : ℕ} (h : ¬ 0 < n)
    {x : EuclideanSpace ℂ (Fin n)} :
    x ∈ ellipsoidStretched n ↔ ‖x‖ ^ 2 ≤ 4 := by
  simp [ellipsoidStretched, h]

private lemma ellipsoidStretched_quad_smul {n : ℕ} (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖c • v‖ ^ 2 + (if h : 0 < n then 3 * ‖(c • v) ⟨0, h⟩‖ ^ 2 else 0) =
      ‖c‖ ^ 2 * (‖v‖ ^ 2 + (if h : 0 < n then 3 * ‖v ⟨0, h⟩‖ ^ 2 else 0)) := by
  split_ifs with h
  · simp only [norm_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  · simp only [norm_smul, mul_pow, add_zero]

/-- `ellipsoidBall n` is closed in `EuclideanSpace ℂ (Fin n)`. -/
theorem isClosed_ellipsoidBall (n : ℕ) : IsClosed (ellipsoidBall n) :=
  ellipsoidBall_eq_closedBall n ▸ Metric.isClosed_closedBall

/-- `ellipsoidBall n` is compact in `EuclideanSpace ℂ (Fin n)`. -/
theorem isCompact_ellipsoidBall (n : ℕ) : IsCompact (ellipsoidBall n) :=
  ellipsoidBall_eq_closedBall n ▸ isCompact_closedBall 0 1

/-- `ellipsoidBall n` is real-convex in `EuclideanSpace ℂ (Fin n)`. -/
theorem convex_real_ellipsoidBall (n : ℕ) : Convex ℝ (ellipsoidBall n) :=
  ellipsoidBall_eq_closedBall n ▸ convex_closedBall 0 1

/-- The origin belongs to `ellipsoidBall n`. -/
theorem zero_mem_ellipsoidBall (n : ℕ) : (0 : EuclideanSpace ℂ (Fin n)) ∈ ellipsoidBall n := by
  simp

/-- `ellipsoidStretched n` is closed in `EuclideanSpace ℂ (Fin n)`. -/
theorem isClosed_ellipsoidStretched (n : ℕ) : IsClosed (ellipsoidStretched n) := by
  by_cases h : 0 < n
  · have hset : ellipsoidStretched n =
        (fun x : EuclideanSpace ℂ (Fin n) ↦ ‖x‖ ^ 2 + 3 * ‖x ⟨0, h⟩‖ ^ 2) ⁻¹' Set.Iic 4 := by
      ext x
      exact mem_ellipsoidStretched_of_pos h
    rw [hset]
    exact isClosed_Iic.preimage ((continuous_norm.pow 2).add
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) ⟨0, h⟩).norm.pow 2)))
  · have hset : ellipsoidStretched n =
        (fun x : EuclideanSpace ℂ (Fin n) ↦ ‖x‖ ^ 2) ⁻¹' Set.Iic 4 := by
      ext x
      exact mem_ellipsoidStretched_of_not_pos h
    rw [hset]
    exact isClosed_Iic.preimage (continuous_norm.pow 2)

/-- `ellipsoidStretched n` is compact in `EuclideanSpace ℂ (Fin n)`. -/
theorem isCompact_ellipsoidStretched (n : ℕ) : IsCompact (ellipsoidStretched n) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_ellipsoidStretched n, ?_⟩
  refine (Metric.isBounded_closedBall :
    Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 2)).subset fun x hx ↦ ?_
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    by_cases h : 0 < n
    · linarith [(mem_ellipsoidStretched_of_pos h).mp hx, sq_nonneg ‖x ⟨0, h⟩‖]
    · linarith [(mem_ellipsoidStretched_of_not_pos h).mp hx]
  simpa [Metric.mem_closedBall, dist_eq_norm] using (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp hsq

private lemma convex_norm_sq_add_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : E) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans hsq

/-- `ellipsoidStretched n` is real-convex in `EuclideanSpace ℂ (Fin n)`. -/
theorem convex_real_ellipsoidStretched (n : ℕ) : Convex ℝ (ellipsoidStretched n) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  have hmain := convex_norm_sq_add_le ha hb hab x y
  by_cases h : 0 < n
  · rw [mem_ellipsoidStretched_of_pos h] at hx hy ⊢
    have hcoord := convex_norm_sq_add_le ha hb hab (x ⟨0, h⟩) (y ⟨0, h⟩)
    have happly : (a • x + b • y) ⟨0, h⟩ = a • x ⟨0, h⟩ + b • y ⟨0, h⟩ := rfl
    rw [happly]
    nlinarith
  · rw [mem_ellipsoidStretched_of_not_pos h] at hx hy ⊢
    nlinarith

/-- The origin belongs to `ellipsoidStretched n`. -/
theorem zero_mem_ellipsoidStretched (n : ℕ) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ ellipsoidStretched n := by
  by_cases h : 0 < n
  · rw [mem_ellipsoidStretched_of_pos h]
    norm_num
  · rw [mem_ellipsoidStretched_of_not_pos h]
    norm_num

private lemma eq_span_unit_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {L : Submodule ℂ E} (hL : Module.finrank ℂ L = 1) :
    ∃ v : E, v ∈ L ∧ ‖v‖ = 1 ∧ L = ℂ ∙ v := by
  have : Module.Finite ℂ L := Module.finite_of_finrank_pos (by omega)
  have hne : L ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hL
    omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let v : E := (‖v₀‖⁻¹ : ℂ) • v₀
  have hv_mem : v ∈ L := L.smul_mem _ hv₀_mem
  have hv_norm : ‖v‖ = 1 := by
    have hn : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
    simp [v, norm_smul, inv_mul_cancel₀ hn]
  have hv_ne : v ≠ 0 := fun hz ↦ by
    rw [hz, norm_zero] at hv_norm
    norm_num at hv_norm
  have hspan_le : ℂ ∙ v ≤ L := (Submodule.span_singleton_le_iff_mem v L).mpr hv_mem
  have hspan_dim : Module.finrank ℂ (ℂ ∙ v) = Module.finrank ℂ L := by
    rw [finrank_span_singleton hv_ne, hL]
  exact ⟨v, hv_mem, hv_norm, (Submodule.eq_of_le_of_finrank_eq hspan_le hspan_dim).symm⟩

/-- Every complex line through the origin intersects `ellipsoidBall n` and
`ellipsoidStretched n` in positively homothetic disks. -/
theorem forall_line_homothetic_ellipsoids (n : ℕ)
    (L : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hL : Module.finrank ℂ L = 1) :
    ∃ z : ℂ, 0 < z.re ∧ z.im = 0 ∧
      z • ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ ellipsoidBall n) =
        (L : Set (EuclideanSpace ℂ (Fin n))) ∩ ellipsoidStretched n := by
  obtain ⟨v, _, hv_norm, rfl⟩ := eq_span_unit_of_finrank_eq_one hL
  let q : ℝ := ‖v‖ ^ 2 + (if h : 0 < n then 3 * ‖v ⟨0, h⟩‖ ^ 2 else 0)
  have hq_ge : 1 ≤ q := by
    dsimp [q]
    rw [hv_norm, one_pow]
    by_cases h : 0 < n
    · have hpos : 0 ≤ 3 * ‖v ⟨0, h⟩‖ ^ 2 := by positivity
      simp [h, hpos]
    · simp [h]
  have hq_pos : 0 < q := by linarith
  let r : ℝ := 2 / Real.sqrt q
  have hr_pos : 0 < r := div_pos (by norm_num) (Real.sqrt_pos.mpr hq_pos)
  have hr_sq : r ^ 2 * q = 4 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt hq_pos.le]
    field_simp [hq_pos.ne']
    norm_num
  have hmem_ball : ∀ c : ℂ, c • v ∈ ellipsoidBall n ↔ ‖c‖ ≤ 1 := fun c ↦ by
    simp [mem_ellipsoidBall_iff, norm_smul, hv_norm]
  have hmem_stretched : ∀ c : ℂ, c • v ∈ ellipsoidStretched n ↔ ‖c‖ ≤ r := fun c ↦ by
    change ‖c • v‖ ^ 2 + (if h : 0 < n then 3 * ‖(c • v) ⟨0, h⟩‖ ^ 2 else 0) ≤ 4 ↔ ‖c‖ ≤ r
    rw [ellipsoidStretched_quad_smul]
    change ‖c‖ ^ 2 * q ≤ 4 ↔ ‖c‖ ≤ r
    rw [← hr_sq]
    exact ⟨fun hle ↦ (sq_le_sq₀ (norm_nonneg c) hr_pos.le).mp (le_of_mul_le_mul_right hle hq_pos),
      fun hle ↦ mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg c) hr_pos.le).mpr hle)
        hq_pos.le⟩
  refine ⟨(r : ℂ), hr_pos, rfl, ?_⟩
  ext y
  simp only [Set.mem_smul_set, Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, ⟨⟨c, rfl⟩, hxB⟩, rfl⟩
    refine ⟨⟨(r : ℂ) * c, (smul_smul (r : ℂ) c v).symm⟩, ?_⟩
    rw [smul_smul, hmem_stretched]
    have hc : ‖c‖ ≤ 1 := (hmem_ball c).mp hxB
    simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_one] using
      mul_le_mul_of_nonneg_left hc hr_pos.le
  · rintro ⟨⟨c, rfl⟩, hyS⟩
    have hc : ‖c‖ ≤ r := (hmem_stretched c).mp hyS
    refine ⟨((r⁻¹ : ℝ) : ℂ) • (c • v), ⟨⟨((r⁻¹ : ℝ) : ℂ) * c, (smul_smul _ c v).symm⟩, ?_⟩, ?_⟩
    · rw [smul_smul, hmem_ball]
      have hr_inv_nonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
      calc ‖((r⁻¹ : ℝ) : ℂ) * c‖ = r⁻¹ * ‖c‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_inv_nonneg]
        _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hc hr_inv_nonneg
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one,
        one_smul]

/-- For `2 ≤ n`, no single complex number maps `ellipsoidBall n` onto `ellipsoidStretched n`. -/
theorem not_exists_global_homothety_ellipsoids {n : ℕ} (hn : 2 ≤ n) :
    ∀ z : ℂ, z • ellipsoidBall n ≠ ellipsoidStretched n := by
  intro z hz
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let v₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn0⟩ (1 : ℂ)
  let v₁ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨1, hn1⟩ (1 : ℂ)
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁]
  have hv₀_ball : v₀ ∈ ellipsoidBall n := by simp [mem_ellipsoidBall_iff, hv₀_norm]
  have h2v₁_mem : (2 : ℂ) • v₁ ∈ ellipsoidStretched n := by
    rw [mem_ellipsoidStretched_of_pos hn0]
    have h01 : (⟨0, hn0⟩ : Fin n) ≠ ⟨1, hn1⟩ := by simp [Fin.ext_iff]
    have hv₁_0 : v₁ ⟨0, hn0⟩ = 0 := by simp [v₁, h01]
    simp [norm_smul, hv₁_norm, hv₁_0]
    norm_num
  obtain ⟨y, hy_ball, hy_eq⟩ := Set.mem_smul_set.mp (hz.symm ▸ h2v₁_mem)
  have hy_norm : ‖y‖ ≤ 1 := (mem_ellipsoidBall_iff).mp hy_ball
  have hz_ge : 2 ≤ ‖z‖ := by
    have hnorm_eq : ‖z • y‖ = ‖(2 : ℂ) • v₁‖ := congrArg norm hy_eq
    rw [norm_smul, norm_smul, hv₁_norm] at hnorm_eq
    have h2 : (2 : ℝ) = ‖z‖ * ‖y‖ := by simpa using hnorm_eq.symm
    nlinarith [norm_nonneg z]
  have hzv₀_mem : z • v₀ ∈ ellipsoidStretched n := hz ▸ Set.smul_mem_smul_set hv₀_ball
  rw [mem_ellipsoidStretched_of_pos hn0] at hzv₀_mem
  have hv₀_0 : v₀ ⟨0, hn0⟩ = 1 := by simp [v₀]
  have hz_le : ‖z‖ ≤ 1 := by
    have hquad : ‖z‖ ^ 2 + 3 * ‖z‖ ^ 2 ≤ 4 := by
      simpa [norm_smul, hv₀_norm, hv₀_0] using hzv₀_mem
    nlinarith [norm_nonneg z]
  linarith

/-- Complex ellipsoids line counterexample for `2 ≤ n` (lines 247–251 of `main.tex`):
there exist centered compact real-convex subsets `K₁, K₂ ⊂ EuclideanSpace ℂ (Fin n)` whose
sections by every complex line through the origin are positively homothetic, yet no global
complex homothety maps `K₁` onto `K₂`. -/
theorem ellipsoids_line_counterexample {n : ℕ} (hn : 2 ≤ n) :
    ∃ K₁ K₂ : Set (EuclideanSpace ℂ (Fin n)),
      IsClosed K₁ ∧ IsClosed K₂ ∧ IsCompact K₁ ∧ IsCompact K₂ ∧
      Convex ℝ K₁ ∧ Convex ℝ K₂ ∧ (0 : EuclideanSpace ℂ (Fin n)) ∈ K₁ ∧
      (0 : EuclideanSpace ℂ (Fin n)) ∈ K₂ ∧
      (∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ L = 1 →
        ∃ z : ℂ, 0 < z.re ∧ z.im = 0 ∧
          z • ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
            (L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) ∧
      ∀ z : ℂ, z • K₁ ≠ K₂ :=
  ⟨ellipsoidBall n, ellipsoidStretched n, isClosed_ellipsoidBall n,
    isClosed_ellipsoidStretched n, isCompact_ellipsoidBall n, isCompact_ellipsoidStretched n,
    convex_real_ellipsoidBall n, convex_real_ellipsoidStretched n, zero_mem_ellipsoidBall n,
    zero_mem_ellipsoidStretched n, forall_line_homothetic_ellipsoids n,
    not_exists_global_homothety_ellipsoids hn⟩

/-- Complex ellipsoids line counterexample specialized to `3 ≤ n`. -/
theorem ellipsoids_line_counterexample_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ K₁ K₂ : Set (EuclideanSpace ℂ (Fin n)),
      IsClosed K₁ ∧ IsClosed K₂ ∧ IsCompact K₁ ∧ IsCompact K₂ ∧
      Convex ℝ K₁ ∧ Convex ℝ K₂ ∧ (0 : EuclideanSpace ℂ (Fin n)) ∈ K₁ ∧
      (0 : EuclideanSpace ℂ (Fin n)) ∈ K₂ ∧
      (∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ L = 1 →
        ∃ z : ℂ, 0 < z.re ∧ z.im = 0 ∧
          z • ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
            (L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) ∧
      ∀ z : ℂ, z • K₁ ≠ K₂ :=
  ellipsoids_line_counterexample (by omega)

end Ellipsoids

/-! ### Unbounded Vandermonde-prime counterexample in `EuclideanSpace ℂ (Fin 3)` -/

section ErratumUnbounded

/-- Raw moment-curve vector `(1, (i + 1)⁻¹, (i + 1)⁻²)` in `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def erratumRawVec (i : ℕ) : EuclideanSpace ℂ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k ↦ ((i : ℂ) + 1)⁻¹ ^ (k : ℕ)

lemma erratumRawVec_def (i : ℕ) :
    erratumRawVec i = (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k ↦ ((i : ℂ) + 1)⁻¹ ^ (k : ℕ) := by
  rfl

private lemma erratumRawVec_apply (i : ℕ) (k : Fin 3) :
    erratumRawVec i k = ((i : ℂ) + 1)⁻¹ ^ (k : ℕ) :=
  rfl

private lemma erratumRawVec_ne_zero (i : ℕ) : erratumRawVec i ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h
  simp [erratumRawVec_apply] at h0

/-- Unit direction vector in `EuclideanSpace ℂ (Fin 3)` along `(1, (i + 1)⁻¹, (i + 1)⁻²)`. -/
noncomputable def erratumVec (i : ℕ) : EuclideanSpace ℂ (Fin 3) :=
  (‖erratumRawVec i‖⁻¹ : ℂ) • erratumRawVec i

lemma erratumVec_def (i : ℕ) :
    erratumVec i = (‖erratumRawVec i‖⁻¹ : ℂ) • erratumRawVec i := by
  rfl

/-- Every direction vector `erratumVec i` has norm `1`. -/
@[simp]
theorem norm_erratumVec (i : ℕ) : ‖erratumVec i‖ = 1 := by
  have hne : ‖erratumRawVec i‖ ≠ 0 := norm_ne_zero_iff.mpr (erratumRawVec_ne_zero i)
  rw [erratumVec_def, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hne]

private lemma erratumVec_ne_zero (i : ℕ) : erratumVec i ≠ 0 := by
  intro h
  have hn := norm_erratumVec i
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Strictly increasing sequence of primes `pᵢ = Nat.nth Nat.Prime (2i + 3) ≥ 7`. -/
noncomputable def erratumPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (2 * i + 3)

lemma erratumPrime_def (i : ℕ) : erratumPrime i = Nat.nth Nat.Prime (2 * i + 3) := by
  rfl

/-- Each `erratumPrime i` is prime. -/
theorem prime_erratumPrime (i : ℕ) : Nat.Prime (erratumPrime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * i + 3)

/-- `erratumPrime` is strictly increasing. -/
theorem strictMono_erratumPrime : StrictMono erratumPrime := fun _ _ h ↦
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)

private lemma erratumPrime_ge (i : ℕ) : 2 * i + 5 ≤ erratumPrime i := by
  have htwo : ∀ k : ℕ, k + 2 ≤ Nat.nth Nat.Prime k := by
    intro k
    induction k with
    | zero =>
      exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
    | succ k ih =>
      have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
      omega
  simpa [erratumPrime] using htwo (2 * i + 3)

private lemma coprime_erratumPrime {i j : ℕ} (hij : i ≠ j) :
    Nat.Coprime (erratumPrime i) (erratumPrime j) :=
  (Nat.coprime_primes (prime_erratumPrime i) (prime_erratumPrime j)).mpr
    (strictMono_erratumPrime.injective.ne hij)

/-- Base exponent `bᵢ = ⌊pᵢ / 2⌋` for the `i`-th ray of the unbounded counterexample. -/
noncomputable def erratumBaseExp (i : ℕ) : ℤ :=
  (erratumPrime i : ℤ) / 2

lemma erratumBaseExp_def (i : ℕ) : erratumBaseExp i = (erratumPrime i : ℤ) / 2 := by
  rfl

/-- Shift exponent `aᵢ` (`0` for `i = 0`, `1` for `i ≥ 1`) for the second unbounded set. -/
def erratumShift (i : ℕ) : ℤ :=
  if i = 0 then 0 else 1

lemma erratumShift_def (i : ℕ) : erratumShift i = if i = 0 then 0 else 1 := by
  rfl

/-- First closed unbounded set of the Vandermonde-prime counterexample. -/
noncomputable def erratumSectionsSet₁ : Set (EuclideanSpace ℂ (Fin 3)) :=
  insert 0 (⋃ i : ℕ, ⋃ m : ℤ,
    {(2 : ℂ) ^ (erratumBaseExp i + m * (erratumPrime i : ℤ)) • erratumVec i})

lemma erratumSectionsSet₁_def :
    erratumSectionsSet₁ = insert 0 (⋃ i : ℕ, ⋃ m : ℤ,
      {(2 : ℂ) ^ (erratumBaseExp i + m * (erratumPrime i : ℤ)) • erratumVec i}) := by
  rfl

/-- Second closed unbounded set of the Vandermonde-prime counterexample. -/
noncomputable def erratumSectionsSet₂ : Set (EuclideanSpace ℂ (Fin 3)) :=
  insert 0 (⋃ i : ℕ, ⋃ m : ℤ,
    {(2 : ℂ) ^ (erratumBaseExp i + erratumShift i + m * (erratumPrime i : ℤ)) • erratumVec i})

lemma erratumSectionsSet₂_def :
    erratumSectionsSet₂ = insert 0 (⋃ i : ℕ, ⋃ m : ℤ,
      {(2 : ℂ) ^ (erratumBaseExp i + erratumShift i + m * (erratumPrime i : ℤ)) •
        erratumVec i}) := by
  rfl

private lemma abs_exp_ge_of_shift (c : ℕ → ℤ)
    (hc_lo : ∀ i : ℕ, (i : ℤ) + 2 ≤ c i)
    (hc_hi : ∀ i : ℕ, (i : ℤ) + 2 ≤ (erratumPrime i : ℤ) - c i)
    (i : ℕ) (m : ℤ) : (i : ℤ) + 2 ≤ |c i + m * (erratumPrime i : ℤ)| := by
  have hp_nonneg : (0 : ℤ) ≤ (erratumPrime i : ℤ) := Int.natCast_nonneg _
  rcases le_or_gt 0 m with hm | hm
  · have hm_mul : 0 ≤ m * (erratumPrime i : ℤ) := mul_nonneg hm hp_nonneg
    exact (by linarith [hc_lo i] : (i : ℤ) + 2 ≤ c i + m * (erratumPrime i : ℤ)).trans
      (le_abs_self _)
  · have hm_le : m ≤ -1 := by omega
    have hm_mul : m * (erratumPrime i : ℤ) ≤ -1 * (erratumPrime i : ℤ) :=
      mul_le_mul_of_nonneg_right hm_le hp_nonneg
    have hneg' : (i : ℤ) + 2 ≤ -(c i + m * (erratumPrime i : ℤ)) := by
      linarith [hc_hi i]
    exact hneg'.trans (neg_le_abs _)

private noncomputable def erratumPt (c : ℕ → ℤ) (i : ℕ) (m : ℤ) : EuclideanSpace ℂ (Fin 3) :=
  (2 : ℂ) ^ (c i + m * (erratumPrime i : ℤ)) • erratumVec i

private lemma norm_erratumPt (c : ℕ → ℤ) (i : ℕ) (m : ℤ) :
    ‖erratumPt c i m‖ = (2 : ℝ) ^ (c i + m * (erratumPrime i : ℤ)) := by
  rw [erratumPt, norm_smul, norm_erratumVec, mul_one, norm_zpow, Complex.norm_ofNat]

private lemma isClosed_erratumUnion (c : ℕ → ℤ)
    (hc_lo : ∀ i : ℕ, (i : ℤ) + 2 ≤ c i)
    (hc_hi : ∀ i : ℕ, (i : ℤ) + 2 ≤ (erratumPrime i : ℤ) - c i) :
    IsClosed (insert (0 : EuclideanSpace ℂ (Fin 3))
      (⋃ i : ℕ, ⋃ m : ℤ, {erratumPt c i m})) := by
  let S : Set (EuclideanSpace ℂ (Fin 3)) := insert 0 (⋃ i : ℕ, ⋃ m : ℤ, {erratumPt c i m})
  have hfin_ball : ∀ x : EuclideanSpace ℂ (Fin 3), x ≠ 0 →
      (Metric.closedBall x (‖x‖ / 2) ∩ S).Finite := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (3 * ‖x‖ / 2)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((‖x‖ / 2)⁻¹)
    let K : ℕ := max N₁ N₂
    have hK_pow : (K : ℝ) < (2 : ℝ) ^ K := by
      exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
    have hK_hi : 3 * ‖x‖ / 2 < (2 : ℝ) ^ (K : ℤ) := by
      have hN₁_le : (N₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left N₁ N₂
      rw [zpow_natCast]
      linarith
    have hK_lo : (2 : ℝ) ^ (-(K : ℤ)) < ‖x‖ / 2 := by
      have hN₂_le : (N₂ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right N₁ N₂
      have hlt_inv : (‖x‖ / 2)⁻¹ < (2 : ℝ) ^ K := by linarith
      simpa [zpow_neg, zpow_natCast] using inv_lt_of_inv_lt₀ (by positivity : 0 < ‖x‖ / 2) hlt_inv
    let F : Finset (EuclideanSpace ℂ (Fin 3)) :=
      (Finset.range K).biUnion fun i ↦
        (Finset.Icc (-(K : ℤ) - |c i|) ((K : ℤ) + |c i|)).image (erratumPt c i)
    refine (F.finite_toSet).subset fun y ⟨hy_ball, hy_S⟩ ↦ ?_
    have hy_dist : ‖y - x‖ ≤ ‖x‖ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball
    have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, zero_sub, norm_neg] at hy_dist; linarith
    rcases Set.mem_insert_iff.mp hy_S with rfl | hy_u
    · exact (hy_ne rfl).elim
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hy_u
    obtain ⟨i, m, rfl⟩ := hy_u
    have hy_norm := norm_erratumPt c i m
    have hnorm_lo : ‖x‖ / 2 ≤ (2 : ℝ) ^ (c i + m * (erratumPrime i : ℤ)) := by
      have hsub := norm_sub_norm_le x (erratumPt c i m); rw [norm_sub_rev] at hsub; linarith
    have hnorm_hi : (2 : ℝ) ^ (c i + m * (erratumPrime i : ℤ)) ≤ 3 * ‖x‖ / 2 := by
      have hadd := norm_le_norm_add_norm_sub' (erratumPt c i m) x; linarith
    have habs_lt : |c i + m * (erratumPrime i : ℤ)| < (K : ℤ) := abs_lt.mpr
      ⟨(zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hK_lo.trans_le hnorm_lo),
       (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hnorm_hi.trans_lt hK_hi)⟩
    have hi_lt : i < K := by have hge := abs_exp_ge_of_shift c hc_lo hc_hi i m; omega
    have hp_ge1 : (1 : ℤ) ≤ (erratumPrime i : ℤ) := by have hp := erratumPrime_ge i; omega
    have hm_abs : |m| ≤ (K : ℤ) + |c i| := by
      have hmul : |m| ≤ |m * (erratumPrime i : ℤ)| := by
        calc |m| ≤ |m| * (erratumPrime i : ℤ) := le_mul_of_one_le_right (abs_nonneg m) hp_ge1
          _ = |m * (erratumPrime i : ℤ)| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have htri : |m * (erratumPrime i : ℤ)| ≤ |c i + m * (erratumPrime i : ℤ)| + |c i| := by
        have heq : m * (erratumPrime i : ℤ) = (c i + m * (erratumPrime i : ℤ)) + (-c i) := by ring
        conv_lhs => rw [heq]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      linarith
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt,
      Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr
        ⟨by linarith [neg_le_abs m], by linarith [le_abs_self m]⟩, rfl⟩⟩)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx_ne : x ≠ 0 := fun h0 ↦ hx (by rw [h0]; exact Set.mem_insert _ _)
  have hU_open : IsOpen (Metric.ball x (‖x‖ / 2) ∩ (Metric.closedBall x (‖x‖ / 2) ∩ S)ᶜ) :=
    Metric.isOpen_ball.inter (hfin_ball x hx_ne).isClosed.isOpen_compl
  exact Filter.mem_of_superset (hU_open.mem_nhds
    ⟨by simpa [Metric.mem_ball, dist_self] using half_pos (norm_pos_iff.mpr hx_ne),
      fun hmem ↦ hx hmem.2⟩)
    fun y hy hyS ↦ hy.2 ⟨Metric.ball_subset_closedBall hy.1, hyS⟩

/-- `erratumSectionsSet₁` is closed in `EuclideanSpace ℂ (Fin 3)`. -/
theorem isClosed_erratumSectionsSet₁ : IsClosed erratumSectionsSet₁ := by
  refine isClosed_erratumUnion erratumBaseExp (fun i ↦ ?_) (fun i ↦ ?_) <;>
  · have hp : (2 * i + 5 : ℤ) ≤ (erratumPrime i : ℤ) := by exact_mod_cast erratumPrime_ge i
    dsimp [erratumBaseExp]
    omega

/-- `erratumSectionsSet₂` is closed in `EuclideanSpace ℂ (Fin 3)`. -/
theorem isClosed_erratumSectionsSet₂ : IsClosed erratumSectionsSet₂ := by
  refine isClosed_erratumUnion (fun i ↦ erratumBaseExp i + erratumShift i)
    (fun i ↦ ?_) (fun i ↦ ?_) <;>
  · have hp : (2 * i + 5 : ℤ) ≤ (erratumPrime i : ℤ) := by exact_mod_cast erratumPrime_ge i
    dsimp [erratumBaseExp, erratumShift]
    split_ifs <;> omega

/-- Any three distinct vectors `erratumVec (f 0), erratumVec (f 1), erratumVec (f 2)` are
linearly independent over `ℂ`. -/
theorem linearIndependent_erratumVec {f : Fin 3 → ℕ} (hf : Function.Injective f) :
    LinearIndependent ℂ (fun k : Fin 3 ↦ erratumVec (f k)) := by
  let v : Fin 3 → ℂ := fun k ↦ ((f k : ℂ) + 1)⁻¹
  have hv_inj : Function.Injective v := by
    intro k₁ k₂ hk
    exact hf (Nat.cast_injective (add_right_cancel (inv_injective hk)))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  let d : Fin 3 → ℂ := fun k ↦ c k * (‖erratumRawVec (f k)‖⁻¹ : ℂ)
  have hd_sum : ∀ l : Fin 3, (∑ k : Fin 3, d k * v k ^ (l : ℕ)) = 0 := by
    intro l
    have hl := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u l) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, erratumVec_def,
      erratumRawVec_apply] at hl
    rw [Fin.sum_univ_three]
    convert hl using 1
    simp only [d, v]
    ring
  have hd0 : d = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv_inj hd_sum
  intro k
  have hdk : c k * (‖erratumRawVec (f k)‖⁻¹ : ℂ) = 0 := congrFun hd0 k
  have hnorm_ne : (‖erratumRawVec (f k)‖⁻¹ : ℂ) ≠ 0 := by
    simp [norm_ne_zero_iff.mpr (erratumRawVec_ne_zero (f k))]
  exact (mul_eq_zero.mp hdk).resolve_right hnorm_ne

private lemma fin3_injective_of_triple {i₀ i₁ i₂ : ℕ}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    Function.Injective ![i₀, i₁, i₂] := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | exact (h01 hab).elim | exact (h02 hab).elim | exact (h12 hab).elim
    | exact (h01.symm hab).elim | exact (h02.symm hab).elim | exact (h12.symm hab).elim

private lemma eq_of_smul_erratumVec_eq {i j : ℕ} {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0)
    (h : c₁ • erratumVec i = c₂ • erratumVec j) : i = j := by
  by_contra hij
  let k : ℕ := max i j + 1
  have hli := linearIndependent_erratumVec
    (fin3_injective_of_triple hij (by omega : i ≠ k) (by omega : j ≠ k))
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : (∑ t : Fin 3, (![c₁, -c₂, 0] t) • erratumVec (![i, j, k] t)) = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_smul, add_zero, neg_smul]
    rw [h, add_neg_cancel]
  exact hc₁ (hli ![c₁, -c₂, 0] hsum 0)

private lemma erratum_plane_at_most_two (Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
    (hΛ : Module.finrank ℂ Λ = 2) :
    ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ i : ℕ, erratumVec i ∈ Λ ↔ i ∈ s := by
  have hnot3 : ∀ i₀ i₁ i₂ : ℕ, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      erratumVec i₀ ∈ Λ → erratumVec i₁ ∈ Λ → erratumVec i₂ ∈ Λ → False := by
    intro i₀ i₁ i₂ h01 h02 h12 hm₀ hm₁ hm₂
    let f : Fin 3 → ℕ := ![i₀, i₁, i₂]
    have hf_inj := fin3_injective_of_triple h01 h02 h12
    have hli : LinearIndependent ℂ (fun t : Fin 3 ↦ (⟨erratumVec (f t), by
        fin_cases t <;> assumption⟩ : Λ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : (∑ t : Fin 3, c t • erratumVec (f t)) = 0 := by
        simpa [Subtype.ext_iff] using congrArg Subtype.val hc
      exact (Fintype.linearIndependent_iff.mp (linearIndependent_erratumVec hf_inj)) c hc'
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  by_cases h0 : ∃ i₀, erratumVec i₀ ∈ Λ
  · obtain ⟨i₀, hi₀⟩ := h0
    by_cases h1 : ∃ i₁, i₁ ≠ i₀ ∧ erratumVec i₁ ∈ Λ
    · obtain ⟨i₁, hne, hi₁⟩ := h1
      refine ⟨{i₀, i₁}, Finset.card_le_two, fun i ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
      by_contra hnot
      push Not at hnot
      exact hnot3 i₀ i₁ i hne.symm (Ne.symm hnot.1) (Ne.symm hnot.2) hi₀ hi₁ hi
    · refine ⟨{i₀}, by simp, fun i ↦ ?_⟩
      simp only [Finset.mem_singleton]
      exact ⟨fun hi ↦ by by_contra hne; exact h1 ⟨i, hne, hi⟩, fun h ↦ h ▸ hi₀⟩
  · exact ⟨∅, by simp, fun i ↦ ⟨fun hi ↦ (h0 ⟨i, hi⟩).elim, fun h ↦ by simp at h⟩⟩

/-- Every `2`-dimensional complex plane intersects `erratumSectionsSet₁` and
`erratumSectionsSet₂` in complex-homothetic sections. -/
theorem forall_plane_homothetic_erratumSections
    (Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) (hΛ : Module.finrank ℂ Λ = 2) :
    ∃ z : ℂ, z • ((Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₁) =
      (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₂ := by
  obtain ⟨s, hs_card, hs_mem⟩ := erratum_plane_at_most_two Λ hΛ
  have hex_k : ∃ k : ℤ, ∀ i ∈ s, ∃ d : ℤ, k = erratumShift i + d * (erratumPrime i : ℤ) := by
    rcases Nat.le_succ_iff.mp hs_card with hle1 | h2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        exact ⟨0, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
      · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1
        rw [hi_eq]
        exact ⟨erratumShift i, fun j hj ↦ ⟨0, by rw [Finset.mem_singleton.mp hj]; ring⟩⟩
    · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
      rw [hij_eq]
      let aNat : ℕ → ℕ := fun t ↦ if t = 0 then 0 else 1
      have haNat_cast : ∀ t, (aNat t : ℤ) = erratumShift t := fun t ↦ by
        dsimp [aNat, erratumShift]
        split_ifs <;> rfl
      obtain ⟨k₀, hkᵢ, hkⱼ⟩ := Nat.chineseRemainder (coprime_erratumPrime hij) (aNat i) (aNat j)
      have hmod_i : (k₀ : ℤ) ≡ erratumShift i [ZMOD (erratumPrime i : ℤ)] := by
        rw [← haNat_cast i, Int.natCast_modEq_iff]
        exact hkᵢ
      have hmod_j : (k₀ : ℤ) ≡ erratumShift j [ZMOD (erratumPrime j : ℤ)] := by
        rw [← haNat_cast j, Int.natCast_modEq_iff]
        exact hkⱼ
      refine ⟨(k₀ : ℤ), fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hmod_i.symm
        exact ⟨d, by linarith⟩
      · rw [Finset.mem_singleton.mp ht']
        obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hmod_j.symm
        exact ⟨d, by linarith⟩
  obtain ⟨k, hk⟩ := hex_k
  let z : ℂ := (2 : ℂ) ^ k
  have hmem_vec : ∀ {i : ℕ} {e : ℤ}, (2 : ℂ) ^ e • erratumVec i ∈ Λ → erratumVec i ∈ Λ := by
    intro i e hsm
    have hsm' := Λ.smul_mem ((2 : ℂ) ^ e)⁻¹ hsm
    rwa [inv_smul_smul₀ (zpow_ne_zero _ (by norm_num))] at hsm'
  refine ⟨z, ?_⟩
  ext x
  simp only [Set.mem_smul_set, Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨y, ⟨hyΛ, hy1⟩, rfl⟩
    refine ⟨Λ.smul_mem z hyΛ, ?_⟩
    rcases Set.mem_insert_iff.mp hy1 with rfl | hy1_u
    · rw [smul_zero]; exact Set.mem_insert 0 _
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hy1_u
      obtain ⟨i, m, rfl⟩ := hy1_u
      obtain ⟨d, hd⟩ := hk i ((hs_mem i).mp (hmem_vec hyΛ))
      refine Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m + d, ?_⟩⟩)
      rw [Set.mem_singleton_iff, smul_smul, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
      congr 2; rw [hd]; ring
  · rintro ⟨hxΛ, hx2⟩
    rcases Set.mem_insert_iff.mp hx2 with rfl | hx2_u
    · exact ⟨0, ⟨Λ.zero_mem, Set.mem_insert 0 _⟩, smul_zero z⟩
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hx2_u
      obtain ⟨i, m, rfl⟩ := hx2_u
      have hvec_mem := hmem_vec hxΛ
      obtain ⟨d, hd⟩ := hk i ((hs_mem i).mp hvec_mem)
      refine ⟨(2 : ℂ) ^ (erratumBaseExp i + (m - d) * (erratumPrime i : ℤ)) • erratumVec i,
        ⟨Λ.smul_mem _ hvec_mem, Set.mem_insert_of_mem _
          (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m - d, rfl⟩⟩)⟩, ?_⟩
      rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
      congr 2; rw [hd]; ring

private lemma erratum_plane_norm_eq {i : ℕ}
    {Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} (hvec : erratumVec i ∈ Λ)
    {z : ℂ} (hz : z • ((Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₁) =
      (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₂) :
    ∃ m : ℤ, ‖z‖ = (2 : ℝ) ^ (erratumShift i + m * (erratumPrime i : ℤ)) := by
  let x₀ : EuclideanSpace ℂ (Fin 3) := (2 : ℂ) ^ (erratumBaseExp i) • erratumVec i
  have hx₀_mem : x₀ ∈ (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₁ :=
    ⟨Λ.smul_mem _ hvec, Set.mem_insert_of_mem _
      (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨0, by simp [x₀]⟩⟩)⟩
  have hy₀_mem : (2 : ℂ) ^ (erratumBaseExp i + erratumShift i) • erratumVec i ∈
      (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₂ :=
    ⟨Λ.smul_mem _ hvec, Set.mem_insert_of_mem _
      (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨0, by simp⟩⟩)⟩
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0] at hz
    have hy₀_in : (2 : ℂ) ^ (erratumBaseExp i + erratumShift i) • erratumVec i ∈
        (0 : ℂ) • ((Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₁) :=
      hz.symm ▸ hy₀_mem
    obtain ⟨w, _, hw⟩ := Set.mem_smul_set.mp hy₀_in
    rw [zero_smul] at hw
    have hnorm := congrArg norm hw
    rw [norm_zero, norm_smul, norm_erratumVec, mul_one, norm_zpow, Complex.norm_ofNat] at hnorm
    linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (erratumBaseExp i + erratumShift i))]
  have hzx₀_mem : z • x₀ ∈ (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₂ :=
    hz ▸ Set.smul_mem_smul_set hx₀_mem
  have hzx₀_ne : z • x₀ ≠ 0 :=
    smul_ne_zero hz_ne (smul_ne_zero (zpow_ne_zero _ (by norm_num)) (erratumVec_ne_zero i))
  rcases Set.mem_insert_iff.mp hzx₀_mem.2 with h0 | hzx₀_u
  · exact (hzx₀_ne h0).elim
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hzx₀_u
  obtain ⟨j, m, hj⟩ := hzx₀_u
  have hcoeff_ne : z * (2 : ℂ) ^ (erratumBaseExp i) ≠ 0 :=
    mul_ne_zero hz_ne (zpow_ne_zero _ (by norm_num))
  have hsmul_eq : (z * (2 : ℂ) ^ (erratumBaseExp i)) • erratumVec i =
      (2 : ℂ) ^ (erratumBaseExp j + erratumShift j + m * (erratumPrime j : ℤ)) •
        erratumVec j := by
    simpa [x₀, smul_smul] using hj
  obtain rfl := eq_of_smul_erratumVec_eq hcoeff_ne hsmul_eq
  have hnorm_eq := congrArg norm hsmul_eq
  rw [norm_smul, norm_smul, norm_erratumVec, mul_one, mul_one, norm_mul, norm_zpow, norm_zpow,
    Complex.norm_ofNat] at hnorm_eq
  have hadd : (2 : ℝ) ^ (erratumBaseExp i + erratumShift i + m * (erratumPrime i : ℤ)) =
      (2 : ℝ) ^ (erratumShift i + m * (erratumPrime i : ℤ)) * (2 : ℝ) ^ (erratumBaseExp i) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  rw [hadd] at hnorm_eq
  exact ⟨m, mul_right_cancel₀ (zpow_ne_zero _ (by norm_num)) hnorm_eq⟩

/-- Refutation of Lemma 4 without boundedness: there is no single modulus `r : ℝ`
working across all `2`-dimensional planes for `erratumSectionsSet₁` and `erratumSectionsSet₂`. -/
theorem not_exists_const_norm_erratumSections :
    ¬ ∃ r : ℝ, ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, ‖z‖ = r ∧
        z • ((Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₁) =
          (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ erratumSectionsSet₂ := by
  rintro ⟨r, hr⟩
  have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hex_r : ∀ i : ℕ, ∃ m : ℤ,
      r = (2 : ℝ) ^ (erratumShift i + m * (erratumPrime i : ℤ)) := by
    intro i
    obtain ⟨Λ, hΛ, hvec⟩ := exists_finrank_eq_two_of_ne_zero hdim (erratumVec_ne_zero i)
    obtain ⟨z, hzr, hz⟩ := hr Λ hΛ
    obtain ⟨m, hm⟩ := erratum_plane_norm_eq hvec hz
    exact ⟨m, hzr.symm.trans hm⟩
  obtain ⟨m₀, hm₀⟩ := hex_r 0
  let k : ℤ := m₀ * (erratumPrime 0 : ℤ)
  have hk_eq : r = (2 : ℝ) ^ k := by simpa [k, erratumShift] using hm₀
  have hk_ne_one : k ≠ 1 := by
    intro h1
    have hp0 : 5 ≤ erratumPrime 0 := erratumPrime_ge 0
    have hle : (erratumPrime 0 : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) ⟨m₀, by linarith⟩
    omega
  let N : ℕ := (k - 1).natAbs + 1
  have hN_ne : N ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨mN, hmN⟩ := hex_r N
  rw [hk_eq] at hmN
  have hpow_inj : StrictMono (fun t : ℤ ↦ (2 : ℝ) ^ t) :=
    zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)
  have hk_N : k = 1 + mN * (erratumPrime N : ℤ) := by
    rw [erratumShift_def, ite_eq_right hN_ne] at hmN
    exact hpow_inj.injective hmN
  have hdvd_nat : erratumPrime N ∣ (k - 1).natAbs := by
    rw [← Int.natCast_dvd]
    exact ⟨mN, by linarith⟩
  have hpos_abs : 0 < (k - 1).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hk_ne_one)
  have hp_le : erratumPrime N ≤ (k - 1).natAbs := Nat.le_of_dvd hpos_abs hdvd_nat
  have hp_ge : 2 * N + 5 ≤ erratumPrime N := erratumPrime_ge N
  omega

private lemma smul_submodule_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Λ : Submodule ℂ E) {z : ℂ} (hz : z ≠ 0) : z • (Λ : Set E) = (Λ : Set E) := by
  ext x
  simp only [Set.mem_smul_set, SetLike.mem_coe]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ Λ.smul_mem z hy,
    fun hx ↦ ⟨z⁻¹ • x, Λ.smul_mem z⁻¹ hx, smul_inv_smul₀ hz x⟩⟩

/-- Refutation of Theorem 1 without boundedness: no single `z : ℂ` satisfies
`z • erratumSectionsSet₁ = erratumSectionsSet₂`. -/
theorem not_exists_global_homothety_erratumSections :
    ¬ ∃ z : ℂ, z • erratumSectionsSet₁ = erratumSectionsSet₂ := by
  rintro ⟨z, hz⟩
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0] at hz
    have hy₀ : (2 : ℂ) ^ (erratumBaseExp 0) • erratumVec 0 ∈ erratumSectionsSet₂ :=
      Set.mem_insert_of_mem _
        (Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨0, by simp [erratumShift]⟩⟩)
    have hy₀_in : (2 : ℂ) ^ (erratumBaseExp 0) • erratumVec 0 ∈ (0 : ℂ) • erratumSectionsSet₁ :=
      hz.symm ▸ hy₀
    obtain ⟨w, _, hw⟩ := Set.mem_smul_set.mp hy₀_in
    rw [zero_smul] at hw
    have hnorm := congrArg norm hw
    rw [norm_zero, norm_smul, norm_erratumVec, mul_one, norm_zpow, Complex.norm_ofNat] at hnorm
    linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (erratumBaseExp 0))]
  refine not_exists_const_norm_erratumSections ⟨‖z‖, fun Λ _ ↦ ⟨z, rfl, ?_⟩⟩
  rw [Set.smul_set_inter₀ hz_ne, smul_submodule_eq Λ hz_ne, hz]

/-- Counterexample to Lemma 4 for unbounded closed sets in
`EuclideanSpace ℂ (Fin 3)`. -/
theorem lemwlg_counterexample_unbounded :
    ∃ K₁ K₂ : Set (EuclideanSpace ℂ (Fin 3)),
      IsClosed K₁ ∧ IsClosed K₂ ∧
      (∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), Module.finrank ℂ Λ = 2 →
        ∃ z : ℂ, z • ((Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ K₁) =
          (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ K₂) ∧
      ¬ ∃ r : ℝ, ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), Module.finrank ℂ Λ = 2 →
        ∃ z : ℂ, ‖z‖ = r ∧ z • ((Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ K₁) =
          (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ K₂ :=
  ⟨erratumSectionsSet₁, erratumSectionsSet₂, isClosed_erratumSectionsSet₁,
    isClosed_erratumSectionsSet₂, forall_plane_homothetic_erratumSections,
    not_exists_const_norm_erratumSections⟩

/-- Counterexample to Theorem 1 for unbounded closed sets in
`EuclideanSpace ℂ (Fin 3)`. -/
theorem mainsec_counterexample_unbounded :
    ∃ K₁ K₂ : Set (EuclideanSpace ℂ (Fin 3)),
      IsClosed K₁ ∧ IsClosed K₂ ∧
      (∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), Module.finrank ℂ Λ = 2 →
        ∃ z : ℂ, z • ((Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ K₁) =
          (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ K₂) ∧
      ¬ ∃ z : ℂ, z • K₁ = K₂ :=
  ⟨erratumSectionsSet₁, erratumSectionsSet₂, isClosed_erratumSectionsSet₁,
    isClosed_erratumSectionsSet₂, forall_plane_homothetic_erratumSections,
    not_exists_global_homothety_erratumSections⟩

end ErratumUnbounded

/-! ### Repaired constant-modulus lemma and plane-section theorems -/

section RepairedMain

private lemma norm_eq_of_smul_eq_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A : Set E} (hbdd : Bornology.IsBounded A)
    (hne : (A \ {0}).Nonempty) {z₁ z₂ : ℂ} (hz : z₁ • A = z₂ • A) :
    ‖z₁‖ = ‖z₂‖ := by
  obtain ⟨x₀, hx₀_A, hx₀_ne⟩ := hne
  let S : Set ℝ := norm '' A
  have hS_ne : S.Nonempty := ⟨‖x₀‖, ⟨x₀, hx₀_A, rfl⟩⟩
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  have hS_bdd : BddAbove S := ⟨R, by rintro _ ⟨x, hx, rfl⟩; exact hR x hx⟩
  let M : ℝ := sSup S
  have hM_le : ∀ x ∈ A, ‖x‖ ≤ M := fun x hx ↦ le_csSup hS_bdd ⟨x, hx, rfl⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hx₀_ne) (hM_le x₀ hx₀_A)
  have hle_dir : ∀ {a b : ℂ}, a • A = b • A → ‖a‖ * M ≤ ‖b‖ * M := fun {a b} hab ↦ by
    by_cases ha : a = 0
    · rw [ha, norm_zero, zero_mul]; exact mul_nonneg (norm_nonneg b) hM_pos.le
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hM_bound : M ≤ (‖b‖ / ‖a‖) * M := csSup_le hS_ne fun _ ⟨x, hx, hxn⟩ ↦ by
        obtain ⟨y, hy, hy_eq⟩ := Set.mem_smul_set.mp (hab ▸ Set.smul_mem_smul_set hx)
        have hnorm_eq : ‖a‖ * ‖x‖ = ‖b‖ * ‖y‖ := by simpa [norm_smul] using congrArg norm hy_eq.symm
        have hprod : ‖a‖ * ‖x‖ ≤ ‖b‖ * M :=
          hnorm_eq ▸ mul_le_mul_of_nonneg_left (hM_le y hy) (norm_nonneg b)
        calc _ = ‖x‖ := hxn.symm
          _ = (‖a‖ * ‖x‖) / ‖a‖ := by field_simp [ha_pos.ne']
          _ ≤ (‖b‖ * M) / ‖a‖ := div_le_div_of_nonneg_right hprod ha_pos.le
          _ = (‖b‖ / ‖a‖) * M := by ring
      calc ‖a‖ * M ≤ ‖a‖ * ((‖b‖ / ‖a‖) * M) := mul_le_mul_of_nonneg_left hM_bound ha_pos.le
        _ = ‖b‖ * M := by field_simp [ha_pos.ne']
  exact mul_right_cancel₀ hM_pos.ne' (le_antisymm (hle_dir hz) (hle_dir hz.symm))

private lemma ne_zero_of_smul_inter_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A B : Set E} (hB : ¬ (B ⊆ {0})) {z : ℂ} (hz : z • A = B) : z ≠ 0 := by
  intro h0; rw [h0] at hz
  refine hB fun y hy ↦ ?_
  obtain ⟨w, _, hw⟩ := Set.mem_smul_set.mp (hz.symm ▸ hy)
  rw [zero_smul] at hw
  exact Set.mem_singleton_iff.mpr hw.symm

private lemma norm_eq_of_smul_eq_of_isBounded_or {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A B : Set E} (hbdd : Bornology.IsBounded A ∨ Bornology.IsBounded B)
    (hA : (A \ {0}).Nonempty) (hB : (B \ {0}).Nonempty)
    {z₁ z₂ : ℂ} (h1 : z₁ • A = B) (h2 : z₂ • A = B) :
    ‖z₁‖ = ‖z₂‖ := by
  have hB_not : ¬ (B ⊆ {0}) := fun hsub ↦
    let ⟨y, hyB, hyne⟩ := hB; hyne (Set.mem_singleton_iff.mp (hsub hyB))
  have hz₁_ne : z₁ ≠ 0 := ne_zero_of_smul_inter_eq hB_not h1
  have hz₂_ne : z₂ ≠ 0 := ne_zero_of_smul_inter_eq hB_not h2
  rcases hbdd with hAbdd | hBbdd
  · exact norm_eq_of_smul_eq_of_isBounded hAbdd hA (h1.trans h2.symm)
  · have hinv1 : z₁⁻¹ • B = A := by rw [← h1, inv_smul_smul₀ hz₁_ne]
    have hinv2 : z₂⁻¹ • B = A := by rw [← h2, inv_smul_smul₀ hz₂_ne]
    have hnorm_inv := norm_eq_of_smul_eq_of_isBounded hBbdd hB (hinv1.trans hinv2.symm)
    rw [norm_inv, norm_inv] at hnorm_inv
    exact inv_injective hnorm_inv

/-- Key non-degeneracy plane equivalence for Lemma 4: when `(K₂ \ {0}).Nonempty` and
every `2`-dimensional plane has homothetic sections, a `2`-dimensional plane `Λ` meets `K₁`
trivially (`⊆ {0}`) if and only if it meets `K₂` trivially (`⊆ {0}`). -/
theorem inter_subset_singleton_zero_iff_of_forall_plane {n : ℕ}
    {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))} (hK₂ : (K₂ \ {0}).Nonempty)
    (hsec : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
        (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂)
    {Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hΛ : Module.finrank ℂ Λ = 2) :
    (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁ ⊆ {0} ↔
      (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂ ⊆ {0} := by
  constructor
  · intro h1 y hy
    obtain ⟨z, hz⟩ := hsec Λ hΛ
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp (hz.symm ▸ hy)
    simp [Set.mem_singleton_iff.mp (h1 hx)]
  · intro h2 x hx
    by_contra hx0
    obtain ⟨y₀, hy₀_K₂, hy₀_ne⟩ := hK₂
    have hy₀_not_Λ : y₀ ∉ Λ := fun hy₀_Λ ↦
      hy₀_ne (Set.mem_singleton_iff.mp (h2 ⟨hy₀_Λ, hy₀_K₂⟩))
    have hy₀_not_span : y₀ ∉ ℂ ∙ x := fun hy₀_span ↦
      hy₀_not_Λ ((Submodule.span_singleton_le_iff_mem x Λ).mpr hx.1 hy₀_span)
    let Λ' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := (ℂ ∙ x) ⊔ (ℂ ∙ y₀)
    have hΛ'_dim : Module.finrank ℂ Λ' = 2 := by
      dsimp [Λ']; rw [Submodule.finrank_sup_span_singleton hy₀_not_span, finrank_span_singleton hx0]
    obtain ⟨z', hz'⟩ := hsec Λ' hΛ'_dim
    have hy₀_Λ' : y₀ ∈ (Λ' : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂ :=
      ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self y₀), hy₀_K₂⟩
    have hz'_ne : z' ≠ 0 := ne_zero_of_smul_inter_eq
      (fun hsub ↦ hy₀_ne (Set.mem_singleton_iff.mp (hsub hy₀_Λ'))) hz'
    have hx_Λ' : x ∈ (Λ' : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁ :=
      ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self x), hx.2⟩
    have hzx_0 : z' • x = 0 := Set.mem_singleton_iff.mp
      (h2 ⟨Λ.smul_mem z' hx.1, (hz' ▸ Set.smul_mem_smul_set hx_Λ').2⟩)
    exact (smul_ne_zero hz'_ne hx0) hzx_0

private lemma smul_inter_line_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {L Λ : Submodule ℂ E} (hL : L ≤ Λ) {K₁ K₂ : Set E} {z : ℂ} (hz : z ≠ 0)
    (hΛ : z • ((Λ : Set E) ∩ K₁) = (Λ : Set E) ∩ K₂) :
    z • ((L : Set E) ∩ K₁) = (L : Set E) ∩ K₂ := by
  have hL_inter : ∀ K : Set E, (L : Set E) ∩ ((Λ : Set E) ∩ K) = (L : Set E) ∩ K := fun K ↦ by
    ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨hxL, _, hxK⟩ ↦ ⟨hxL, hxK⟩, fun ⟨hxL, hxK⟩ ↦ ⟨hxL, hL hxL, hxK⟩⟩
  calc z • ((L : Set E) ∩ K₁)
      = z • ((L : Set E) ∩ ((Λ : Set E) ∩ K₁)) := by rw [hL_inter K₁]
    _ = (z • (L : Set E)) ∩ (z • ((Λ : Set E) ∩ K₁)) := Set.smul_set_inter₀ hz
    _ = (L : Set E) ∩ ((Λ : Set E) ∩ K₂) := by rw [smul_submodule_eq L hz, hΛ]
    _ = (L : Set E) ∩ K₂ := hL_inter K₂

private lemma smul_subset_singleton_zero_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : Set E} (hA : A ⊆ {0}) (z : ℂ) : z • A = A := by
  ext x; simp only [Set.mem_smul_set]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
      have hy0 := Set.mem_singleton_iff.mp (hA hy); simpa [hy0, ← hyx] using hy,
    fun hx ↦ ⟨0, (Set.mem_singleton_iff.mp (hA hx)) ▸ hx,
      by simp [Set.mem_singleton_iff.mp (hA hx)]⟩⟩

/-- Strong form of Lemma 4 under boundedness of at least one of `K₁, K₂`: either
every `2`-dimensional plane admits a homothety of a fixed positive modulus `r > 0`, or we are in
the degenerate zero-target case `K₁.Nonempty ∧ K₂ = {0}`. -/
theorem lemwlg_pos_or_degenerate {n : ℕ} (hn : 3 ≤ n)
    {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hbdd : Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂)
    (hsec : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
        (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) :
    (∃ r : ℝ, 0 < r ∧
      ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
        ∃ z : ℂ, ‖z‖ = r ∧
          z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
            (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) ∨
      (K₁.Nonempty ∧ K₂ = {0}) := by
  have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v ⟨0, by omega⟩) h0
    simp [e₀] at hc
  by_cases hK₂_nt : (K₂ \ {0}).Nonempty
  · have hK₁_nt : (K₁ \ {0}).Nonempty := by
      obtain ⟨y₀, hy₀_K₂, hy₀_ne⟩ := hK₂_nt
      obtain ⟨Λ, hΛ, hy₀_Λ⟩ := exists_finrank_eq_two_of_ne_zero hdim hy₀_ne
      obtain ⟨z, hz⟩ := hsec Λ hΛ
      have hy₀_in : y₀ ∈ z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) :=
        hz.symm ▸ ⟨hy₀_Λ, hy₀_K₂⟩
      obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy₀_in
      exact ⟨x, hx.2, fun h0 ↦ hy₀_ne (Set.mem_singleton_iff.mpr (by rw [h0, smul_zero]))⟩
    obtain ⟨x₀, hx₀_K₁, hx₀_ne⟩ := hK₁_nt
    let L₀ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := ℂ ∙ x₀
    obtain ⟨Λ₀, hΛ₀, hx₀_Λ₀⟩ := exists_finrank_eq_two_of_ne_zero hdim hx₀_ne
    obtain ⟨z₀, hz₀⟩ := hsec Λ₀ hΛ₀
    have hz_of_mem : ∀ {Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n))}, Module.finrank ℂ Λ = 2 →
        ∀ {x : EuclideanSpace ℂ (Fin n)}, x ∈ (Λ : Set _) ∩ K₁ → x ≠ 0 →
        ∀ {z : ℂ}, z • ((Λ : Set _) ∩ K₁) = (Λ : Set _) ∩ K₂ → z ≠ 0 :=
      fun {Λ} hΛ {x} hx hxne {z} hz ↦ ne_zero_of_smul_inter_eq (fun h2 ↦
        hxne (Set.mem_singleton_iff.mp
          ((inter_subset_singleton_zero_iff_of_forall_plane hK₂_nt hsec hΛ).mpr h2 hx))) hz
    have hz₀_ne : z₀ ≠ 0 := hz_of_mem hΛ₀ ⟨hx₀_Λ₀, hx₀_K₁⟩ hx₀_ne hz₀
    have hz₀_L₀ := smul_inter_line_eq
      ((Submodule.span_singleton_le_iff_mem x₀ Λ₀).mpr hx₀_Λ₀) hz₀_ne hz₀
    have hL₀_K₁_nt : (((L₀ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) \ {0}).Nonempty :=
      ⟨x₀, ⟨Submodule.mem_span_singleton_self x₀, hx₀_K₁⟩, hx₀_ne⟩
    have hL₀_K₂_nt : (((L₀ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) \ {0}).Nonempty :=
      ⟨z₀ • x₀, hz₀_L₀ ▸ Set.smul_mem_smul_set ⟨Submodule.mem_span_singleton_self x₀, hx₀_K₁⟩,
        smul_ne_zero hz₀_ne hx₀_ne⟩
    have hbdd_L₀ : Bornology.IsBounded ((L₀ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) ∨
        Bornology.IsBounded ((L₀ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) :=
      hbdd.imp (fun h ↦ h.subset Set.inter_subset_right)
        (fun h ↦ h.subset Set.inter_subset_right)
    refine Or.inl ⟨‖z₀‖, norm_pos_iff.mpr hz₀_ne, fun Λ hΛ ↦ ?_⟩
    by_cases htriv : (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁ ⊆ {0}
    · have htriv₂ := (inter_subset_singleton_zero_iff_of_forall_plane hK₂_nt hsec hΛ).mp htriv
      obtain ⟨z, hz⟩ := hsec Λ hΛ
      have h0_iff : (0 : EuclideanSpace ℂ (Fin n)) ∈ (Λ : Set _) ∩ K₁ ↔
          (0 : EuclideanSpace ℂ (Fin n)) ∈ (Λ : Set _) ∩ K₂ := by
        refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
        · have h0' : z • (0 : EuclideanSpace ℂ (Fin n)) ∈ (Λ : Set _) ∩ K₂ :=
            hz ▸ Set.smul_mem_smul_set h0
          simpa using h0'
        · have h0' : (0 : EuclideanSpace ℂ (Fin n)) ∈
              z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) := hz.symm ▸ h0
          obtain ⟨w, hw, _⟩ := Set.mem_smul_set.mp h0'
          exact (Set.mem_singleton_iff.mp (htriv hw)) ▸ hw
      have heq_inter : (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁ =
          (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂ := by
        ext y
        exact ⟨fun hy ↦ (Set.mem_singleton_iff.mp (htriv hy)) ▸
            h0_iff.mp ((Set.mem_singleton_iff.mp (htriv hy)) ▸ hy),
          fun hy ↦ (Set.mem_singleton_iff.mp (htriv₂ hy)) ▸
            h0_iff.mpr ((Set.mem_singleton_iff.mp (htriv₂ hy)) ▸ hy)⟩
      refine ⟨(‖z₀‖ : ℂ), by simp [Complex.norm_real], ?_⟩
      rw [heq_inter, smul_subset_singleton_zero_eq htriv₂]
    · rw [Set.not_subset] at htriv
      obtain ⟨x, hx_inter, hx_ne⟩ := htriv
      obtain ⟨z, hz⟩ := hsec Λ hΛ
      have hz_ne : z ≠ 0 := hz_of_mem hΛ hx_inter hx_ne hz
      by_cases hL₀_le : L₀ ≤ Λ
      · exact ⟨z, norm_eq_of_smul_eq_of_isBounded_or hbdd_L₀ hL₀_K₁_nt hL₀_K₂_nt
          (smul_inter_line_eq hL₀_le hz_ne hz) hz₀_L₀, hz⟩
      · have hx₀_not_Λ : x₀ ∉ Λ := fun hx₀_in ↦
          hL₀_le ((Submodule.span_singleton_le_iff_mem x₀ Λ).mpr hx₀_in)
        let L' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := ℂ ∙ x
        have hL'_le : L' ≤ Λ := (Submodule.span_singleton_le_iff_mem x Λ).mpr hx_inter.1
        have hx₀_not_L' : x₀ ∉ L' := fun hmem ↦ hx₀_not_Λ (hL'_le hmem)
        let Λ' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := L' ⊔ L₀
        have hΛ'_dim : Module.finrank ℂ Λ' = 2 := by
          dsimp [Λ', L₀]
          rw [Submodule.finrank_sup_span_singleton hx₀_not_L', finrank_span_singleton hx_ne]
        obtain ⟨z', hz'⟩ := hsec Λ' hΛ'_dim
        have hz'_ne : z' ≠ 0 := hz_of_mem hΛ'_dim
          ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀), hx₀_K₁⟩ hx₀_ne hz'
        have hz'_L' := smul_inter_line_eq le_sup_left hz'_ne hz'
        have hL'_K₁_nt : (((L' : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) \ {0}).Nonempty :=
          ⟨x, ⟨Submodule.mem_span_singleton_self x, hx_inter.2⟩, hx_ne⟩
        have hL'_K₂_nt : (((L' : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) \ {0}).Nonempty :=
          ⟨z' • x, hz'_L' ▸ Set.smul_mem_smul_set ⟨Submodule.mem_span_singleton_self x,
            hx_inter.2⟩, smul_ne_zero hz'_ne hx_ne⟩
        have hbdd_L' : Bornology.IsBounded ((L' : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) ∨
            Bornology.IsBounded ((L' : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) :=
          hbdd.imp (fun h ↦ h.subset Set.inter_subset_right)
            (fun h ↦ h.subset Set.inter_subset_right)
        have hnorm1 := norm_eq_of_smul_eq_of_isBounded_or hbdd_L' hL'_K₁_nt hL'_K₂_nt
          (smul_inter_line_eq hL'_le hz_ne hz) hz'_L'
        have hnorm2 := norm_eq_of_smul_eq_of_isBounded_or hbdd_L₀ hL₀_K₁_nt hL₀_K₂_nt
          (smul_inter_line_eq le_sup_right hz'_ne hz') hz₀_L₀
        exact ⟨z, hnorm1.trans hnorm2, hz⟩
  · have hK₂_sub : K₂ ⊆ {0} := fun y hy ↦ by by_contra hy0; exact hK₂_nt ⟨y, hy, hy0⟩
    by_cases hK₂_empty : K₂ = ∅
    · have hK₁_empty : K₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        obtain ⟨Λ, hΛ, hx_Λ⟩ : ∃ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)),
            Module.finrank ℂ Λ = 2 ∧ x ∈ Λ := by
          by_cases hx0 : x = 0
          · obtain ⟨Λ, hΛ, _⟩ := exists_finrank_eq_two_of_ne_zero hdim he₀_ne
            exact ⟨Λ, hΛ, hx0 ▸ Λ.zero_mem⟩
          · exact exists_finrank_eq_two_of_ne_zero hdim hx0
        obtain ⟨z, hz⟩ := hsec Λ hΛ
        rw [hK₂_empty, Set.inter_empty, Set.smul_set_eq_empty] at hz
        have hx_empty : x ∈ (∅ : Set (EuclideanSpace ℂ (Fin n))) := hz ▸ ⟨hx_Λ, hx⟩
        exact hx_empty
      refine Or.inl ⟨1, zero_lt_one, fun Λ _ ↦ ⟨1, by simp, ?_⟩⟩
      simp [hK₁_empty, hK₂_empty]
    · obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hK₂_empty
      have hK₂_eq : K₂ = {0} := Set.Subset.antisymm hK₂_sub
        (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hK₂_sub hy₀)) ▸ hy₀))
      obtain ⟨Λ₀, hΛ₀, _⟩ := exists_finrank_eq_two_of_ne_zero hdim he₀_ne
      obtain ⟨z₀, hz₀⟩ := hsec Λ₀ hΛ₀
      have h0_in : (0 : EuclideanSpace ℂ (Fin n)) ∈
          z₀ • ((Λ₀ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) :=
        hz₀.symm ▸ ⟨Λ₀.zero_mem, hK₂_eq ▸ rfl⟩
      obtain ⟨w, hw, _⟩ := Set.mem_smul_set.mp h0_in
      exact Or.inr ⟨⟨w, hw.2⟩, hK₂_eq⟩

private lemma mainsec_circle_of_isClosed_inter {n : ℕ} (hn : 3 ≤ n)
    {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hclosed : ∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ L = 1 →
      IsClosed ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) ∧
        IsClosed ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂))
    (hsec : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : Circle, z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
        (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) :
    ∃ z : Circle, z • K₁ = K₂ := by
  have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ), 0, fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v ⟨0, by omega⟩) h
      simp at hc⟩⟩
  let C : {L : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // Module.finrank ℂ L = 1} → Set Circle :=
    fun L ↦ homothetySet ((L.1 : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁)
      ((L.1 : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂)
  have hpair : Pairwise fun L₁ L₂ ↦ (C L₁ ∩ C L₂).Nonempty := by
    intro L₁ L₂ _
    obtain ⟨Λ, hΛ, hL₁, hL₂⟩ := exists_finrank_eq_two_sup_lines hdim L₁.2 L₂.2
    obtain ⟨z, hz⟩ := hsec Λ hΛ
    have hz_mem : ∀ {L : Submodule ℂ (EuclideanSpace ℂ (Fin n))}, L ≤ Λ →
        z ∈ homothetySet ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁)
          ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) := fun {L} hL ↦ by
      rw [mem_homothetySet_iff, Circle.smul_def]
      exact smul_inter_line_eq hL z.coe_ne_zero (by simpa [Circle.smul_def] using hz)
    exact ⟨z, hz_mem hL₁, hz_mem hL₂⟩
  have hC : ∀ L, Subgroup.IsMulCoset (C L) ∧ IsClosed (C L) := fun L ↦ by
    obtain ⟨Λ, hΛ, hL, _⟩ := exists_finrank_eq_two_sup_lines hdim L.2 L.2
    obtain ⟨u, hu⟩ := hsec Λ hΛ
    have huL : u ∈ C L := by
      dsimp [C]
      rw [mem_homothetySet_iff, Circle.smul_def]
      exact smul_inter_line_eq hL u.coe_ne_zero (by simpa [Circle.smul_def] using hu)
    exact isMulCoset_and_isClosed_homothetySet (hclosed L.1 L.2).1 (hclosed L.1 L.2).2 ⟨u, huL⟩
  obtain ⟨z, hz⟩ := helly_circle_cosets_iInter hC hpair
  rw [← homothetySet_eq_iInter_lines, mem_homothetySet_iff] at hz
  exact ⟨z, hz⟩

/-- Unbounded `Circle`-homothety version of Theorem 1: for any closed subsets `K₁, K₂`
of `EuclideanSpace ℂ (Fin n)` (`3 ≤ n`) without boundedness, if every `2`-dimensional complex
plane has unit-circle homothetic sections, then `∃ z : Circle, z • K₁ = K₂`. -/
theorem mainsec_circle {n : ℕ} (hn : 3 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hsec : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : Circle, z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
        (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) :
    ∃ z : Circle, z • K₁ = K₂ :=
  mainsec_circle_of_isClosed_inter hn
    (fun L _ ↦ ⟨L.isClosed_of_finiteDimensional.inter hK₁,
      L.isClosed_of_finiteDimensional.inter hK₂⟩)
    hsec

private lemma circle_sections_of_const_norm {n : ℕ}
    {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))} {r : ℝ} (hr_pos : 0 < r)
    (hr : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, ‖z‖ = r ∧
        z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
          (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂)
    (Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hΛ : Module.finrank ℂ Λ = 2) :
    ∃ u : Circle, u • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ ((r : ℂ) • K₁)) =
      (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂ := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  obtain ⟨z, hzr, hz⟩ := hr Λ hΛ
  let uC : ℂ := z / (r : ℂ)
  have hu_norm : ‖uC‖ = 1 := by
    dsimp [uC]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hzr, div_self hr_pos.ne']
  let u : Circle := ⟨uC, mem_sphere_zero_iff_norm.mpr hu_norm⟩
  refine ⟨u, ?_⟩
  calc u • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ ((r : ℂ) • K₁))
      = (u : ℂ) • (((r : ℂ) • (Λ : Set _)) ∩ ((r : ℂ) • K₁)) := by
        rw [Circle.smul_def, smul_submodule_eq Λ hr_ne]
    _ = (u : ℂ) • ((r : ℂ) • ((Λ : Set _) ∩ K₁)) := by rw [Set.smul_set_inter₀ hr_ne]
    _ = z • ((Λ : Set _) ∩ K₁) := by rw [smul_smul]; simp [u, uC, div_mul_cancel₀ z hr_ne]
    _ = (Λ : Set _) ∩ K₂ := hz

/-- Repaired Theorem 1 under boundedness (`Bornology.IsBounded K₁ ∨ Bornology.IsBounded
K₂`): if `K₁, K₂ ⊂ EuclideanSpace ℂ (Fin n)` (`3 ≤ n`) are closed, at least one is bounded, and
every `2`-dimensional complex plane has complex-homothetic sections, then `∃ z : ℂ, z • K₁ = K₂`. -/
theorem mainsec {n : ℕ} (hn : 3 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hbdd : Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂)
    (hsec : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
        (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) :
    ∃ z : ℂ, z • K₁ = K₂ := by
  rcases lemwlg_pos_or_degenerate hn hbdd hsec with ⟨r, hr_pos, hr⟩ | ⟨hK₁_ne, rfl⟩
  · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    obtain ⟨u, hu⟩ := mainsec_circle hn (hK₁.smul_of_ne_zero hr_ne) hK₂
      (circle_sections_of_const_norm hr_pos hr)
    refine ⟨(u : ℂ) * (r : ℂ), ?_⟩
    rw [← smul_smul]
    simpa [Circle.smul_def] using hu
  · exact ⟨0, Set.zero_smul_set hK₁_ne⟩

/-- Repaired Lemma 4 under `Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂`: there
exists a constant modulus `r : ℝ` such that every `2`-dimensional complex plane admits a
homothety `z` with `‖z‖ = r` mapping `Λ ∩ K₁` onto `Λ ∩ K₂`. -/
theorem lemwlg {n : ℕ} (hn : 3 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hbdd : Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂)
    (hsec : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
        (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) :
    ∃ r : ℝ, ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, ‖z‖ = r ∧
        z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
          (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂ := by
  obtain ⟨z, hz⟩ := mainsec hn hK₁ hK₂ hbdd hsec
  by_cases hz0 : z = 0
  · refine ⟨0, fun Λ hΛ ↦ ⟨0, norm_zero, ?_⟩⟩
    subst hz0
    obtain ⟨w, hw⟩ := hsec Λ hΛ
    rcases Set.eq_empty_or_nonempty K₁ with rfl | hK₁_ne
    · rw [Set.smul_set_empty] at hz
      simp [← hz]
    · have hK₂_eq : K₂ = {0} := by rw [← hz, Set.zero_smul_set hK₁_ne]; rfl
      have hΛK₂ : (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂ = {0} := by
        rw [hK₂_eq]; ext x; exact ⟨fun ⟨_, hx2⟩ ↦ hx2, fun hx ↦ ⟨hx ▸ Λ.zero_mem, hx⟩⟩
      have hne : ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁).Nonempty := by
        rw [← Set.smul_set_nonempty (a := w), hw, hΛK₂]; exact Set.singleton_nonempty 0
      rw [Set.zero_smul_set hne, hΛK₂]
      rfl
  · refine ⟨‖z‖, fun Λ _ ↦ ⟨z, rfl, ?_⟩⟩
    rw [Set.smul_set_inter₀ hz0, smul_submodule_eq Λ hz0, hz]

/-- Compact version of Theorem 1: if `K₁, K₂ ⊂ EuclideanSpace ℂ (Fin n)` (`3 ≤ n`)
satisfy `IsCompact K₁ ∨ IsCompact K₂` and every `2`-dimensional complex plane has
complex-homothetic sections, then `∃ z : ℂ, z • K₁ = K₂`. -/
theorem mainsec_compact {n : ℕ} (hn : 3 ≤ n) {K₁ K₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hcmp : IsCompact K₁ ∨ IsCompact K₂)
    (hsec : ∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ Λ = 2 →
      ∃ z : ℂ, z • ((Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₁) =
        (Λ : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) :
    ∃ z : ℂ, z • K₁ = K₂ := by
  have hbdd := hcmp.imp IsCompact.isBounded IsCompact.isBounded
  rcases lemwlg_pos_or_degenerate hn hbdd hsec with ⟨r, hr_pos, hr⟩ | ⟨hK₁_ne, rfl⟩
  · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hsec_circle := circle_sections_of_const_norm hr_pos hr
    have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]; omega
    have hclosed_inter : ∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Module.finrank ℂ L = 1 →
        IsClosed ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ ((r : ℂ) • K₁)) ∧
          IsClosed ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) := by
      intro L hL
      obtain ⟨Λ, hΛ, hLΛ, _⟩ := exists_finrank_eq_two_sup_lines hdim hL hL
      obtain ⟨u, hu⟩ := hsec_circle Λ hΛ
      have huL : (u : ℂ) • ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ ((r : ℂ) • K₁)) =
          (L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂ :=
        smul_inter_line_eq hLΛ u.coe_ne_zero (by simpa [Circle.smul_def] using hu)
      rcases hcmp with hK₁ | hK₂
      · have hL₁ := L.isClosed_of_finiteDimensional.inter (hK₁.isClosed.smul_of_ne_zero hr_ne)
        exact ⟨hL₁, huL ▸ hL₁.smul_of_ne_zero u.coe_ne_zero⟩
      · have hL₂ := L.isClosed_of_finiteDimensional.inter hK₂.isClosed
        have huL_inv : (u : ℂ)⁻¹ • ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ K₂) =
            (L : Set (EuclideanSpace ℂ (Fin n))) ∩ ((r : ℂ) • K₁) := by
          rw [← huL, inv_smul_smul₀ u.coe_ne_zero]
        exact ⟨huL_inv ▸ hL₂.smul_of_ne_zero (inv_ne_zero u.coe_ne_zero), hL₂⟩
    obtain ⟨u, hu⟩ := mainsec_circle_of_isClosed_inter hn hclosed_inter hsec_circle
    refine ⟨(u : ℂ) * (r : ℂ), ?_⟩
    rw [← smul_smul]; simpa [Circle.smul_def] using hu
  · exact ⟨0, Set.zero_smul_set hK₁_ne⟩

end RepairedMain

/-! ### Concrete non-convex witness in `EuclideanSpace ℂ (Fin 3)` -/

section NonconvexWitness

/-- Unit complex rotation `e^{i π / 3}` used to rotate `witnessNonconvex₁`. -/
noncomputable def witnessRot : ℂ := Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)

lemma witnessRot_def : witnessRot = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- `witnessRot` has norm `1`. -/
@[simp]
theorem norm_witnessRot : ‖witnessRot‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 3)

private lemma witnessRot_im : witnessRot.im = Real.sqrt 3 / 2 := by
  rw [witnessRot_def, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Real.sin_pi_div_three]

/-- Non-real complex homothety `3 * e^{i π / 3}`. -/
noncomputable def witnessHomothety : ℂ := (3 : ℂ) * witnessRot

lemma witnessHomothety_def : witnessHomothety = (3 : ℂ) * witnessRot := by
  rfl

private lemma witnessHomothety_ne_zero : witnessHomothety ≠ 0 := fun h ↦ by
  have hnorm := congrArg norm h
  rw [witnessHomothety_def, norm_mul, norm_witnessRot, mul_one, norm_zero] at hnorm
  norm_num at hnorm

/-- Asymmetric non-convex finite set `{e₀, e₁, e₂}` in `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def witnessNonconvex₁ : Set (EuclideanSpace ℂ (Fin 3)) :=
  {witnessBasisVec 0, witnessBasisVec 1, witnessBasisVec 2}

lemma witnessNonconvex₁_def :
    witnessNonconvex₁ = {witnessBasisVec 0, witnessBasisVec 1, witnessBasisVec 2} := by
  rfl

/-- Rotated and scaled asymmetric set `witnessHomothety • witnessNonconvex₁` in
`EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def witnessNonconvex₂ : Set (EuclideanSpace ℂ (Fin 3)) :=
  witnessHomothety • witnessNonconvex₁

lemma witnessNonconvex₂_def : witnessNonconvex₂ = witnessHomothety • witnessNonconvex₁ := by
  rfl

private lemma finite_witnessNonconvex₁ : witnessNonconvex₁.Finite :=
  ((Set.finite_singleton _).insert _).insert _

private lemma finite_witnessNonconvex₂ : witnessNonconvex₂.Finite :=
  finite_witnessNonconvex₁.smul_set

/-- `witnessNonconvex₁` is compact in `EuclideanSpace ℂ (Fin 3)`. -/
theorem isCompact_witnessNonconvex₁ : IsCompact witnessNonconvex₁ :=
  finite_witnessNonconvex₁.isCompact

/-- `witnessNonconvex₂` is compact in `EuclideanSpace ℂ (Fin 3)`. -/
theorem isCompact_witnessNonconvex₂ : IsCompact witnessNonconvex₂ :=
  finite_witnessNonconvex₂.isCompact

/-- `witnessNonconvex₁` is closed in `EuclideanSpace ℂ (Fin 3)`. -/
theorem isClosed_witnessNonconvex₁ : IsClosed witnessNonconvex₁ :=
  finite_witnessNonconvex₁.isClosed

/-- `witnessNonconvex₂` is closed in `EuclideanSpace ℂ (Fin 3)`. -/
theorem isClosed_witnessNonconvex₂ : IsClosed witnessNonconvex₂ :=
  finite_witnessNonconvex₂.isClosed

private lemma midpoint_not_mem_witnessNonconvex₁ :
    (1 / 2 : ℝ) • witnessBasisVec 0 + (1 / 2 : ℝ) • witnessBasisVec 1 ∉ witnessNonconvex₁ := by
  intro hmid
  simp only [witnessNonconvex₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
  rcases hmid with h | h | h <;>
  · have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h; simp at hc

/-- `witnessNonconvex₁` is not real-convex. -/
theorem not_convex_real_witnessNonconvex₁ : ¬ Convex ℝ witnessNonconvex₁ := fun hconv ↦
  midpoint_not_mem_witnessNonconvex₁ (convex_iff_add_mem.mp hconv
    (by simp [witnessNonconvex₁]) (by simp [witnessNonconvex₁])
    (by norm_num) (by norm_num) (by norm_num))

/-- `witnessNonconvex₂` is not real-convex. -/
theorem not_convex_real_witnessNonconvex₂ : ¬ Convex ℝ witnessNonconvex₂ := by
  intro hconv
  have hmid := convex_iff_add_mem.mp hconv
    (Set.smul_mem_smul_set (by simp [witnessNonconvex₁]) :
      witnessHomothety • witnessBasisVec 0 ∈ witnessNonconvex₂)
    (Set.smul_mem_smul_set (by simp [witnessNonconvex₁]) :
      witnessHomothety • witnessBasisVec 1 ∈ witnessNonconvex₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨y, hy, hy_eq⟩ := Set.mem_smul_set.mp (witnessNonconvex₂_def ▸ hmid)
  have hsm : witnessHomothety •
      ((1 / 2 : ℝ) • witnessBasisVec 0 + (1 / 2 : ℝ) • witnessBasisVec 1) =
      witnessHomothety • y := by
    rw [smul_add, smul_comm witnessHomothety (1 / 2 : ℝ),
      smul_comm witnessHomothety (1 / 2 : ℝ)]
    exact hy_eq.symm
  have hsm' : (1 / 2 : ℝ) • witnessBasisVec 0 + (1 / 2 : ℝ) • witnessBasisVec 1 = y := by
    calc (1 / 2 : ℝ) • witnessBasisVec 0 + (1 / 2 : ℝ) • witnessBasisVec 1
        = witnessHomothety⁻¹ • (witnessHomothety •
            ((1 / 2 : ℝ) • witnessBasisVec 0 + (1 / 2 : ℝ) • witnessBasisVec 1)) :=
          (inv_smul_smul₀ witnessHomothety_ne_zero _).symm
      _ = witnessHomothety⁻¹ • (witnessHomothety • y) := congrArg (witnessHomothety⁻¹ • ·) hsm
      _ = y := inv_smul_smul₀ witnessHomothety_ne_zero y
  exact midpoint_not_mem_witnessNonconvex₁ (hsm' ▸ hy)

private lemma witness_coord_zero_eq_one {r : ℂ}
    (h : r • witnessBasisVec 0 ∈ witnessNonconvex₁) : r = 1 := by
  simp only [witnessNonconvex₁, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h0 | h1 | h2
  · have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h0
    simp only [PiLp.smul_apply, smul_eq_mul, witnessBasisVec_apply, ↓reduceIte, mul_one] at hc
    exact hc
  · exfalso; have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) h1; simp at hc
  · exfalso; have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) h2; simp at hc

/-- `witnessNonconvex₁` is not centrally symmetric
(`(-1 : ℂ) • witnessNonconvex₁ ≠ witnessNonconvex₁`). -/
theorem neg_one_smul_witnessNonconvex₁_ne :
    (-1 : ℂ) • witnessNonconvex₁ ≠ witnessNonconvex₁ := by
  intro h
  have hmem : (-1 : ℂ) • witnessBasisVec 0 ∈ witnessNonconvex₁ := by
    rw [← h]; exact Set.smul_mem_smul_set (by simp [witnessNonconvex₁])
  have h1 := witness_coord_zero_eq_one hmem
  norm_num at h1

/-- The unit-circle homothety subgroup of `witnessNonconvex₁` is trivial (`⊥`). -/
theorem homothetySubgroup_witnessNonconvex₁ :
    homothetySubgroup witnessNonconvex₁ = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  rw [mem_homothetySubgroup_iff] at hz
  have hmem : (z : ℂ) • witnessBasisVec 0 ∈ witnessNonconvex₁ := by
    rw [← hz, Circle.smul_def]; exact Set.smul_mem_smul_set (by simp [witnessNonconvex₁])
  exact Circle.ext (witness_coord_zero_eq_one hmem)

/-- No real scalar maps `witnessNonconvex₁` onto `witnessNonconvex₂`. -/
theorem not_exists_real_homothety_witnessNonconvex :
    ∀ r : ℝ, (r : ℂ) • witnessNonconvex₁ ≠ witnessNonconvex₂ := by
  intro r hr
  have hmem : witnessHomothety • witnessBasisVec 0 ∈ (r : ℂ) • witnessNonconvex₁ := by
    rw [hr, witnessNonconvex₂_def]; exact Set.smul_mem_smul_set (by simp [witnessNonconvex₁])
  obtain ⟨y, hy, hy_eq⟩ := Set.mem_smul_set.mp hmem
  simp only [witnessNonconvex₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) hy_eq
    have heq : (r : ℂ) = witnessHomothety := by simpa using hc
    have him := congrArg Complex.im heq
    rw [Complex.ofReal_im, witnessHomothety_def, Complex.mul_im, witnessRot_im] at him
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · have hc0 : (0 : ℂ) = witnessHomothety := by
      simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) hy_eq
    exact witnessHomothety_ne_zero hc0.symm
  · have hc0 : (0 : ℂ) = witnessHomothety := by
      simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) hy_eq
    exact witnessHomothety_ne_zero hc0.symm

/-- Concrete non-convex witness in `EuclideanSpace ℂ (Fin 3)`: `witnessNonconvex₁` and
`witnessNonconvex₂` are compact (hence closed and bounded), non-convex, not invariant under `-1`,
and not real-homothetic, yet satisfy every hypothesis of `mainsec` and `mainsec_compact` with
global homothety `witnessHomothety`. -/
theorem witnessNonconvex_satisfies_mainsec :
    IsClosed witnessNonconvex₁ ∧ IsClosed witnessNonconvex₂ ∧
      IsCompact witnessNonconvex₁ ∧ IsCompact witnessNonconvex₂ ∧
      (Bornology.IsBounded witnessNonconvex₁ ∨ Bornology.IsBounded witnessNonconvex₂) ∧
      ¬ Convex ℝ witnessNonconvex₁ ∧ ¬ Convex ℝ witnessNonconvex₂ ∧
      (-1 : ℂ) • witnessNonconvex₁ ≠ witnessNonconvex₁ ∧
      homothetySubgroup witnessNonconvex₁ = ⊥ ∧
      (∀ r : ℝ, (r : ℂ) • witnessNonconvex₁ ≠ witnessNonconvex₂) ∧
      (∀ Λ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)), Module.finrank ℂ Λ = 2 →
        ∃ z : ℂ, z • ((Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ witnessNonconvex₁) =
          (Λ : Set (EuclideanSpace ℂ (Fin 3))) ∩ witnessNonconvex₂) ∧
      witnessHomothety • witnessNonconvex₁ = witnessNonconvex₂ := by
  refine ⟨isClosed_witnessNonconvex₁, isClosed_witnessNonconvex₂,
    isCompact_witnessNonconvex₁, isCompact_witnessNonconvex₂,
    Or.inl isCompact_witnessNonconvex₁.isBounded,
    not_convex_real_witnessNonconvex₁, not_convex_real_witnessNonconvex₂,
    neg_one_smul_witnessNonconvex₁_ne, homothetySubgroup_witnessNonconvex₁,
    not_exists_real_homothety_witnessNonconvex, fun Λ _ ↦ ⟨witnessHomothety, ?_⟩, rfl⟩
  rw [Set.smul_set_inter₀ witnessHomothety_ne_zero,
    smul_submodule_eq Λ witnessHomothety_ne_zero, witnessNonconvex₂_def]

end NonconvexWitness

end Papers.arxiv_2310_06206
