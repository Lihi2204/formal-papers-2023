module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Norkin, Alois Pichler, Anton
   Kozyriev, "Constrained Global Optimization by Smoothing", arXiv:2308.08422,
   https://arxiv.org/abs/2308.08422. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Largest Small Polygon Optimization Example

Section 6, Example 1 ("Largest Small Polygon") of Norkin, Pichler, and Kozyriev
(`arXiv:2308.08422`), under standard Lean axioms: `polygonOptimalValue_three` ($\sqrt{3}/4$),
`polygonOptimalValue_four` ($1/2$), isodiametric bound `polygonArea_le_pi_div_four`, limit
`tendsto_polygonOptimalValue` ($\pi/4$), literal penalties `polygonPenaltyF1`–`polygonPenaltyF3`
with `not_bddAbove_polygonPenaltyF3` (Source Erratum #4), and `polygonPenaltyF3Repaired`.
-/

public section
namespace Papers.arxiv_2308_08422
open Set Filter MeasureTheory Metric EuclideanGeometry
open scoped Topology EuclideanGeometry

/-! ### Constrained Polar Formulation and Vertex Geometry -/
section Formulation

/-- Polar-incremental coordinates `(r, φ)` for an `n`-vertex polygon. -/
@[ext] structure PolygonCoords (n : ℕ) where
  /-- Radial distances from the origin. -/
  r : Fin n → ℝ
  /-- Incremental angles at each vertex. -/
  φ : Fin n → ℝ

/-- Cumulative polar angle `θ i = ∑ k ≤ i, φ k`. -/
def polygonTheta {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) : ℝ := ∑ k : Fin n, if k ≤ i then φ k else 0
/-- Definitional unfolding of `polygonTheta`. -/
theorem polygonTheta_def {n : ℕ} (φ : Fin n → ℝ) :
    polygonTheta φ = fun i ↦ ∑ k : Fin n, if k ≤ i then φ k else 0 := by rfl
/-- Pointwise evaluation formula for `polygonTheta`. -/
@[simp] theorem polygonTheta_apply {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) :
    polygonTheta φ i = ∑ k : Fin n, if k ≤ i then φ k else 0 := by rfl

/-- Polar area `f(r, φ) = (1 / 2) ∑_{i=0}^{n-2} r_{i+1} r_i sin φ_{i+1}`. -/
noncomputable def polygonArea {n : ℕ} (p : PolygonCoords n) : ℝ := (1 / 2) * ∑ i : Fin (n - 1),
  p.r ⟨i.1 + 1, by omega⟩ * p.r ⟨i.1, by omega⟩ * Real.sin (p.φ ⟨i.1 + 1, by omega⟩)
/-- Definitional unfolding of `polygonArea`. -/
theorem polygonArea_def (n : ℕ) : (polygonArea : PolygonCoords n → ℝ) = fun p ↦ (1 / 2) *
    ∑ i : Fin (n - 1), p.r ⟨i.1 + 1, by omega⟩ * p.r ⟨i.1, by omega⟩ *
      Real.sin (p.φ ⟨i.1 + 1, by omega⟩) := by rfl
/-- Pointwise evaluation formula for `polygonArea`. -/
@[simp] theorem polygonArea_apply {n : ℕ} (p : PolygonCoords n) : polygonArea p = (1 / 2) *
    ∑ i : Fin (n - 1), p.r ⟨i.1 + 1, by omega⟩ * p.r ⟨i.1, by omega⟩ *
      Real.sin (p.φ ⟨i.1 + 1, by omega⟩) := by rfl

/-- Squared Euclidean diagonal `r_i^2 + r_j^2 - 2 r_i r_j cos (∑_{k ∈ (i, j]} φ_k)`. -/
noncomputable def polygonDiagSq {n : ℕ} (p : PolygonCoords n) (i j : Fin n) : ℝ :=
  (p.r i) ^ 2 + (p.r j) ^ 2 - 2 * p.r i * p.r j * Real.cos (∑ k ∈ Finset.Ioc i j, p.φ k)
/-- Definitional unfolding of `polygonDiagSq`. -/
theorem polygonDiagSq_def (n : ℕ) :
    (polygonDiagSq : PolygonCoords n → Fin n → Fin n → ℝ) = fun p i j ↦ (p.r i) ^ 2 +
      (p.r j) ^ 2 - 2 * p.r i * p.r j * Real.cos (∑ k ∈ Finset.Ioc i j, p.φ k) := by rfl
/-- Pointwise evaluation formula for `polygonDiagSq`. -/
@[simp] theorem polygonDiagSq_apply {n : ℕ} (p : PolygonCoords n) (i j : Fin n) :
    polygonDiagSq p i j = (p.r i) ^ 2 + (p.r j) ^ 2 -
      2 * p.r i * p.r j * Real.cos (∑ k ∈ Finset.Ioc i j, p.φ k) := by rfl

/-- Feasibility predicate for the Largest Small Polygon problem of order `n`. -/
def IsFeasiblePolygon {n : ℕ} (p : PolygonCoords n) : Prop :=
  (∀ i j : Fin n, i < j → Real.sqrt (polygonDiagSq p i j) ≤ 1) ∧
  (∑ i : Fin n, p.φ i ≤ Real.pi) ∧ (∀ i : Fin n, 0 ≤ p.r i) ∧
  (∀ i : Fin n, 0 ≤ p.φ i ∧ p.φ i ≤ 2 * Real.pi / n) ∧
  (∀ h0 : 0 < n, p.r ⟨0, h0⟩ = 0 ∧ p.φ ⟨0, h0⟩ = 0)
/-- Definitional unfolding of `IsFeasiblePolygon`. -/
theorem isFeasiblePolygon_def (n : ℕ) : (IsFeasiblePolygon : PolygonCoords n → Prop) = fun p ↦
    (∀ i j : Fin n, i < j → Real.sqrt (polygonDiagSq p i j) ≤ 1) ∧
    (∑ i : Fin n, p.φ i ≤ Real.pi) ∧ (∀ i : Fin n, 0 ≤ p.r i) ∧
    (∀ i : Fin n, 0 ≤ p.φ i ∧ p.φ i ≤ 2 * Real.pi / n) ∧
    (∀ h0 : 0 < n, p.r ⟨0, h0⟩ = 0 ∧ p.φ ⟨0, h0⟩ = 0) := by rfl
/-- Characterization of `IsFeasiblePolygon`. -/
@[simp] theorem isFeasiblePolygon_iff {n : ℕ} (p : PolygonCoords n) : IsFeasiblePolygon p ↔
    (∀ i j : Fin n, i < j → Real.sqrt (polygonDiagSq p i j) ≤ 1) ∧
    (∑ i : Fin n, p.φ i ≤ Real.pi) ∧ (∀ i : Fin n, 0 ≤ p.r i) ∧
    (∀ i : Fin n, 0 ≤ p.φ i ∧ p.φ i ≤ 2 * Real.pi / n) ∧
    (∀ h0 : 0 < n, p.r ⟨0, h0⟩ = 0 ∧ p.φ ⟨0, h0⟩ = 0) := by rfl

/-- Optimal area `f_n^*` of the Largest Small Polygon problem on `n` vertices. -/
noncomputable def polygonOptimalValue (n : ℕ) : ℝ :=
  sSup { a | ∃ p : PolygonCoords n, IsFeasiblePolygon p ∧ polygonArea p = a }
/-- Definitional unfolding of `polygonOptimalValue`. -/
theorem polygonOptimalValue_def : polygonOptimalValue = fun n ↦
    sSup { a | ∃ p : PolygonCoords n, IsFeasiblePolygon p ∧ polygonArea p = a } := by rfl
/-- Pointwise evaluation formula for `polygonOptimalValue`. -/
@[simp] theorem polygonOptimalValue_apply (n : ℕ) : polygonOptimalValue n =
    sSup { a | ∃ p : PolygonCoords n, IsFeasiblePolygon p ∧ polygonArea p = a } := by rfl

/-- Planar Cartesian vertex `(r i cos (θ i), r i sin (θ i))` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polygonVertex {n : ℕ} (p : PolygonCoords n) (i : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.r i * Real.cos (polygonTheta p.φ i), p.r i * Real.sin (polygonTheta p.φ i)]
/-- Definitional unfolding of `polygonVertex`. -/
theorem polygonVertex_def {n : ℕ} (p : PolygonCoords n) : polygonVertex p = fun i ↦ WithLp.toLp 2
    ![p.r i * Real.cos (polygonTheta p.φ i), p.r i * Real.sin (polygonTheta p.φ i)] := by rfl
/-- Pointwise evaluation formula for `polygonVertex`. -/
@[simp] theorem polygonVertex_apply {n : ℕ} (p : PolygonCoords n) (i : Fin n) :
    polygonVertex p i = WithLp.toLp 2
      ![p.r i * Real.cos (polygonTheta p.φ i), p.r i * Real.sin (polygonTheta p.φ i)] := by rfl

/-- The degenerate zero coordinate tuple is feasible. -/
theorem isFeasiblePolygon_zero (n : ℕ) : IsFeasiblePolygon (⟨0, 0⟩ : PolygonCoords n) := by
  refine ⟨fun _ _ _ ↦ ?_, ?_, fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, by positivity⟩,
    fun _ ↦ ⟨rfl, rfl⟩⟩ <;> simp [polygonDiagSq, Real.pi_pos.le]

private lemma polygonTheta_eq_sum_Iic {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) :
    polygonTheta φ i = ∑ k ∈ Finset.Iic i, φ k := by
  rw [polygonTheta_apply, ← Finset.sum_filter]; congr 1; ext k; simp [Finset.mem_Iic]

private lemma polygonTheta_sub_eq_sum_Ioc {n : ℕ} (φ : Fin n → ℝ) {i j : Fin n} (hij : i ≤ j) :
    polygonTheta φ j - polygonTheta φ i = ∑ k ∈ Finset.Ioc i j, φ k := by
  have hs : Finset.Iic j \ Finset.Iic i = Finset.Ioc i j := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Ioc]; omega
  rw [polygonTheta_eq_sum_Iic, polygonTheta_eq_sum_Iic,
    ← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hij), hs, add_sub_cancel_right]

private lemma polygonTheta_mono {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ k, 0 ≤ φ k) :
    Monotone (polygonTheta φ) := fun _ _ hij ↦ by
  rw [← sub_nonneg, polygonTheta_sub_eq_sum_Ioc φ hij]; exact Finset.sum_nonneg fun k _ ↦ hφ k

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by rw [dist_eq_norm, norm_sq_fin_two]; rfl

/-- For `i ≤ j`, `dist (polygonVertex p i) (polygonVertex p j) ^ 2 = polygonDiagSq p i j`. -/
theorem dist_polygonVertex_sq_eq {n : ℕ} (p : PolygonCoords n) {i j : Fin n} (hij : i ≤ j) :
    dist (polygonVertex p i) (polygonVertex p j) ^ 2 = polygonDiagSq p i j := by
  rw [dist_sq_fin_two, polygonVertex_apply, polygonVertex_apply, polygonDiagSq_apply,
    ← polygonTheta_sub_eq_sum_Ioc p.φ hij, Real.cos_sub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (p.r i) ^ 2 * Real.cos_sq_add_sin_sq (polygonTheta p.φ i) +
    (p.r j) ^ 2 * Real.cos_sq_add_sin_sq (polygonTheta p.φ j)

private lemma polygonDiagSq_le_one_of_feasible {n : ℕ} {p : PolygonCoords n}
    (hp : IsFeasiblePolygon p) {i j : Fin n} (hij : i < j) : polygonDiagSq p i j ≤ 1 := by
  have h := (Real.sqrt_le_iff.mp (hp.1 i j hij)).2; rwa [one_pow] at h

/-- Every feasible polygon has vertex-set diameter at most `1`. -/
theorem diam_range_polygonVertex_le_one {n : ℕ} {p : PolygonCoords n} (hp : IsFeasiblePolygon p) :
    Metric.diam (Set.range (polygonVertex p)) ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
  have hlt : ∀ {a b : Fin n}, a < b → dist (polygonVertex p a) (polygonVertex p b) ≤ 1 := by
    intro a b hab
    have hsq := (dist_polygonVertex_sq_eq p hab.le).trans_le
      (polygonDiagSq_le_one_of_feasible hp hab)
    nlinarith [dist_nonneg (x := polygonVertex p a) (y := polygonVertex p b)]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; rcases lt_trichotomy i j with hij | rfl | hji
  exacts [hlt hij, by simp, by rw [dist_comm]; exact hlt hji]

private lemma areaForm_polygonVertex_eq {n : ℕ} (p : PolygonCoords n) (i : Fin (n - 1)) :
    stdPlaneOrientation.areaForm
        (polygonVertex p ⟨i.1, by omega⟩) (polygonVertex p ⟨i.1 + 1, by omega⟩) =
      p.r ⟨i.1 + 1, by omega⟩ * p.r ⟨i.1, by omega⟩ * Real.sin (p.φ ⟨i.1 + 1, by omega⟩) := by
  let i₀ : Fin n := ⟨i.1, by omega⟩; let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
  have hIoc : Finset.Ioc i₀ i₁ = {i₁} := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def, Fin.le_def,
      i₀, i₁]; omega
  rw [stdPlaneOrientation_areaForm_apply, polygonVertex_apply, polygonVertex_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← show polygonTheta p.φ i₁ - polygonTheta p.φ i₀ = p.φ i₁ by
    rw [polygonTheta_sub_eq_sum_Ioc p.φ (Fin.mk_le_mk.mpr (Nat.le_succ i.1)), hIoc,
      Finset.sum_singleton], Real.sin_sub]; ring

end Formulation

/-! ### Exact Optimal Values for `n = 3` and `n = 4` -/
section ExactSmallN

/-- Exact optimal area for `n = 3`: `f_3^* = √3 / 4`. -/
theorem polygonOptimalValue_three : polygonOptimalValue 3 = Real.sqrt 3 / 4 := by
  let p₃ : PolygonCoords 3 := ⟨![0, 1, 1], ![0, Real.pi / 3, Real.pi / 3]⟩
  have hp₃ : IsFeasiblePolygon p₃ := by
    refine ⟨fun i j hij ↦ Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩, ?_, fun i ↦ ?_,
      fun i ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
    · fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij
      all_goals try exact absurd hij (by decide)
      · change polygonDiagSq p₃ 0 1 ≤ 1 ^ 2; simp [polygonDiagSq_apply, p₃]
      · change polygonDiagSq p₃ 0 2 ≤ 1 ^ 2; simp [polygonDiagSq_apply, p₃]
      · change polygonDiagSq p₃ 1 2 ≤ 1 ^ 2
        rw [polygonDiagSq_apply, show Finset.Ioc (1 : Fin 3) 2 = {2} by decide,
          Finset.sum_singleton]; dsimp [p₃]; rw [Real.cos_pi_div_three]; norm_num
    · simp [p₃, Fin.sum_univ_three]; linarith [Real.pi_pos]
    · fin_cases i <;> norm_num [p₃]
    · fin_cases i <;> dsimp [p₃] <;> constructor <;> linarith [Real.pi_pos]
  have ha₃ : polygonArea p₃ = Real.sqrt 3 / 4 := by
    rw [polygonArea_apply, Fin.sum_univ_two]; simp [p₃, Real.sin_pi_div_three]; ring
  have hub : ∀ p : PolygonCoords 3, IsFeasiblePolygon p → polygonArea p ≤ Real.sqrt 3 / 4 := by
    intro p hp; have hr0 : p.r 0 = 0 := (hp.2.2.2.2 (by omega)).1
    have hr_le : ∀ j : Fin 3, (0 : Fin 3) < j → p.r j ≤ 1 := fun j hj ↦ by
      have h := polygonDiagSq_le_one_of_feasible hp hj; rw [polygonDiagSq_apply, hr0] at h
      nlinarith [hp.2.2.1 j]
    have h12 : 2 * p.r 1 * p.r 2 * (1 - Real.cos (p.φ 2)) ≤ 1 := by
      have h := polygonDiagSq_le_one_of_feasible hp (i := 1) (j := 2) (by decide)
      rw [polygonDiagSq_apply, show Finset.Ioc (1 : Fin 3) 2 = {2} by decide,
        Finset.sum_singleton] at h; nlinarith [sq_nonneg (p.r 1 - p.r 2)]
    have hφ2 := hp.2.2.2.1 2
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hφ2.1 (by linarith [Real.pi_pos, hφ2.2])
    have harea : polygonArea p = (1 / 2) * p.r 2 * p.r 1 * Real.sin (p.φ 2) := by
      rw [polygonArea_apply, Fin.sum_univ_two]
      change (1 / 2) * (p.r 1 * p.r 0 * Real.sin (p.φ 1) + p.r 2 * p.r 1 * Real.sin (p.φ 2)) = _
      rw [hr0]; ring
    rw [harea]; rcases le_total (p.φ 2) (Real.pi / 3) with hle | hge
    · have hsin : Real.sin (p.φ 2) ≤ Real.sqrt 3 / 2 := Real.sin_pi_div_three ▸
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hφ2.1])
          (by linarith [Real.pi_pos]) hle
      have hprod : p.r 2 * p.r 1 ≤ 1 := by
        nlinarith [hp.2.2.1 1, hp.2.2.1 2, hr_le 1 (by decide), hr_le 2 (by decide)]
      nlinarith [Real.sqrt_nonneg 3]
    · have hcos : Real.cos (p.φ 2) ≤ 1 / 2 := Real.cos_pi_div_three ▸
        Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨hφ2.1, by linarith [Real.pi_pos, hφ2.2]⟩ hge
      have hsq : Real.sin (p.φ 2) ^ 2 ≤ (Real.sqrt 3 * (1 - Real.cos (p.φ 2))) ^ 2 := by
        rw [show Real.sin (p.φ 2) ^ 2 = (1 - Real.cos (p.φ 2)) * (1 + Real.cos (p.φ 2)) by
            linarith [Real.sin_sq_add_cos_sq (p.φ 2)],
          mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
      have hsin : Real.sin (p.φ 2) ≤ Real.sqrt 3 * (1 - Real.cos (p.φ 2)) := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr (Real.cos_le_one (p.φ 2)))]
      nlinarith [Real.sqrt_nonneg 3,
        mul_le_mul_of_nonneg_left hsin (mul_nonneg (hp.2.2.1 2) (hp.2.2.1 1))]
  rw [polygonOptimalValue_apply]
  refine le_antisymm (csSup_le ⟨_, p₃, hp₃, ha₃⟩ ?_)
    (le_csSup ⟨Real.sqrt 3 / 4, ?_⟩ ⟨p₃, hp₃, ha₃⟩)
  all_goals rintro _ ⟨p, hp, rfl⟩; exact hub p hp

/-- Exact optimal area for `n = 4`: `f_4^* = 1 / 2`. -/
theorem polygonOptimalValue_four : polygonOptimalValue 4 = 1 / 2 := by
  let p₄ : PolygonCoords 4 :=
    ⟨![0, 1 / Real.sqrt 2, 1, 1 / Real.sqrt 2], ![0, 0, Real.pi / 4, Real.pi / 4]⟩
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hmul2 : 2 * (1 / Real.sqrt 2) * (Real.sqrt 2 / 2) = 1 := by field_simp
  have hp₄ : IsFeasiblePolygon p₄ := by
    refine ⟨fun i j hij ↦ Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩, ?_, fun i ↦ ?_,
      fun i ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
    · fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij
      all_goals try exact absurd hij (by decide)
      · change polygonDiagSq p₄ 0 1 ≤ 1 ^ 2; rw [polygonDiagSq_apply]; dsimp [p₄]; linarith [hsq2]
      · change polygonDiagSq p₄ 0 2 ≤ 1 ^ 2; rw [polygonDiagSq_apply]; dsimp [p₄]; norm_num
      · change polygonDiagSq p₄ 0 3 ≤ 1 ^ 2; rw [polygonDiagSq_apply]; dsimp [p₄]; linarith [hsq2]
      · change polygonDiagSq p₄ 1 2 ≤ 1 ^ 2
        rw [polygonDiagSq_apply, show Finset.Ioc (1 : Fin 4) 2 = {2} by decide,
          Finset.sum_singleton]; dsimp [p₄]; rw [Real.cos_pi_div_four, hsq2, mul_one]; linarith
      · change polygonDiagSq p₄ 1 3 ≤ 1 ^ 2
        rw [polygonDiagSq_apply, show Finset.Ioc (1 : Fin 4) 3 = {2, 3} by decide,
          Finset.sum_pair (by decide)]; dsimp [p₄]
        rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two, hsq2]
        norm_num
      · change polygonDiagSq p₄ 2 3 ≤ 1 ^ 2
        rw [polygonDiagSq_apply, show Finset.Ioc (2 : Fin 4) 3 = {3} by decide,
          Finset.sum_singleton]; dsimp [p₄]; rw [Real.cos_pi_div_four, hsq2, mul_one, mul_assoc]
        linarith
    · simp [p₄, Fin.sum_univ_four]; linarith [Real.pi_pos]
    · fin_cases i <;> dsimp [p₄] <;> positivity
    · fin_cases i <;> dsimp [p₄] <;> constructor <;> linarith [Real.pi_pos]
  have ha₄ : polygonArea p₄ = 1 / 2 := by
    rw [polygonArea_apply, Fin.sum_univ_three]; dsimp [p₄]; rw [Real.sin_pi_div_four]; field_simp
    ring
  have hub : ∀ p : PolygonCoords 4, IsFeasiblePolygon p → polygonArea p ≤ 1 / 2 := by
    intro p hp; have hr0 : p.r 0 = 0 := (hp.2.2.2.2 (by omega)).1; let v := polygonVertex p
    have hv0 : v 0 = 0 := by ext k; fin_cases k <;> simp [v, hr0]
    have h2 : stdPlaneOrientation.areaForm (v 1) (v 2) = p.r 2 * p.r 1 * Real.sin (p.φ 2) :=
      areaForm_polygonVertex_eq p 1
    have h3 : stdPlaneOrientation.areaForm (v 2) (v 3) = p.r 3 * p.r 2 * Real.sin (p.φ 3) :=
      areaForm_polygonVertex_eq p 2
    have harea : polygonArea p =
        (1 / 2) * ((v 1 0 - v 3 0) * v 2 1 - (v 1 1 - v 3 1) * v 2 0) := by
      rw [polygonArea_apply, Fin.sum_univ_three]
      change (1 / 2) * (p.r 1 * p.r 0 * Real.sin (p.φ 1) + p.r 2 * p.r 1 * Real.sin (p.φ 2) +
        p.r 3 * p.r 2 * Real.sin (p.φ 3)) = _
      rw [hr0, mul_zero, zero_mul, zero_add, ← h2, ← h3,
        stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply]; ring
    have hd13 : (v 1 0 - v 3 0) ^ 2 + (v 1 1 - v 3 1) ^ 2 ≤ 1 := by
      rw [← dist_sq_fin_two, dist_polygonVertex_sq_eq p (by decide)]
      exact polygonDiagSq_le_one_of_feasible hp (by decide)
    have hd02 : v 2 0 ^ 2 + v 2 1 ^ 2 ≤ 1 := by
      have h := (dist_polygonVertex_sq_eq p (i := 0) (j := 2) (by decide)).trans_le
        (polygonDiagSq_le_one_of_feasible hp (by decide))
      rw [dist_sq_fin_two] at h; change (v 0 0 - v 2 0) ^ 2 + (v 0 1 - v 2 1) ^ 2 ≤ 1 at h
      simpa [hv0] using h
    rw [harea]
    nlinarith [sq_nonneg ((v 1 0 - v 3 0) * v 2 0 + (v 1 1 - v 3 1) * v 2 1),
      show ((v 1 0 - v 3 0) * v 2 1 - (v 1 1 - v 3 1) * v 2 0) ^ 2 +
          ((v 1 0 - v 3 0) * v 2 0 + (v 1 1 - v 3 1) * v 2 1) ^ 2 =
          ((v 1 0 - v 3 0) ^ 2 + (v 1 1 - v 3 1) ^ 2) * (v 2 0 ^ 2 + v 2 1 ^ 2) by ring]
  rw [polygonOptimalValue_apply]
  refine le_antisymm (csSup_le ⟨_, p₄, hp₄, ha₄⟩ ?_) (le_csSup ⟨1 / 2, ?_⟩ ⟨p₄, hp₄, ha₄⟩)
  all_goals rintro _ ⟨p, hp, rfl⟩; exact hub p hp

end ExactSmallN

/-! ### General Area Upper Bound via Disjoint Triangles and the Isodiametric Inequality -/
section IsodiametricUpperBound

private lemma pos_of_sin_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi)
    (hsin : 0 < Real.sin t) : 0 < t := by
  by_contra hle; push Not at hle
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith [ht.1])
  rw [Real.sin_neg] at h; linarith

private lemma linear_pos_on_interior {K : Set (EuclideanSpace ℝ (Fin 2))}
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (hK : K ⊆ {y | 0 ≤ L y})
    {v x : EuclideanSpace ℝ (Fin 2)} (hv : 0 < L v) (hx : x ∈ interior K) : 0 < L x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let t := ε / (2 * (‖v‖ + 1)); have ht : 0 < t := by positivity
  have hlt : t * ‖v‖ < ε := calc
    t * ‖v‖ = (ε / 2) * (‖v‖ / (‖v‖ + 1)) := by dsimp [t]; field_simp
    _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
        (half_pos hε)
    _ < ε := by linarith
  have hle : 0 ≤ L (x - t • v) := hK (hball.trans interior_subset (by
    rwa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]))
  rw [map_sub, map_smul, smul_eq_mul] at hle; nlinarith

private lemma openTriangle_angle_mem_Ioo {n : ℕ} {p : PolygonCoords n} (hp : IsFeasiblePolygon p)
    {i : Fin (n - 1)} (hr0 : 0 < p.r ⟨i.1, by omega⟩) (hr1 : 0 < p.r ⟨i.1 + 1, by omega⟩)
    (hsin : 0 < Real.sin (p.φ ⟨i.1 + 1, by omega⟩)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (convexHull ℝ (Set.range
      ![0, polygonVertex p ⟨i.1, by omega⟩, polygonVertex p ⟨i.1 + 1, by omega⟩]))) :
    Real.arccos (x 0 / ‖x‖) ∈
      Set.Ioo (polygonTheta p.φ ⟨i.1, by omega⟩) (polygonTheta p.φ ⟨i.1 + 1, by omega⟩) := by
  let i₀ : Fin n := ⟨i.1, by omega⟩; let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
  let v₀ := polygonVertex p i₀; let v₁ := polygonVertex p i₁
  have hφ_nn : ∀ k, 0 ≤ p.φ k := fun k ↦ (hp.2.2.2.1 k).1
  have hθ_nn : ∀ k, 0 ≤ polygonTheta p.φ k := fun k ↦ by
    rw [polygonTheta_eq_sum_Iic]; exact Finset.sum_nonneg fun m _ ↦ hφ_nn m
  have hθ₁_le : polygonTheta p.φ i₁ ≤ Real.pi := by
    rw [polygonTheta_eq_sum_Iic]; exact (Finset.sum_le_univ_sum_of_nonneg hφ_nn).trans hp.2.1
  have hθ₀_le : polygonTheta p.φ i₀ ≤ Real.pi :=
    (polygonTheta_mono hφ_nn (Fin.mk_le_mk.mpr (Nat.le_succ i.1))).trans hθ₁_le
  have harea01 : 0 < stdPlaneOrientation.areaForm v₀ v₁ := by
    rw [areaForm_polygonVertex_eq p i]; exact mul_pos (mul_pos hr1 hr0) hsin
  have hK_sub : ∀ (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ), 0 ≤ L v₀ → 0 ≤ L v₁ →
      convexHull ℝ (Set.range ![0, v₀, v₁]) ⊆ {y | 0 ≤ L y} := fun L hv₀ hv₁ ↦
    convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k; exacts [by simp, hv₀, hv₁])
      fun u hu v hv a b ha hb _ ↦ by
        change 0 ≤ L (a • u + b • v); rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  have hf₁ : 0 < stdPlaneOrientation.areaForm v₀ x := linear_pos_on_interior
    (stdPlaneOrientation.areaForm v₀) (hK_sub _ (by simp) harea01.le) harea01 hx
  have hf₂ : 0 < stdPlaneOrientation.areaForm x v₁ := linear_pos_on_interior
    (stdPlaneOrientation.areaForm.flip v₁) (hK_sub _ harea01.le (by simp)) harea01 hx
  have hx1_pos : 0 < x 1 := by
    have hcr : stdPlaneOrientation.areaForm v₀ v₁ * x 1 =
        stdPlaneOrientation.areaForm x v₁ * v₀ 1 + stdPlaneOrientation.areaForm v₀ x * v₁ 1 := by
      simp only [stdPlaneOrientation_areaForm_apply]; ring
    have hy0 : 0 ≤ v₀ 1 := mul_nonneg (hp.2.2.1 i₀)
      (Real.sin_nonneg_of_nonneg_of_le_pi (hθ_nn i₀) hθ₀_le)
    have hy1 : 0 ≤ v₁ 1 := mul_nonneg (hp.2.2.1 i₁)
      (Real.sin_nonneg_of_nonneg_of_le_pi (hθ_nn i₁) hθ₁_le)
    have hrhs : 0 < stdPlaneOrientation.areaForm x v₁ * v₀ 1 +
        stdPlaneOrientation.areaForm v₀ x * v₁ 1 := by
      rcases eq_or_lt_of_le hy0 with h0 | h0pos
      · rcases eq_or_lt_of_le hy1 with h1 | h1pos
        · exfalso; rw [stdPlaneOrientation_areaForm_apply, ← h0, ← h1] at harea01; linarith
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hf₂.le hy0) (mul_pos hf₁ h1pos)
      · exact add_pos_of_pos_of_nonneg (mul_pos hf₂ h0pos) (mul_nonneg hf₁.le hy1)
    exact pos_of_mul_pos_right (hrhs.trans_eq hcr.symm) harea01.le
  have hnorm_pos : 0 < ‖x‖ := by have hsq := norm_sq_fin_two x; nlinarith [norm_nonneg x]
  have hx0_le : |x 0 / ‖x‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnorm_pos, div_le_one hnorm_pos]
    have hsq := norm_sq_fin_two x; nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
  let α := Real.arccos (x 0 / ‖x‖)
  have hcosα := Real.cos_arccos (neg_le_of_abs_le hx0_le) (le_of_abs_le hx0_le)
  have hsinα : Real.sin α = x 1 / ‖x‖ := by
    rw [Real.sin_arccos, show 1 - (x 0 / ‖x‖) ^ 2 = (x 1 / ‖x‖) ^ 2 by
      have hsq := norm_sq_fin_two x; field_simp; linarith,
      Real.sqrt_sq (div_nonneg hx1_pos.le hnorm_pos.le)]
  have hx_eq : x 0 = ‖x‖ * Real.cos α ∧ x 1 = ‖x‖ * Real.sin α :=
    ⟨by rw [hcosα]; field_simp, by rw [hsinα]; field_simp⟩
  have hsin_ne : Real.sin α ≠ 0 := by rw [hsinα]; exact (div_pos hx1_pos hnorm_pos).ne'
  have hα_pos : 0 < α :=
    (Real.arccos_nonneg _).lt_of_ne' fun h0 ↦ hsin_ne (by dsimp [α]; rw [h0, Real.sin_zero])
  have hα_lt_pi : α < Real.pi :=
    (Real.arccos_le_pi _).lt_of_ne fun hpi ↦ hsin_ne (by dsimp [α]; rw [hpi, Real.sin_pi])
  have hcross : ∀ k, stdPlaneOrientation.areaForm (polygonVertex p k) x =
      p.r k * ‖x‖ * Real.sin (α - polygonTheta p.φ k) := fun k ↦ by
    rw [stdPlaneOrientation_areaForm_apply]
    simp only [polygonVertex_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hx_eq.1, hx_eq.2,
      Real.sin_sub]; ring
  rw [hcross i₀] at hf₁
  rw [← neg_neg (stdPlaneOrientation.areaForm x v₁), ← stdPlaneOrientation.areaForm_swap v₁ x,
    hcross i₁, neg_mul_eq_mul_neg, ← Real.sin_neg, neg_sub] at hf₂
  have h1 := pos_of_sin_pos_of_mem_Ioo ⟨by linarith [hθ₀_le], by linarith [hθ_nn i₀]⟩
    (pos_of_mul_pos_right hf₁ (mul_pos hr0 hnorm_pos).le)
  have h2 := pos_of_sin_pos_of_mem_Ioo ⟨by linarith [hθ_nn i₁], by linarith [hθ₁_le]⟩
    (pos_of_mul_pos_right hf₂ (mul_pos hr1 hnorm_pos).le)
  exact ⟨by linarith, by linarith⟩

/-- Isodiametric area upper bound: every feasible polygon satisfies `polygonArea p ≤ π / 4`. -/
theorem polygonArea_le_pi_div_four {n : ℕ} {p : PolygonCoords n} (hp : IsFeasiblePolygon p) :
    polygonArea p ≤ Real.pi / 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [polygonArea_apply, Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i, mul_zero]; positivity
  let v := polygonVertex p; let S := convexHull ℝ (Set.range v)
  have hS_bdd : Bornology.IsBounded S := isBounded_convexHull.mpr (Set.finite_range v).isBounded
  have hS_diam : Metric.diam S ≤ 1 := by
    simpa only [S, convexHull_diam] using diam_range_polygonVertex_le_one hp
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range v :=
    ⟨⟨0, hn⟩, by ext k; fin_cases k <;> simp [v, (hp.2.2.2.2 hn).1]⟩
  let active : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦
    0 < p.r ⟨i.1, by omega⟩ ∧ 0 < p.r ⟨i.1 + 1, by omega⟩ ∧
      0 < Real.sin (p.φ ⟨i.1 + 1, by omega⟩)
  let U : Fin (n - 1) → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    interior (convexHull ℝ (Set.range ![0, v ⟨i.1, by omega⟩, v ⟨i.1 + 1, by omega⟩]))
  have hU_area : ∀ i ∈ active, volume.real (U i) = (1 / 2) * p.r ⟨i.1 + 1, by omega⟩ *
      p.r ⟨i.1, by omega⟩ * Real.sin (p.φ ⟨i.1 + 1, by omega⟩) := fun i hi ↦ by
    have hi' := (Finset.mem_filter.mp hi).2
    let tri : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![0, v ⟨i.1, by omega⟩, v ⟨i.1 + 1, by omega⟩], by
        rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
        simp only [vsub_eq_sub, sub_zero]
        change stdPlaneOrientation.areaForm (polygonVertex p ⟨i.1, by omega⟩)
          (polygonVertex p ⟨i.1 + 1, by omega⟩) ≠ 0
        rw [areaForm_polygonVertex_eq]; exact (mul_pos (mul_pos hi'.2.1 hi'.1) hi'.2.2).ne'⟩
    have hvol := tri.measureReal_interior_convexHull_eq_abs_signedArea
    change volume.real (U i) = |tri.toPolygon.signedArea stdPlaneOrientation| at hvol
    rw [hvol, Polygon.signedArea_three]
    change |(2⁻¹ : ℝ) * stdPlaneOrientation.areaForm
      (polygonVertex p ⟨i.1, by omega⟩ -ᵥ 0) (polygonVertex p ⟨i.1 + 1, by omega⟩ -ᵥ 0)| = _
    simp only [vsub_eq_sub, sub_zero, areaForm_polygonVertex_eq]
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (mul_pos (mul_pos hi'.2.1 hi'.1) hi'.2.2).le)]
    ring
  have harea_eq : polygonArea p = ∑ i ∈ active, volume.real (U i) := by
    rw [polygonArea_apply, Finset.mul_sum]
    have hsum : (∑ i : Fin (n - 1), (1 / 2) * (p.r ⟨i.1 + 1, by omega⟩ *
        p.r ⟨i.1, by omega⟩ * Real.sin (p.φ ⟨i.1 + 1, by omega⟩))) =
        ∑ i ∈ active, (1 / 2) * (p.r ⟨i.1 + 1, by omega⟩ * p.r ⟨i.1, by omega⟩ *
          Real.sin (p.φ ⟨i.1 + 1, by omega⟩)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (hp.2.2.2.1 ⟨i.1 + 1, by omega⟩).1
        ((Finset.single_le_sum (fun k _ ↦ (hp.2.2.2.1 k).1) (Finset.mem_univ _)).trans hp.2.1)
      rcases eq_or_lt_of_le (hp.2.2.1 ⟨i.1, by omega⟩) with h0 | h0pos
      · rw [← h0]; ring
      · rcases eq_or_lt_of_le (hp.2.2.1 ⟨i.1 + 1, by omega⟩) with h1 | h1pos
        · rw [← h1]; ring
        · rw [le_antisymm (hi h0pos h1pos) hsin_nn]; ring
    rw [hsum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hU_area i hi]; ring
  have hU_sub : ∀ i ∈ active, U i ⊆ S := fun i _ ↦ interior_subset.trans (convexHull_mono (by
    rintro _ ⟨k, rfl⟩; fin_cases k; exacts [h0_mem, ⟨_, rfl⟩, ⟨_, rfl⟩]))
  have hU_disj : (active : Set (Fin (n - 1))).PairwiseDisjoint U := by
    intro i hi j hj hij; dsimp [Function.onFun]; rw [Set.disjoint_left]; intro x hxi hxj
    have hi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hj' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    have hαi := openTriangle_angle_mem_Ioo hp hi'.1 hi'.2.1 hi'.2.2 hxi
    have hαj := openTriangle_angle_mem_Ioo hp hj'.1 hj'.2.1 hj'.2.2 hxj
    have hmono := polygonTheta_mono (fun k ↦ (hp.2.2.2.1 k).1)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hαi.2, hαj.1, hmono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt) :
        (⟨i.1 + 1, by omega⟩ : Fin n) ≤ ⟨j.1, by omega⟩)]
    · linarith [hαj.2, hαi.1, hmono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt) :
        (⟨j.1 + 1, by omega⟩ : Fin n) ≤ ⟨i.1, by omega⟩)]
  have hreal_le : ∑ i ∈ active, volume.real (U i) ≤ volume.real S := by
    have hvol : ∑ i ∈ active, volume (U i) ≤ volume S := by
      rw [← MeasureTheory.measure_biUnion_finset (μ := volume) hU_disj
        fun _ _ ↦ isOpen_interior.measurableSet]
      exact measure_mono (Set.iUnion₂_subset hU_sub)
    have h := ENNReal.toReal_mono hS_bdd.measure_lt_top.ne hvol
    rwa [ENNReal.toReal_sum fun i hi ↦ (lt_of_le_of_lt (measure_mono (hU_sub i hi))
      hS_bdd.measure_lt_top).ne] at h
  have hiso := MeasureTheory.Measure.addHaar_real_le_diam_div_two_pow_mul_addHaar_real_ball
    volume hS_bdd
  have hball_real : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul,
      Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [finrank_euclideanSpace_fin, hball_real] at hiso
  have hdiam_sq : (Metric.diam S / 2) ^ 2 ≤ (1 / 2) ^ 2 := by
    have h0 : 0 ≤ Metric.diam S / 2 := div_nonneg Metric.diam_nonneg zero_le_two; nlinarith
  calc polygonArea p = ∑ i ∈ active, volume.real (U i) := harea_eq
    _ ≤ volume.real S := hreal_le
    _ ≤ (Metric.diam S / 2) ^ 2 * Real.pi := hiso
    _ ≤ (1 / 2) ^ 2 * Real.pi := mul_le_mul_of_nonneg_right hdiam_sq Real.pi_pos.le
    _ = Real.pi / 4 := by ring

/-- Upper bound on the optimal value for all `n`: `f_n^* ≤ π / 4`. -/
theorem polygonOptimalValue_le_pi_div_four (n : ℕ) : polygonOptimalValue n ≤ Real.pi / 4 := by
  rw [polygonOptimalValue_apply]
  refine csSup_le ⟨0, ⟨0, 0⟩, isFeasiblePolygon_zero n, by simp [polygonArea]⟩ ?_
  rintro _ ⟨p, hp, rfl⟩; exact polygonArea_le_pi_div_four hp

end IsodiametricUpperBound

/-! ### Inscribed Regular Semicircle Polygon and Limit `π / 4` -/
section SemicircleLimit

/-- Inscribed regular semicircle `n`-gon (`r i = sin (i π / n)`, `φ 0 = 0`, `φ (i+1) = π / n`). -/
noncomputable def semicirclePolygon (n : ℕ) : PolygonCoords n where
  r i := Real.sin ((i.1 : ℝ) * Real.pi / n)
  φ i := if i.1 = 0 then 0 else Real.pi / n
/-- Definitional unfolding of `semicirclePolygon`. -/
theorem semicirclePolygon_def (n : ℕ) : semicirclePolygon n =
    ⟨fun i ↦ Real.sin ((i.1 : ℝ) * Real.pi / n), fun i ↦ if i.1 = 0 then 0 else Real.pi / n⟩ := by
  rfl
/-- Radial coordinate of `semicirclePolygon`. -/
@[simp] theorem semicirclePolygon_r (n : ℕ) (i : Fin n) :
    (semicirclePolygon n).r i = Real.sin ((i.1 : ℝ) * Real.pi / n) := by rfl
/-- Angular increment of `semicirclePolygon`. -/
@[simp] theorem semicirclePolygon_φ (n : ℕ) (i : Fin n) :
    (semicirclePolygon n).φ i = if i.1 = 0 then 0 else Real.pi / n := by rfl

private lemma polygonTheta_semicirclePolygon (n : ℕ) (i : Fin n) :
    polygonTheta (semicirclePolygon n).φ i = (i.1 : ℝ) * Real.pi / n := by
  simp_rw [polygonTheta_apply, semicirclePolygon_φ, Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ i.1 then
    (if k = 0 then 0 else Real.pi / n) else 0), ← Finset.sum_filter,
    show Finset.filter (fun k ↦ k ≤ i.1) (Finset.range n) = insert 0 (Finset.Icc 1 i.1) by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have := i.isLt; omega, Finset.sum_insert (by simp)]
  simp only [↓reduceIte, zero_add]
  rw [Finset.sum_congr rfl fun k (hk : k ∈ Finset.Icc 1 i.1) ↦
    (by have := (Finset.mem_Icc.mp hk).1; simp [show k ≠ 0 by omega] :
      (if k = 0 then (0 : ℝ) else Real.pi / n) = Real.pi / n),
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

/-- The inscribed semicircle `n`-gon is feasible for every `n`. -/
theorem isFeasiblePolygon_semicirclePolygon (n : ℕ) :
    IsFeasiblePolygon (semicirclePolygon n) := by
  refine ⟨fun i j hij ↦ Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩, ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun _ ↦ by simp [semicirclePolygon]⟩
  · have hcirc : ∀ k : Fin n, (polygonVertex (semicirclePolygon n) k 0) ^ 2 +
        (polygonVertex (semicirclePolygon n) k 1 - 1 / 2) ^ 2 = 1 / 4 := fun k ↦ by
      simp only [polygonVertex_apply, semicirclePolygon_r, polygonTheta_semicirclePolygon,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      set θ := (k.1 : ℝ) * Real.pi / n
      linear_combination (Real.sin θ ^ 2) * Real.cos_sq_add_sin_sq θ
    have hsq : polygonDiagSq (semicirclePolygon n) i j ≤ 1 := by
      rw [← dist_polygonVertex_sq_eq (semicirclePolygon n) hij.le, dist_sq_fin_two]
      have hi := hcirc i; have hj := hcirc j
      set c := polygonVertex (semicirclePolygon n) i 1 - 1 / 2
      set d := polygonVertex (semicirclePolygon n) j 1 - 1 / 2
      rw [show polygonVertex (semicirclePolygon n) i 1 -
        polygonVertex (semicirclePolygon n) j 1 = c - d by dsimp [c, d]; ring]
      nlinarith [sq_nonneg (polygonVertex (semicirclePolygon n) i 0 +
        polygonVertex (semicirclePolygon n) j 0), sq_nonneg (c + d)]
    linarith
  · rcases n with _ | m; · simp [Real.pi_pos.le]
    simp_rw [semicirclePolygon_φ]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k = 0 then (0 : ℝ) else Real.pi / (m + 1 : ℕ)),
      Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  · simp only [semicirclePolygon_r]; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) Real.pi_pos.le).trans_eq
      (mul_comm _ _)
  · simp only [semicirclePolygon_φ]; split_ifs
    · exact ⟨le_rfl, div_nonneg (by positivity [Real.pi_pos]) (Nat.cast_nonneg n)⟩
    · exact ⟨div_nonneg Real.pi_pos.le (Nat.cast_nonneg n),
        div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (Nat.cast_nonneg n)⟩

/-- Exact area of the inscribed semicircle `n`-gon: `(n : ℝ) / 8 * sin (2π / n)`. -/
theorem polygonArea_semicirclePolygon (n : ℕ) :
    polygonArea (semicirclePolygon n) = (n : ℝ) / 8 * Real.sin (2 * Real.pi / n) := by
  rcases n with _ | m; · simp [polygonArea]
  let n' := m + 1; let δ := Real.pi / n'
  have hterm : ∀ k : ℕ, 4 * (Real.sin (((k : ℝ) + 1) * δ) * Real.sin ((k : ℝ) * δ) * Real.sin δ) =
      Real.sin (2 * δ) - (Real.sin (2 * ((k + 1 : ℕ) : ℝ) * δ) - Real.sin (2 * (k : ℝ) * δ)) :=
    fun k ↦ by
      have h1 : 2 * Real.sin (((k : ℝ) + 1) * δ) * Real.sin ((k : ℝ) * δ) =
          Real.cos δ - Real.cos ((2 * (k : ℝ) + 1) * δ) := by
        rw [show Real.cos δ = Real.cos (((k : ℝ) + 1) * δ - (k : ℝ) * δ) by ring_nf,
          show Real.cos ((2 * (k : ℝ) + 1) * δ) =
            Real.cos (((k : ℝ) + 1) * δ + (k : ℝ) * δ) by ring_nf, Real.cos_sub, Real.cos_add]
        ring
      have h2 : 2 * Real.cos ((2 * (k : ℝ) + 1) * δ) * Real.sin δ =
          Real.sin (2 * ((k + 1 : ℕ) : ℝ) * δ) - Real.sin (2 * (k : ℝ) * δ) := by
        rw [show 2 * ((k + 1 : ℕ) : ℝ) * δ = (2 * (k : ℝ) + 1) * δ + δ by push_cast; ring,
          show 2 * (k : ℝ) * δ = (2 * (k : ℝ) + 1) * δ - δ by ring, Real.sin_add, Real.sin_sub]
        ring
      have h3 : Real.sin (2 * δ) = 2 * Real.cos δ * Real.sin δ := by rw [Real.sin_two_mul]; ring
      linear_combination 2 * Real.sin δ * h1 - h2 - h3
  have hsum_range : ∑ k ∈ Finset.range (n' - 1),
      4 * (Real.sin (((k : ℝ) + 1) * δ) * Real.sin ((k : ℝ) * δ) * Real.sin δ) =
      (n' : ℝ) * Real.sin (2 * δ) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun k : ℕ ↦ Real.sin (2 * (k : ℝ) * δ))]
    have hne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hlast : Real.sin (2 * ((n' - 1 : ℕ) : ℝ) * δ) = -Real.sin (2 * δ) := by
      rw [show 2 * ((n' - 1 : ℕ) : ℝ) * δ = 2 * Real.pi - 2 * δ by
        rw [show (n' - 1 : ℕ) = m by omega]; simp only [n', Nat.cast_succ, δ]; field_simp; ring,
        Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
    rw [hlast, Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero]
    simp only [n', Nat.add_sub_cancel, Nat.cast_succ]; ring
  rw [polygonArea_apply]
  simp only [semicirclePolygon_r, semicirclePolygon_φ, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ↑n') *
    Real.sin ((k : ℝ) * Real.pi / ↑n') * Real.sin (Real.pi / ↑n')),
    show ∑ k ∈ Finset.range (n' - 1), Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ↑n') *
        Real.sin ((k : ℝ) * Real.pi / ↑n') * Real.sin (Real.pi / ↑n') =
      ∑ k ∈ Finset.range (n' - 1),
        Real.sin (((k : ℝ) + 1) * δ) * Real.sin ((k : ℝ) * δ) * Real.sin δ from
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [δ]; push_cast; simp only [mul_div_assoc]]
  rw [← Finset.mul_sum, show 2 * δ = 2 * Real.pi / n' by dsimp [δ]; ring] at hsum_range; linarith

/-- Convergence of the optimal polygon area: `lim_{n → ∞} f_n^* = π / 4`. -/
theorem tendsto_polygonOptimalValue :
    Filter.Tendsto polygonOptimalValue Filter.atTop (𝓝 (Real.pi / 4)) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / 8 * Real.sin (2 * Real.pi / n))
      Filter.atTop (𝓝 (Real.pi / 4)) := by
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.pi / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht_ne : ∀ᶠ n : ℕ in Filter.atTop, 2 * Real.pi / (n : ℝ) ≠ 0 :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
        div_ne_zero (by positivity [Real.pi_pos]) (Nat.cast_ne_zero.mpr (by omega))⟩
    have hdiv := (Real.tendsto_sin_div_nhdsNE_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 ht_ne)).const_mul
        (Real.pi / 4)
    rw [mul_one] at hdiv
    refine hdiv.congr' (ht_ne.mono fun n hne ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hne
    dsimp only [Function.comp_def]; field_simp; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    (Filter.Eventually.of_forall polygonOptimalValue_le_pi_div_four)
  rw [← polygonArea_semicirclePolygon n, polygonOptimalValue_apply]
  exact le_csSup ⟨Real.pi / 4, fun _ ⟨p, hp, hpa⟩ ↦ hpa ▸ polygonArea_le_pi_div_four hp⟩
    ⟨semicirclePolygon n, isFeasiblePolygon_semicirclePolygon n, rfl⟩

end SemicircleLimit

/-! ### Penalty Formulations and Source Erratum #4 -/
section PenaltyFormulation

/-- Box `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def polygonUnitBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.productSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
/-- Definitional unfolding of `polygonUnitBox`. -/
theorem polygonUnitBox_def (n : ℕ) :
    polygonUnitBox n = Optimization.productSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by rfl
/-- Membership characterization for `polygonUnitBox`. -/
@[simp] theorem mem_polygonUnitBox_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polygonUnitBox n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := by rfl

/-- Angle box `[0, 2π / n]^n` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polygonAngleBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.productSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi / n))
/-- Definitional unfolding of `polygonAngleBox`. -/
theorem polygonAngleBox_def (n : ℕ) : polygonAngleBox n =
    Optimization.productSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi / n)) := by rfl
/-- Membership characterization for `polygonAngleBox`. -/
@[simp] theorem mem_polygonAngleBox_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polygonAngleBox n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 2 * Real.pi / n := by rfl

/-- Box projection `(r̂, φ̂)` onto `[0, 1]^n × [0, 2π / n]^n` via `Optimization.metricProj`. -/
noncomputable def polygonCoordsProj (n : ℕ) (p : PolygonCoords n) : PolygonCoords n where
  r i := Optimization.metricProj (polygonUnitBox n) (WithLp.toLp 2 p.r) i
  φ i := Optimization.metricProj (polygonAngleBox n) (WithLp.toLp 2 p.φ) i
/-- Definitional unfolding of `polygonCoordsProj`. -/
theorem polygonCoordsProj_def (n : ℕ) : polygonCoordsProj n = fun p ↦
    ⟨fun i ↦ Optimization.metricProj (polygonUnitBox n) (WithLp.toLp 2 p.r) i,
     fun i ↦ Optimization.metricProj (polygonAngleBox n) (WithLp.toLp 2 p.φ) i⟩ := by rfl
/-- Radial coordinate of `polygonCoordsProj`. -/
@[simp] theorem polygonCoordsProj_r (n : ℕ) (p : PolygonCoords n) (i : Fin n) :
    (polygonCoordsProj n p).r i =
      Optimization.metricProj (polygonUnitBox n) (WithLp.toLp 2 p.r) i := by rfl
/-- Angular coordinate of `polygonCoordsProj`. -/
@[simp] theorem polygonCoordsProj_φ (n : ℕ) (p : PolygonCoords n) (i : Fin n) :
    (polygonCoordsProj n p).φ i =
      Optimization.metricProj (polygonAngleBox n) (WithLp.toLp 2 p.φ) i := by rfl

/-- Sum of `L²` distances `‖r - r̂‖ + ‖φ - φ̂‖` to `[0, 1]^n × [0, 2π / n]^n`. -/
noncomputable def polygonBoxDist (n : ℕ) (p : PolygonCoords n) : ℝ :=
  ‖WithLp.toLp 2 p.r - Optimization.metricProj (polygonUnitBox n) (WithLp.toLp 2 p.r)‖ +
  ‖WithLp.toLp 2 p.φ - Optimization.metricProj (polygonAngleBox n) (WithLp.toLp 2 p.φ)‖
/-- Definitional unfolding of `polygonBoxDist`. -/
theorem polygonBoxDist_def (n : ℕ) : polygonBoxDist n = fun p ↦
    ‖WithLp.toLp 2 p.r - Optimization.metricProj (polygonUnitBox n) (WithLp.toLp 2 p.r)‖ +
    ‖WithLp.toLp 2 p.φ -
      Optimization.metricProj (polygonAngleBox n) (WithLp.toLp 2 p.φ)‖ := by rfl
/-- Pointwise evaluation formula for `polygonBoxDist`. -/
@[simp] theorem polygonBoxDist_apply (n : ℕ) (p : PolygonCoords n) : polygonBoxDist n p =
    ‖WithLp.toLp 2 p.r - Optimization.metricProj (polygonUnitBox n) (WithLp.toLp 2 p.r)‖ +
    ‖WithLp.toLp 2 p.φ -
      Optimization.metricProj (polygonAngleBox n) (WithLp.toLp 2 p.φ)‖ := by rfl

/-- Literal `F₁` from Example 1 (`p₁ = 1`, adding `+ p₁ (∑ φ - π)`). -/
noncomputable def polygonPenaltyF1 (n : ℕ) (p : PolygonCoords n) : ℝ :=
  let s := ∑ i : Fin n, p.φ i
  if s ≤ Real.pi then polygonArea p
  else polygonArea ⟨p.r, fun i ↦ (Real.pi / s) * p.φ i⟩ + (1 : ℝ) * (s - Real.pi)
/-- Definitional unfolding of `polygonPenaltyF1`. -/
theorem polygonPenaltyF1_def (n : ℕ) : polygonPenaltyF1 n = fun p ↦
    let s := ∑ i : Fin n, p.φ i
    if s ≤ Real.pi then polygonArea p
    else polygonArea ⟨p.r, fun i ↦ (Real.pi / s) * p.φ i⟩ + (1 : ℝ) * (s - Real.pi) := by rfl
/-- Pointwise evaluation formula for `polygonPenaltyF1`. -/
@[simp] theorem polygonPenaltyF1_apply (n : ℕ) (p : PolygonCoords n) : polygonPenaltyF1 n p =
    let s := ∑ i : Fin n, p.φ i
    if s ≤ Real.pi then polygonArea p
    else polygonArea ⟨p.r, fun i ↦ (Real.pi / s) * p.φ i⟩ + (1 : ℝ) * (s - Real.pi) := by rfl

/-- Literal `F₂` from Example 1 (`p₂ = 1`, adding `+ p₂ max {0, ∑_{i<j} (√r_diag - 1)}`). -/
noncomputable def polygonPenaltyF2 (n : ℕ) (p : PolygonCoords n) : ℝ :=
  polygonPenaltyF1 n p + (1 : ℝ) * max 0 (∑ i : Fin n, ∑ j : Fin n,
    if i < j then Real.sqrt (polygonDiagSq p i j) - 1 else 0)
/-- Definitional unfolding of `polygonPenaltyF2`. -/
theorem polygonPenaltyF2_def (n : ℕ) : polygonPenaltyF2 n = fun p ↦ polygonPenaltyF1 n p +
    (1 : ℝ) * max 0 (∑ i : Fin n, ∑ j : Fin n,
      if i < j then Real.sqrt (polygonDiagSq p i j) - 1 else 0) := by rfl
/-- Pointwise evaluation formula for `polygonPenaltyF2`. -/
@[simp] theorem polygonPenaltyF2_apply (n : ℕ) (p : PolygonCoords n) : polygonPenaltyF2 n p =
    polygonPenaltyF1 n p + (1 : ℝ) * max 0 (∑ i : Fin n, ∑ j : Fin n,
      if i < j then Real.sqrt (polygonDiagSq p i j) - 1 else 0) := by rfl

/-- Literal `F₃` from Example 1 (`p₃ = 10`, adding `+ p₃ (‖r - r̂‖ + ‖φ - φ̂‖)`). -/
noncomputable def polygonPenaltyF3 (n : ℕ) (p : PolygonCoords n) : ℝ :=
  polygonPenaltyF2 n (polygonCoordsProj n p) + 10 * polygonBoxDist n p
/-- Definitional unfolding of `polygonPenaltyF3`. -/
theorem polygonPenaltyF3_def (n : ℕ) : polygonPenaltyF3 n = fun p ↦
    polygonPenaltyF2 n (polygonCoordsProj n p) + 10 * polygonBoxDist n p := by rfl
/-- Pointwise evaluation formula for `polygonPenaltyF3`. -/
@[simp] theorem polygonPenaltyF3_apply (n : ℕ) (p : PolygonCoords n) : polygonPenaltyF3 n p =
    polygonPenaltyF2 n (polygonCoordsProj n p) + 10 * polygonBoxDist n p := by rfl

private lemma unitBox_props (n : ℕ) :
    (polygonUnitBox n).Nonempty ∧ IsClosed (polygonUnitBox n) ∧ Convex ℝ (polygonUnitBox n) :=
  ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, Optimization.isClosed_productSet fun _ ↦ isClosed_Icc,
   Optimization.convex_productSet fun _ ↦ convex_Icc (0 : ℝ) 1⟩

private lemma angleBox_props (n : ℕ) :
    (polygonAngleBox n).Nonempty ∧ IsClosed (polygonAngleBox n) ∧ Convex ℝ (polygonAngleBox n) :=
  ⟨⟨0, fun _ ↦ ⟨le_rfl, by positivity [Real.pi_pos]⟩⟩,
   Optimization.isClosed_productSet fun _ ↦ isClosed_Icc,
   Optimization.convex_productSet fun _ ↦ convex_Icc (0 : ℝ) (2 * Real.pi / n)⟩

/-- **Source Erratum #4**: because `polygonPenaltyF3` adds `+ 10 (‖r - r̂‖ + ‖φ - φ̂‖)` while
maximizing, taking `r = ![0, t, 0]` with `t → ∞` drives `polygonPenaltyF3 3` to `+∞`. -/
theorem forall_lt_polygonPenaltyF3 (M : ℝ) : ∃ p : PolygonCoords 3, M < polygonPenaltyF3 3 p := by
  let t : ℝ := max 1 (M / 10 + 2); let p : PolygonCoords 3 := ⟨![0, t, 0], 0⟩; refine ⟨p, ?_⟩
  have hu := unitBox_props 3
  have hφ_proj : Optimization.metricProj (polygonAngleBox 3) (WithLp.toLp 2 p.φ) = 0 :=
    Optimization.metricProj_eq_self (fun _ ↦ ⟨le_rfl, by positivity [Real.pi_pos]⟩)
  have hφ_hat : ∀ i : Fin 3, (polygonCoordsProj 3 p).φ i = 0 := fun i ↦ by
    rw [polygonCoordsProj_φ, hφ_proj]; rfl
  have hF1 : polygonPenaltyF1 3 (polygonCoordsProj 3 p) = 0 := by
    rw [polygonPenaltyF1_apply]; dsimp only
    rw [Finset.sum_eq_zero fun i _ ↦ hφ_hat i,
      ite_eq_left_iff.mpr (fun h ↦ absurd Real.pi_pos.le h), polygonArea_apply]
    have hsin0 : ∀ i : Fin 3, Real.sin ((polygonCoordsProj 3 p).φ i) = 0 := fun i ↦ by
      rw [hφ_hat i, Real.sin_zero]
    simp only [hsin0, mul_zero, Finset.sum_const_zero]
  have hF2 : 0 ≤ polygonPenaltyF2 3 (polygonCoordsProj 3 p) := by
    rw [polygonPenaltyF2_apply, hF1, zero_add]; exact mul_nonneg zero_le_one (le_max_left _ _)
  have hr1_le : Optimization.metricProj (polygonUnitBox 3) (WithLp.toLp 2 p.r) 1 ≤ 1 :=
    (mem_polygonUnitBox_iff.mp
      (Optimization.metricProj_mem hu.1 hu.2.1 hu.2.2 (WithLp.toLp 2 p.r)) 1).2
  have hc : |t - Optimization.metricProj (polygonUnitBox 3) (WithLp.toLp 2 p.r) 1| ≤
      ‖WithLp.toLp 2 p.r - Optimization.metricProj (polygonUnitBox 3) (WithLp.toLp 2 p.r)‖ := by
    simpa [p, Real.norm_eq_abs] using PiLp.norm_apply_le
      (WithLp.toLp 2 p.r - Optimization.metricProj (polygonUnitBox 3) (WithLp.toLp 2 p.r)) 1
  have hn2 := norm_nonneg
    (WithLp.toLp 2 p.φ - Optimization.metricProj (polygonAngleBox 3) (WithLp.toLp 2 p.φ))
  rw [polygonPenaltyF3_apply, polygonBoxDist_apply]
  linarith [le_max_right 1 (M / 10 + 2),
    le_abs_self (t - Optimization.metricProj (polygonUnitBox 3) (WithLp.toLp 2 p.r) 1)]

/-- The literal maximization objective `polygonPenaltyF3 3` is not bounded above. -/
theorem not_bddAbove_polygonPenaltyF3 : ¬ BddAbove (Set.range (polygonPenaltyF3 3)) := by
  rw [bddAbove_def]; push Not; intro M
  obtain ⟨p, hp⟩ := forall_lt_polygonPenaltyF3 M; exact ⟨_, ⟨p, rfl⟩, hp⟩

/-- Sign-repaired `F₃` subtracting `p₁ (∑ φ - π)`, `p₂ ∑ max 0 (√r_diag - 1)`,
and `p₃ (‖r - r̂‖ + ‖φ - φ̂‖)`. -/
noncomputable def polygonPenaltyF3Repaired (n : ℕ) (p : PolygonCoords n) : ℝ :=
  let q := polygonCoordsProj n p; let s := ∑ i : Fin n, q.φ i
  (if s ≤ Real.pi then polygonArea q
    else polygonArea ⟨q.r, fun i ↦ (Real.pi / s) * q.φ i⟩ - (1 : ℝ) * (s - Real.pi)) -
    (1 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
      if i < j then max 0 (Real.sqrt (polygonDiagSq q i j) - 1) else 0) - 10 * polygonBoxDist n p
/-- Definitional unfolding of `polygonPenaltyF3Repaired`. -/
theorem polygonPenaltyF3Repaired_def (n : ℕ) : polygonPenaltyF3Repaired n = fun p ↦
    let q := polygonCoordsProj n p; let s := ∑ i : Fin n, q.φ i
    (if s ≤ Real.pi then polygonArea q
      else polygonArea ⟨q.r, fun i ↦ (Real.pi / s) * q.φ i⟩ - (1 : ℝ) * (s - Real.pi)) -
      (1 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        if i < j then max 0 (Real.sqrt (polygonDiagSq q i j) - 1) else 0) -
      10 * polygonBoxDist n p := by rfl
/-- Pointwise evaluation formula for `polygonPenaltyF3Repaired`. -/
@[simp] theorem polygonPenaltyF3Repaired_apply (n : ℕ) (p : PolygonCoords n) :
    polygonPenaltyF3Repaired n p =
      let q := polygonCoordsProj n p; let s := ∑ i : Fin n, q.φ i
      (if s ≤ Real.pi then polygonArea q
        else polygonArea ⟨q.r, fun i ↦ (Real.pi / s) * q.φ i⟩ - (1 : ℝ) * (s - Real.pi)) -
        (1 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
          if i < j then max 0 (Real.sqrt (polygonDiagSq q i j) - 1) else 0) -
        10 * polygonBoxDist n p := by rfl

private lemma repaired_proj_sub (n : ℕ) (p : PolygonCoords n) :
    polygonPenaltyF3Repaired n (polygonCoordsProj n p) - polygonPenaltyF3Repaired n p =
      10 * polygonBoxDist n p := by
  have hu := unitBox_props n; have ha := angleBox_props n
  have hr : WithLp.toLp 2 (polygonCoordsProj n p).r ∈ polygonUnitBox n := fun i ↦
    mem_polygonUnitBox_iff.mp (Optimization.metricProj_mem hu.1 hu.2.1 hu.2.2 _) i
  have hφ : WithLp.toLp 2 (polygonCoordsProj n p).φ ∈ polygonAngleBox n := fun i ↦
    mem_polygonAngleBox_iff.mp (Optimization.metricProj_mem ha.1 ha.2.1 ha.2.2 _) i
  have hidem : polygonCoordsProj n (polygonCoordsProj n p) = polygonCoordsProj n p := by
    ext i <;> simp only [polygonCoordsProj_r, polygonCoordsProj_φ]
    · exact congr_fun (congr_arg WithLp.ofLp (Optimization.metricProj_idem (polygonUnitBox n)
        (WithLp.toLp 2 p.r))) i
    · exact congr_fun (congr_arg WithLp.ofLp (Optimization.metricProj_idem (polygonAngleBox n)
        (WithLp.toLp 2 p.φ))) i
  rw [polygonPenaltyF3Repaired_apply, polygonPenaltyF3Repaired_apply]; dsimp only
  rw [hidem, polygonBoxDist_apply (p := polygonCoordsProj n p),
    Optimization.metricProj_eq_self hr, Optimization.metricProj_eq_self hφ,
    sub_self, sub_self, norm_zero, add_zero, mul_zero, sub_zero]; ring

/-- On any feasible polygon, `polygonPenaltyF3Repaired` agrees with `polygonArea`. -/
theorem polygonPenaltyF3Repaired_eq_of_isFeasible {n : ℕ} {p : PolygonCoords n}
    (hp : IsFeasiblePolygon p) : polygonPenaltyF3Repaired n p = polygonArea p := by
  have hr_mem : WithLp.toLp 2 p.r ∈ polygonUnitBox n := fun i ↦ by
    refine ⟨hp.2.2.1 i, ?_⟩; have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · have hi_eq : i = ⟨0, h0⟩ := Fin.ext hi0
      change p.r i ≤ 1; rw [hi_eq, (hp.2.2.2.2 h0).1]; exact zero_le_one
    · have hdiag := polygonDiagSq_le_one_of_feasible hp (i := ⟨0, h0⟩) (j := i) hi_pos
      rw [polygonDiagSq_apply, (hp.2.2.2.2 h0).1] at hdiag; change p.r i ≤ 1
      nlinarith [hp.2.2.1 i]
  have hφ_mem : WithLp.toLp 2 p.φ ∈ polygonAngleBox n := fun i ↦ hp.2.2.2.1 i
  have hproj : polygonCoordsProj n p = p := by
    ext i <;> simp [polygonCoordsProj_r, polygonCoordsProj_φ,
      Optimization.metricProj_eq_self hr_mem, Optimization.metricProj_eq_self hφ_mem]
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then max 0 (Real.sqrt (polygonDiagSq p i j) - 1) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hij; exacts [max_eq_left (sub_nonpos.mpr (hp.1 i j hij)), rfl]
  rw [polygonPenaltyF3Repaired_apply, polygonBoxDist_apply]; dsimp only
  rw [hproj, hsum, Optimization.metricProj_eq_self hr_mem, Optimization.metricProj_eq_self hφ_mem,
    sub_self, sub_self, norm_zero, add_zero, mul_zero, mul_zero, sub_zero, sub_zero]
  split_ifs with hpi; exacts [rfl, absurd hp.2.1 hpi]

/-- Projecting onto `[0, 1]^n × [0, 2π / n]^n` never decreases `polygonPenaltyF3Repaired`. -/
theorem polygonPenaltyF3Repaired_le_proj (n : ℕ) (p : PolygonCoords n) :
    polygonPenaltyF3Repaired n p ≤ polygonPenaltyF3Repaired n (polygonCoordsProj n p) := by
  have hsub := repaired_proj_sub n p; rw [polygonBoxDist_apply] at hsub
  linarith [norm_nonneg (WithLp.toLp 2 p.r -
    Optimization.metricProj (polygonUnitBox n) (WithLp.toLp 2 p.r)), norm_nonneg
    (WithLp.toLp 2 p.φ - Optimization.metricProj (polygonAngleBox n) (WithLp.toLp 2 p.φ))]

/-- Every global maximizer of `polygonPenaltyF3Repaired n` lies in `[0, 1]^n × [0, 2π / n]^n`. -/
theorem mem_boxes_of_isMaxOn_polygonPenaltyF3Repaired {n : ℕ} {p : PolygonCoords n}
    (hmax : IsMaxOn (polygonPenaltyF3Repaired n) Set.univ p) :
    WithLp.toLp 2 p.r ∈ polygonUnitBox n ∧ WithLp.toLp 2 p.φ ∈ polygonAngleBox n := by
  have hu := unitBox_props n; have ha := angleBox_props n
  have hle : polygonPenaltyF3Repaired n (polygonCoordsProj n p) ≤ polygonPenaltyF3Repaired n p :=
    hmax (Set.mem_univ _)
  have hsub := repaired_proj_sub n p; rw [polygonBoxDist_apply] at hsub
  have hn1 := norm_nonneg (WithLp.toLp 2 p.r -
    Optimization.metricProj (polygonUnitBox n) (WithLp.toLp 2 p.r))
  have hn2 := norm_nonneg (WithLp.toLp 2 p.φ -
    Optimization.metricProj (polygonAngleBox n) (WithLp.toLp 2 p.φ))
  exact ⟨(Optimization.metricProj_eq_self_iff hu.1 hu.2.1 hu.2.2).mp
      (sub_eq_zero.mp (norm_eq_zero.mp (by linarith))).symm,
    (Optimization.metricProj_eq_self_iff ha.1 ha.2.1 ha.2.2).mp
      (sub_eq_zero.mp (norm_eq_zero.mp (by linarith))).symm⟩

/-- `polygonPenaltyF3Repaired n` is bounded above on all of `PolygonCoords n`. -/
theorem bddAbove_polygonPenaltyF3Repaired (n : ℕ) :
    BddAbove (Set.range (polygonPenaltyF3Repaired n)) := by
  refine ⟨(1 / 2) * (n - 1 : ℕ), ?_⟩; rintro _ ⟨p, rfl⟩; have hu := unitBox_props n
  have hr_bnd : ∀ i : Fin n, |(polygonCoordsProj n p).r i| ≤ 1 := fun i ↦ by
    have hi := mem_polygonUnitBox_iff.mp
      (Optimization.metricProj_mem hu.1 hu.2.1 hu.2.2 (WithLp.toLp 2 p.r)) i
    rw [polygonCoordsProj_r, abs_of_nonneg hi.1]; exact hi.2
  have harea_bnd : ∀ q : PolygonCoords n, (∀ i : Fin n, |q.r i| ≤ 1) →
      polygonArea q ≤ (1 / 2) * (n - 1 : ℕ) := fun q hq ↦ by
    rw [polygonArea_apply]
    have hsum : (∑ i : Fin (n - 1), q.r ⟨i.1 + 1, by omega⟩ * q.r ⟨i.1, by omega⟩ *
        Real.sin (q.φ ⟨i.1 + 1, by omega⟩)) ≤ ∑ _ : Fin (n - 1), (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul (hq _) (hq _) (abs_nonneg _) zero_le_one)
          (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum; linarith
  have hpen2 : 0 ≤ (1 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      if i < j then max 0 (Real.sqrt (polygonDiagSq (polygonCoordsProj n p) i j) - 1) else 0 :=
    mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact le_max_left _ _; exact le_rfl])
  have hpen3 : 0 ≤ polygonBoxDist n p := by
    rw [polygonBoxDist_apply]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [polygonPenaltyF3Repaired_apply]; dsimp only; split_ifs with hs
  · linarith [harea_bnd _ hr_bnd]
  · linarith [harea_bnd ⟨(polygonCoordsProj n p).r, fun i ↦
      (Real.pi / ∑ j : Fin n, (polygonCoordsProj n p).φ j) * (polygonCoordsProj n p).φ i⟩ hr_bnd]

end PenaltyFormulation

end Papers.arxiv_2308_08422
