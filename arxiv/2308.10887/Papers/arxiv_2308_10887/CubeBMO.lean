module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Axis-Parallel Cubes and Homogeneous $\mathrm{BMO}(\mathbb{R}^d)$

This module formalizes axis-parallel cubes $Q = Q(c, \ell)$ on Euclidean space
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), cube integral averages $f_Q$, infimal mean
oscillations $\|f\|_Q$, the homogeneous cube seminorm $\|f\|_{\mathrm{BMO}}$, equivalence with the
ball-based `TauCeti.MemBMO` space, dyadic and logarithmic drift bounds for cube averages, and the
local and global cube $L^2$ John--Nirenberg inequalities, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.Cube`, `Papers.arxiv_2308_10887.abs_apply_le_norm`:
  axis-parallel cubes $Q(c, \ell)$ in $\mathbb{R}^d$, with
  closed set `Cube.toSet`, unit cube `unitCube`, exhaustion `concentricCube`, and concentric
  scaling `Cube.dilate`.
* `Papers.arxiv_2308_10887.cubeAvg`, `Papers.arxiv_2308_10887.cubeOsc`: standard cube integral
  average $f_Q$ and infimal $L^1$ mean oscillation $\|f\|_Q$.
* `Papers.arxiv_2308_10887.cubeBMOSeminorm`, `Papers.arxiv_2308_10887.MemCubeBMO`: homogeneous
  cube $\mathrm{BMO}(\mathbb{R}^d)$ seminorm and membership predicate, together with two-sided
  comparison against `TauCeti.bmoSeminorm` and `memCubeBMO_iff_memBMO`.
* `Papers.arxiv_2308_10887.enorm_cubeAvg_sub_dilate_two_pow_le`,
  `Papers.arxiv_2308_10887.enorm_cubeAvg_sub_le_mul_log`: dyadic and general logarithmic drift
  bounds for cube averages across nested cubes.
* `Papers.arxiv_2308_10887.setLAverage_enorm_sub_cubeAvg_sq_rpow_le_local`,
  `Papers.arxiv_2308_10887.setLAverage_enorm_sub_cubeAvg_sq_rpow_le`: local and global cube $L^2$
  John--Nirenberg inequalities.

## Source correspondence

* `main.tex`: §1.2 (`\label{e_df_osc}`, cube averages and
  homogeneous seminorm) and §2.2 (local $L^2$ John--Nirenberg and dyadic average estimates used in
  `\label{l_23}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_10887


open Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

/-! ### Axis-parallel cubes in $\mathbb{R}^d$ -/

/-- An axis-parallel cube $Q = Q(c, \ell)$ in $\mathbb{R}^d$ with center `c` and positive side
length `ℓ`. -/
@[ext]
structure Cube (d : ℕ) where
  /-- The center of the cube in $\mathbb{R}^d$. -/
  c : EuclideanSpace ℝ (Fin d)
  /-- The side length of the cube. -/
  ℓ : ℝ
  /-- Positivity of the side length. -/
  ℓ_pos : 0 < ℓ

section CubeGeometry

variable {d : ℕ}

/-- The side length of an axis-parallel cube is nonnegative. -/
theorem Cube.ℓ_nonneg (Q : Cube d) : 0 ≤ Q.ℓ := Q.ℓ_pos.le

/-- The side length of an axis-parallel cube is nonzero. -/
theorem Cube.ℓ_ne_zero (Q : Cube d) : Q.ℓ ≠ 0 := Q.ℓ_pos.ne'

/-- Half the side length of an axis-parallel cube is positive. -/
theorem Cube.half_ℓ_pos (Q : Cube d) : 0 < Q.ℓ / 2 := half_pos Q.ℓ_pos

/-- Half the side length of an axis-parallel cube is nonnegative. -/
theorem Cube.half_ℓ_nonneg (Q : Cube d) : 0 ≤ Q.ℓ / 2 := Q.half_ℓ_pos.le

/-- The closed subset $\{x \in \mathbb{R}^d : \forall i, |x_i - c_i| \le \ell / 2\}$ represented by
an axis-parallel cube `Q`. -/
def Cube.toSet (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i - Q.c i| ≤ Q.ℓ / 2}

/-- Unfolding identity for `Cube.toSet`. -/
theorem Cube.toSet_def (Q : Cube d) :
    Q.toSet = {x | ∀ i : Fin d, |x i - Q.c i| ≤ Q.ℓ / 2} :=
  rfl

@[simp, grind =]
theorem Cube.mem_toSet {Q : Cube d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ Q.toSet ↔ ∀ i : Fin d, |x i - Q.c i| ≤ Q.ℓ / 2 :=
  Iff.rfl

/-- An axis-parallel cube is the preimage under `WithLp.ofLp` of the sup-norm closed ball of
radius `Q.ℓ / 2` centered at `WithLp.ofLp Q.c`. -/
theorem Cube.toSet_eq_preimage_ofLp_closedBall (Q : Cube d) :
    Q.toSet = ofLp ⁻¹' closedBall (ofLp Q.c) (Q.ℓ / 2) := by
  ext x
  simp only [Cube.mem_toSet, mem_preimage, mem_closedBall, dist_pi_le_iff Q.half_ℓ_nonneg,
    Real.dist_eq]

/-- An axis-parallel cube is the preimage under `EuclideanSpace.equiv (Fin d) ℝ` of the sup-norm
closed ball of radius `Q.ℓ / 2` centered at `EuclideanSpace.equiv (Fin d) ℝ Q.c`. -/
theorem Cube.toSet_eq_preimage_equiv_closedBall (Q : Cube d) :
    Q.toSet =
      EuclideanSpace.equiv (Fin d) ℝ ⁻¹'
        closedBall (EuclideanSpace.equiv (Fin d) ℝ Q.c) (Q.ℓ / 2) :=
  Q.toSet_eq_preimage_ofLp_closedBall

/-- An axis-parallel cube is the preimage under `WithLp.ofLp` of the product of closed intervals
`[c_i - ℓ/2, c_i + ℓ/2]`. -/
theorem Cube.toSet_eq_preimage_pi_Icc (Q : Cube d) :
    Q.toSet = ofLp ⁻¹' univ.pi (fun i : Fin d ↦ Icc (Q.c i - Q.ℓ / 2) (Q.c i + Q.ℓ / 2)) := by
  ext x
  simp only [Cube.mem_toSet, mem_preimage, mem_univ_pi, mem_Icc]
  refine forall_congr' fun i ↦ ?_
  change |x i - Q.c i| ≤ Q.ℓ / 2 ↔ Q.c i - Q.ℓ / 2 ≤ x i ∧ x i ≤ Q.c i + Q.ℓ / 2
  rw [abs_sub_le_iff]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem Cube.center_mem_toSet (Q : Cube d) : Q.c ∈ Q.toSet := fun _ ↦ by
  simp [Q.half_ℓ_nonneg]

/-- Every axis-parallel cube is nonempty. -/
theorem Cube.toSet_nonempty (Q : Cube d) : Q.toSet.Nonempty := ⟨Q.c, Q.center_mem_toSet⟩

/-- The underlying set of an axis-parallel cube is closed. -/
theorem Cube.isClosed_toSet (Q : Cube d) : IsClosed Q.toSet := by
  rw [Q.toSet_eq_preimage_ofLp_closedBall]
  exact isClosed_closedBall.preimage (PiLp.continuous_ofLp 2 _)

/-- Every point of `Q.toSet` lies within Euclidean distance `√d * (Q.ℓ / 2)` of `Q.c`. -/
theorem Cube.dist_center_le_of_mem {Q : Cube d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Q.toSet) : dist x Q.c ≤ Real.sqrt d * (Q.ℓ / 2) := by
  have hx' : x ∈ ofLp ⁻¹' closedBall (ofLp Q.c) (Q.ℓ / 2) := by
    rwa [← Q.toSet_eq_preimage_ofLp_closedBall]
  simpa [Fintype.card_fin] using PiLp.preimage_ofLp_closedBall_subset_closedBall Q.c (Q.ℓ / 2) hx'

/-- The Euclidean closed ball of radius `Q.ℓ / 2` around `Q.c` is contained in `Q.toSet`. -/
theorem Cube.closedBall_subset_toSet (Q : Cube d) : closedBall Q.c (Q.ℓ / 2) ⊆ Q.toSet := by
  rw [Q.toSet_eq_preimage_ofLp_closedBall]
  exact PiLp.closedBall_subset_preimage_ofLp_closedBall Q.c (Q.ℓ / 2)

/-- The underlying set of an axis-parallel cube is contained in the Euclidean closed ball of radius
`√d * (Q.ℓ / 2)` around its center. -/
theorem Cube.toSet_subset_closedBall (Q : Cube d) :
    Q.toSet ⊆ closedBall Q.c (Real.sqrt d * (Q.ℓ / 2)) := fun _ hx ↦
  Q.dist_center_le_of_mem hx

/-- The underlying set of an axis-parallel cube is bounded. -/
theorem Cube.isBounded_toSet (Q : Cube d) : Bornology.IsBounded Q.toSet :=
  isBounded_closedBall.subset Q.toSet_subset_closedBall

/-- The underlying set of an axis-parallel cube is compact. -/
theorem Cube.isCompact_toSet (Q : Cube d) : IsCompact Q.toSet :=
  Metric.isCompact_of_isClosed_isBounded Q.isClosed_toSet Q.isBounded_toSet

/-- The underlying set of an axis-parallel cube is Borel measurable. -/
@[measurability]
theorem Cube.measurableSet_toSet (Q : Cube d) : MeasurableSet Q.toSet :=
  Q.isClosed_toSet.measurableSet

/-- The topological interior of `Q.toSet` is the open cube
`{x | ∀ i, |x i - Q.c i| < Q.ℓ / 2}`. -/
theorem Cube.interior_toSet (Q : Cube d) :
    interior Q.toSet = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i - Q.c i| < Q.ℓ / 2} := by
  let h := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hpre : Q.toSet = h ⁻¹' univ.pi (fun i : Fin d ↦ Icc (Q.c i - Q.ℓ / 2) (Q.c i + Q.ℓ / 2)) :=
    Q.toSet_eq_preimage_pi_Icc
  rw [hpre, ← h.preimage_interior, interior_pi_set finite_univ]
  ext x
  simp only [mem_preimage, mem_univ_pi, interior_Icc, mem_Ioo, mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  change Q.c i - Q.ℓ / 2 < x i ∧ x i < Q.c i + Q.ℓ / 2 ↔ |x i - Q.c i| < Q.ℓ / 2
  rw [abs_sub_lt_iff]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem map_toLp_symm_volume_fin (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm =
      (1 : ℝ≥0∞) • volume := by
  rw [one_smul]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).map_eq

/-- The Lebesgue volume of an axis-parallel cube `Q` in $\mathbb{R}^d$ equals `ℓ^d`. -/
theorem Cube.volume_toSet (Q : Cube d) : volume Q.toSet = ENNReal.ofReal (Q.ℓ ^ d) := by
  rw [Q.toSet_eq_preimage_ofLp_closedBall,
    EuclideanSpace.measure_preimage_ofLp_closedBall (map_toLp_symm_volume_fin d)
      (ofLp Q.c) Q.half_ℓ_nonneg]
  simp [Fintype.card_fin, mul_div_cancel₀ _ (two_ne_zero' ℝ)]

/-- The real-valued Lebesgue volume of an axis-parallel cube `Q` in $\mathbb{R}^d$ equals `ℓ^d`. -/
@[simp]
theorem Cube.volumeReal_toSet (Q : Cube d) : volume.real Q.toSet = Q.ℓ ^ d := by
  rw [measureReal_def, Q.volume_toSet, ENNReal.toReal_ofReal (pow_nonneg Q.ℓ_nonneg d)]

/-- Every axis-parallel cube has strictly positive Lebesgue measure. -/
theorem Cube.volume_toSet_pos (Q : Cube d) : 0 < volume Q.toSet := by
  rw [Q.volume_toSet]
  exact ENNReal.ofReal_pos.2 (pow_pos Q.ℓ_pos d)

/-- Every axis-parallel cube has nonzero Lebesgue measure. -/
theorem Cube.volume_toSet_ne_zero (Q : Cube d) : volume Q.toSet ≠ 0 := Q.volume_toSet_pos.ne'

/-- Every axis-parallel cube has finite Lebesgue measure. -/
theorem Cube.volume_toSet_lt_top (Q : Cube d) : volume Q.toSet < ∞ := by
  rw [Q.volume_toSet]
  exact ENNReal.ofReal_lt_top

/-- The Lebesgue measure of an axis-parallel cube is not `∞`. -/
theorem Cube.volume_toSet_ne_top (Q : Cube d) : volume Q.toSet ≠ ∞ := Q.volume_toSet_lt_top.ne

/-- Coordinatewise characterization of inclusion between axis-parallel cubes. -/
theorem Cube.toSet_subset_toSet_iff {Q₁ Q₂ : Cube d} :
    Q₁.toSet ⊆ Q₂.toSet ↔ ∀ i : Fin d, |Q₁.c i - Q₂.c i| + Q₁.ℓ / 2 ≤ Q₂.ℓ / 2 := by
  refine ⟨fun h i ↦ ?_, fun h x hx i ↦ ?_⟩
  · classical
    let xPos : EuclideanSpace ℝ (Fin d) :=
      toLp 2 fun j ↦ if j = i then Q₁.c i + Q₁.ℓ / 2 else Q₁.c j
    let xNeg : EuclideanSpace ℝ (Fin d) :=
      toLp 2 fun j ↦ if j = i then Q₁.c i - Q₁.ℓ / 2 else Q₁.c j
    have hxPos : xPos ∈ Q₁.toSet := fun j ↦ by
      simp only [xPos]
      split_ifs with hji
      · subst hji; simp [abs_of_pos Q₁.half_ℓ_pos]
      · simp [Q₁.half_ℓ_nonneg]
    have hxNeg : xNeg ∈ Q₁.toSet := fun j ↦ by
      simp only [xNeg]
      split_ifs with hji
      · subst hji
        rw [show Q₁.c j - Q₁.ℓ / 2 - Q₁.c j = -(Q₁.ℓ / 2) by ring, abs_neg,
          abs_of_pos Q₁.half_ℓ_pos]
      · simp [Q₁.half_ℓ_nonneg]
    have h₁ := h hxPos i
    have h₂ := h hxNeg i
    simp only [xPos, xNeg, ↓reduceIte] at h₁ h₂
    rw [abs_le] at h₁ h₂
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith
  · calc |x i - Q₂.c i| = |(x i - Q₁.c i) + (Q₁.c i - Q₂.c i)| := by ring_nf
      _ ≤ |x i - Q₁.c i| + |Q₁.c i - Q₂.c i| := abs_add_le _ _
      _ ≤ Q₁.ℓ / 2 + |Q₁.c i - Q₂.c i| := add_le_add_left (hx i) _
      _ = |Q₁.c i - Q₂.c i| + Q₁.ℓ / 2 := add_comm _ _
      _ ≤ Q₂.ℓ / 2 := h i

/-- In positive dimension, cube inclusion implies monotonicity of side lengths. -/
theorem Cube.ℓ_le_of_toSet_subset [NeZero d] {Q₁ Q₂ : Cube d} (h : Q₁.toSet ⊆ Q₂.toSet) :
    Q₁.ℓ ≤ Q₂.ℓ := by
  have hi := Cube.toSet_subset_toSet_iff.1 h ⟨0, NeZero.pos d⟩
  linarith [abs_nonneg (Q₁.c ⟨0, NeZero.pos d⟩ - Q₂.c ⟨0, NeZero.pos d⟩)]

/-- Coordinatewise distance bound by Euclidean distance on `EuclideanSpace ℝ (Fin d)`. -/
theorem abs_sub_apply_le_dist (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - y i| ≤ dist x y :=
  (dist_le_pi_dist (ofLp x) (ofLp y) i).trans (PiLp.dist_ofLp_le x y)

/-- Coordinatewise absolute value bound by Euclidean norm on `EuclideanSpace ℝ (Fin d)`. -/
theorem abs_apply_le_norm (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa using abs_sub_apply_le_dist x 0 i

/-! ### Reference unit cube, concentric exhaustion, and dilations -/

/-- The standard unit cube $Q_0 = Q(0, 1)$ centered at the origin with side length $1$. -/
def unitCube (d : ℕ) : Cube d := ⟨0, 1, by exact one_pos⟩

@[simp]
theorem unitCube_c : (unitCube d).c = 0 := rfl

@[simp]
theorem unitCube_ℓ : (unitCube d).ℓ = 1 := rfl

theorem mem_unitCube_toSet {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (unitCube d).toSet ↔ ∀ i : Fin d, |x i| ≤ 1 / 2 := by
  simp [unitCube]

@[simp]
theorem volume_unitCube_toSet : volume (unitCube d).toSet = 1 := by
  simp [(unitCube d).volume_toSet]

/-- The $k$-th concentric cube $Q(0, k + 1)$ centered at the origin with side length $k + 1$. -/
def concentricCube (d : ℕ) (k : ℕ) : Cube d := ⟨0, (k : ℝ) + 1, by positivity⟩

@[simp]
theorem concentricCube_c (k : ℕ) : (concentricCube d k).c = 0 := rfl

@[simp]
theorem concentricCube_ℓ (k : ℕ) : (concentricCube d k).ℓ = (k : ℝ) + 1 := rfl

@[simp]
theorem concentricCube_zero : concentricCube d 0 = unitCube d := by
  ext <;> simp [concentricCube, unitCube]

/-- The concentric cubes `concentricCube d k` are monotone with respect to `k`. -/
theorem concentricCube_mono {k m : ℕ} (hkm : k ≤ m) :
    (concentricCube d k).toSet ⊆ (concentricCube d m).toSet := by
  rw [Cube.toSet_subset_toSet_iff]
  intro i
  have hk : (k : ℝ) ≤ m := Nat.cast_le.2 hkm
  simp only [concentricCube_c, sub_self, abs_zero, zero_add, concentricCube_ℓ]
  linarith

/-- Each concentric cube lies inside the interior of the next concentric cube. -/
theorem concentricCube_subset_interior_succ (k : ℕ) :
    (concentricCube d k).toSet ⊆ interior (concentricCube d (k + 1)).toSet := by
  rw [(concentricCube d (k + 1)).interior_toSet]
  intro x hx i
  have hxi : |x i - (concentricCube d k).c i| ≤ (concentricCube d k).ℓ / 2 := hx i
  simp only [concentricCube_c, concentricCube_ℓ, PiLp.zero_apply, sub_zero, Nat.cast_add,
    Nat.cast_one] at hxi ⊢
  linarith

/-- The concentric cubes `concentricCube d k` exhaust $\mathbb{R}^d$. -/
theorem iUnion_concentricCube_toSet :
    (⋃ k : ℕ, (concentricCube d k).toSet) = (univ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨⌈2 * ‖x‖⌉₊, fun i ↦ ?_⟩
  simp only [concentricCube_c, concentricCube_ℓ]
  have h1 : |x i| ≤ ‖x‖ := abs_apply_le_norm x i
  have h2 : 2 * ‖x‖ ≤ (⌈2 * ‖x‖⌉₊ : ℝ) := Nat.le_ceil _
  change |x i - (0 : EuclideanSpace ℝ (Fin d)) i| ≤ ((⌈2 * ‖x‖⌉₊ : ℝ) + 1) / 2
  rw [PiLp.zero_apply, sub_zero]
  linarith

/-- Every axis-parallel cube is contained in `concentricCube d k` for sufficiently large `k`. -/
theorem Cube.exists_toSet_subset_concentricCube (Q : Cube d) :
    ∃ k : ℕ, Q.toSet ⊆ (concentricCube d k).toSet := by
  refine ⟨⌈2 * ‖Q.c‖ + Q.ℓ⌉₊, ?_⟩
  rw [Cube.toSet_subset_toSet_iff]
  intro i
  simp only [concentricCube_c, concentricCube_ℓ]
  change |Q.c i - (0 : EuclideanSpace ℝ (Fin d)) i| + Q.ℓ / 2 ≤ ((⌈2 * ‖Q.c‖ + Q.ℓ⌉₊ : ℝ) + 1) / 2
  have hc : |Q.c i| ≤ ‖Q.c‖ := abs_apply_le_norm Q.c i
  have hceil : 2 * ‖Q.c‖ + Q.ℓ ≤ (⌈2 * ‖Q.c‖ + Q.ℓ⌉₊ : ℝ) := Nat.le_ceil _
  rw [PiLp.zero_apply, sub_zero]
  linarith

/-- Concentric dilation $\alpha Q = Q(c, \alpha \ell)$ of an axis-parallel cube `Q` by a positive
factor `α > 0`. -/
def Cube.dilate (Q : Cube d) (α : ℝ) (hα : 0 < α) : Cube d :=
  ⟨Q.c, α * Q.ℓ, by exact mul_pos hα Q.ℓ_pos⟩

@[simp]
theorem Cube.dilate_c (Q : Cube d) (α : ℝ) (hα : 0 < α) : (Q.dilate α hα).c = Q.c := rfl

@[simp]
theorem Cube.dilate_ℓ (Q : Cube d) (α : ℝ) (hα : 0 < α) : (Q.dilate α hα).ℓ = α * Q.ℓ := rfl

@[simp]
theorem Cube.dilate_one (Q : Cube d) : Q.dilate 1 one_pos = Q := by ext <;> simp

/-- Iterated concentric dilation multiplies scale factors. -/
theorem Cube.dilate_dilate (Q : Cube d) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (Q.dilate α hα).dilate β hβ = Q.dilate (β * α) (mul_pos hβ hα) := by
  ext <;> simp [mul_assoc]

/-- Volume scaling formula for a dilated cube `α Q`. -/
theorem Cube.volume_dilate_toSet (Q : Cube d) {α : ℝ} (hα : 0 < α) :
    volume (Q.dilate α hα).toSet = ENNReal.ofReal (α ^ d) * volume Q.toSet := by
  rw [(Q.dilate α hα).volume_toSet, Q.volume_toSet, Cube.dilate_ℓ, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg hα.le d)]

/-- Concentric dilations are monotone in the dilation factor. -/
theorem Cube.dilate_mono (Q : Cube d) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β) :
    (Q.dilate α hα).toSet ⊆ (Q.dilate β hβ).toSet := by
  rw [Cube.toSet_subset_toSet_iff]
  intro i
  simp only [Cube.dilate_c, sub_self, abs_zero, zero_add, Cube.dilate_ℓ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαβ Q.ℓ_nonneg) zero_le_two

/-- A cube is contained in any concentric dilate with factor `α ≥ 1`. -/
theorem Cube.toSet_subset_dilate_of_one_le (Q : Cube d) {α : ℝ} (hα : 0 < α) (hα1 : 1 ≤ α) :
    Q.toSet ⊆ (Q.dilate α hα).toSet := by
  simpa using Q.dilate_mono one_pos hα hα1

/-- A cube is contained in the topological interior of any concentric dilate with factor `α > 1`. -/
theorem Cube.toSet_subset_interior_dilate_of_one_lt (Q : Cube d) {α : ℝ} (hα : 0 < α)
    (hα1 : 1 < α) : Q.toSet ⊆ interior (Q.dilate α hα).toSet := by
  rw [(Q.dilate α hα).interior_toSet]
  intro x hx i
  calc |x i - Q.c i| ≤ Q.ℓ / 2 := hx i
    _ < α * Q.ℓ / 2 := by
      have : Q.ℓ < α * Q.ℓ := lt_mul_of_one_lt_left Q.ℓ_pos hα1
      linarith

/-- Any point outside `α Q` lies at Euclidean distance at least `α * (Q.ℓ / 2)` from `Q.c`. -/
theorem Cube.mul_half_ℓ_le_dist_center_of_notMem_dilate {Q : Cube d} {α : ℝ} {hα : 0 < α}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ (Q.dilate α hα).toSet) :
    α * (Q.ℓ / 2) ≤ dist Q.c y := by
  simp only [Cube.mem_toSet, Cube.dilate_c, Cube.dilate_ℓ, not_forall, not_le] at hy
  obtain ⟨i, hi⟩ := hy
  calc α * (Q.ℓ / 2) = α * Q.ℓ / 2 := by ring
    _ ≤ |y i - Q.c i| := hi.le
    _ = |Q.c i - y i| := abs_sub_comm _ _
    _ ≤ dist Q.c y := abs_sub_apply_le_dist Q.c y i

/-- Separation bound between `Q` and the complement of `α Q` for `α ≥ 1`: every `x ∈ Q` and
`y ∉ α Q` satisfy `(α - 1) * (Q.ℓ / 2) ≤ dist x y`. -/
theorem Cube.sub_one_mul_half_ℓ_le_dist_of_notMem_dilate {Q : Cube d} {α : ℝ} {hα : 0 < α}
    (_hα1 : 1 ≤ α) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Q.toSet)
    (hy : y ∉ (Q.dilate α hα).toSet) :
    (α - 1) * (Q.ℓ / 2) ≤ dist x y := by
  simp only [Cube.mem_toSet, Cube.dilate_c, Cube.dilate_ℓ, not_forall, not_le] at hy
  obtain ⟨i, hi⟩ := hy
  have hxi : |x i - Q.c i| ≤ Q.ℓ / 2 := hx i
  have htri : |y i - Q.c i| - |x i - Q.c i| ≤ |x i - y i| := by
    calc |y i - Q.c i| - |x i - Q.c i|
        = |(y i - x i) + (x i - Q.c i)| - |x i - Q.c i| := by ring_nf
      _ ≤ |y i - x i| + |x i - Q.c i| - |x i - Q.c i| :=
          sub_le_sub_right (abs_add_le _ _) _
      _ = |x i - y i| := by rw [add_sub_cancel_right, abs_sub_comm]
  calc (α - 1) * (Q.ℓ / 2) = α * Q.ℓ / 2 - Q.ℓ / 2 := by ring
    _ ≤ |y i - Q.c i| - |x i - Q.c i| := sub_le_sub hi.le hxi
    _ ≤ |x i - y i| := htri
    _ ≤ dist x y := abs_sub_apply_le_dist x y i

/-- Any point outside the double `2Q` lies at Euclidean distance at least `Q.ℓ` from `Q.c`. -/
theorem Cube.ℓ_le_dist_center_of_notMem_dilate_two {Q : Cube d} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ (Q.dilate 2 two_pos).toSet) : Q.ℓ ≤ dist Q.c y := by
  have h := Cube.mul_half_ℓ_le_dist_center_of_notMem_dilate hy
  linarith

/-- Any point outside the double `2Q` lies at Euclidean distance at least `Q.ℓ / 2` from `Q.c`. -/
theorem Cube.half_ℓ_le_dist_center_of_notMem_dilate_two {Q : Cube d}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ (Q.dilate 2 two_pos).toSet) :
    Q.ℓ / 2 ≤ dist Q.c y := by
  linarith [Cube.ℓ_le_dist_center_of_notMem_dilate_two hy, Q.half_ℓ_pos]

/-- Separation between a cube `Q` and the complement of its double `2Q`: every `x ∈ Q` and
`y ∉ 2Q` satisfy `Q.ℓ / 2 ≤ dist x y`. -/
theorem Cube.half_ℓ_le_dist_of_notMem_dilate_two {Q : Cube d}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Q.toSet)
    (hy : y ∉ (Q.dilate 2 two_pos).toSet) : Q.ℓ / 2 ≤ dist x y := by
  have h := Cube.sub_one_mul_half_ℓ_le_dist_of_notMem_dilate one_le_two hx hy
  linarith

/-- The dyadic dilations `2^k Q` of any cube `Q` exhaust $\mathbb{R}^d$. -/
theorem Cube.iUnion_dilate_two_pow_toSet (Q : Cube d) :
    (⋃ k : ℕ, (Q.dilate (2 ^ k) (by positivity)).toSet) =
      (univ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
  let M := ⌈2 * dist x Q.c / Q.ℓ⌉₊
  refine ⟨M, fun i ↦ ?_⟩
  simp only [Cube.dilate_c, Cube.dilate_ℓ]
  have hpow : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self.le
  have hM : 2 * dist x Q.c / Q.ℓ ≤ M := Nat.le_ceil _
  have hdist : |x i - Q.c i| ≤ dist x Q.c := abs_sub_apply_le_dist x Q.c i
  have hmul : 2 * dist x Q.c ≤ (2 : ℝ) ^ M * Q.ℓ :=
    (div_le_iff₀ Q.ℓ_pos).1 (hM.trans hpow)
  linarith

end CubeGeometry

/-! ### Cube averages, infimal oscillations, and homogeneous $\mathrm{BMO}(\mathbb{R}^d)$ -/

/-- The standard integral average $f_Q = \frac{1}{|Q|} \int_Q f(x)\,dx$ of `f` over an
axis-parallel cube `Q`. -/
noncomputable def cubeAvg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) : ℝ :=
  ⨍ x in Q.toSet, f x ∂volume

/-- The infimal $L^1$ mean oscillation
$\|f\|_Q = \inf_{b \in \mathbb{R}} \frac{1}{|Q|} \int_Q |f(x) - b|\,dx$ of `f` over an
axis-parallel cube `Q`, valued in `ℝ≥0∞`. -/
noncomputable def cubeOsc {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) : ℝ≥0∞ :=
  ⨅ b : ℝ, ⨍⁻ x in Q.toSet, ‖f x - b‖ₑ ∂volume

/-- The homogeneous cube $\mathrm{BMO}(\mathbb{R}^d)$ seminorm
$\|f\|_{\mathrm{BMO}} = \sup_{Q \subset \mathbb{R}^d} \|f\|_Q$, valued in `ℝ≥0∞`. -/
noncomputable def cubeBMOSeminorm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ Q : Cube d, cubeOsc f Q

/-- Membership in the homogeneous space $\mathrm{BMO}(\mathbb{R}^d)$: local integrability with
respect to Lebesgue measure together with finiteness of `cubeBMOSeminorm`. -/
def MemCubeBMO {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ cubeBMOSeminorm f < ∞

section HomogeneousBMO

variable {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Unfolding identity for `cubeAvg`. -/
theorem cubeAvg_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeAvg f Q = ⨍ x in Q.toSet, f x ∂volume := rfl

/-- `cubeAvg` depends only on the restricted almost-everywhere class of `f` on `Q.toSet`. -/
theorem cubeAvg_congr_ae_restrict {Q : Cube d} (h : f =ᵐ[volume.restrict Q.toSet] g) :
    cubeAvg f Q = cubeAvg g Q := average_congr h

/-- `cubeAvg` depends only on the Lebesgue almost-everywhere class of `f`. -/
theorem cubeAvg_congr_ae (h : f =ᵐ[volume] g) (Q : Cube d) :
    cubeAvg f Q = cubeAvg g Q :=
  cubeAvg_congr_ae_restrict (ae_restrict_of_ae h)

@[simp]
theorem cubeAvg_const (b : ℝ) (Q : Cube d) : cubeAvg (fun _ ↦ b) Q = b :=
  setAverage_const Q.volume_toSet_ne_zero Q.volume_toSet_ne_top b

@[simp]
theorem cubeAvg_zero (Q : Cube d) : cubeAvg (0 : EuclideanSpace ℝ (Fin d) → ℝ) Q = 0 :=
  cubeAvg_const 0 Q

/-- Linearity of `cubeAvg` under addition of integrable functions on `Q`. -/
theorem cubeAvg_add {Q : Cube d} (hf : IntegrableOn f Q.toSet volume)
    (hg : IntegrableOn g Q.toSet volume) :
    cubeAvg (f + g) Q = cubeAvg f Q + cubeAvg g Q :=
  average_add hf hg

/-- Shifting an integrable function by a constant shifts its cube average by the same constant. -/
theorem cubeAvg_add_const {Q : Cube d} (hf : IntegrableOn f Q.toSet volume) (b : ℝ) :
    cubeAvg (fun x ↦ f x + b) Q = cubeAvg f Q + b := by
  have hb : IntegrableOn (fun _ ↦ b) Q.toSet volume := integrableOn_const Q.volume_toSet_ne_top
  change cubeAvg (f + fun _ ↦ b) Q = cubeAvg f Q + b
  rw [cubeAvg_add hf hb, cubeAvg_const]

@[simp]
theorem cubeAvg_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeAvg (c • f) Q = c * cubeAvg f Q :=
  average_const_mul (volume.restrict Q.toSet) c f

@[simp]
theorem cubeAvg_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeAvg (-f) Q = -cubeAvg f Q := by
  simpa using cubeAvg_const_smul (-1 : ℝ) f Q

/-- Linearity of `cubeAvg` under subtraction of integrable functions on `Q`. -/
theorem cubeAvg_sub {Q : Cube d} (hf : IntegrableOn f Q.toSet volume)
    (hg : IntegrableOn g Q.toSet volume) :
    cubeAvg (f - g) Q = cubeAvg f Q - cubeAvg g Q := by
  rw [sub_eq_add_neg, cubeAvg_add hf hg.neg, cubeAvg_neg, sub_eq_add_neg]

/-- Extended-norm triangle bound on a cube average: `‖f_Q‖ₑ ≤ ⨍⁻_Q ‖f‖ₑ`. -/
theorem enorm_cubeAvg_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    ‖cubeAvg f Q‖ₑ ≤ ⨍⁻ x in Q.toSet, ‖f x‖ₑ ∂volume :=
  TauCeti.enorm_setAverage_le_setLAverage volume f Q.toSet

/-- Unfolding identity for `cubeOsc`. -/
theorem cubeOsc_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeOsc f Q = ⨅ b : ℝ, ⨍⁻ x in Q.toSet, ‖f x - b‖ₑ ∂volume := rfl

/-- The infimal cube oscillation is bounded by the $L^1$ deviation from any constant `b`. -/
theorem cubeOsc_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) (b : ℝ) :
    cubeOsc f Q ≤ ⨍⁻ x in Q.toSet, ‖f x - b‖ₑ ∂volume := iInf_le _ b

/-- Lower-bound characterization of `cubeOsc`. -/
theorem le_cubeOsc_iff {Q : Cube d} {a : ℝ≥0∞} :
    a ≤ cubeOsc f Q ↔ ∀ b : ℝ, a ≤ ⨍⁻ x in Q.toSet, ‖f x - b‖ₑ ∂volume := le_iInf_iff

/-- `cubeOsc` depends only on the restricted almost-everywhere class of `f` on `Q.toSet`. -/
theorem cubeOsc_congr_ae_restrict {Q : Cube d} (h : f =ᵐ[volume.restrict Q.toSet] g) :
    cubeOsc f Q = cubeOsc g Q := by
  simp only [cubeOsc]
  refine iInf_congr fun b ↦ laverage_congr ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- `cubeOsc` depends only on the Lebesgue almost-everywhere class of `f`. -/
theorem cubeOsc_congr_ae (h : f =ᵐ[volume] g) (Q : Cube d) :
    cubeOsc f Q = cubeOsc g Q := cubeOsc_congr_ae_restrict (ae_restrict_of_ae h)

@[simp]
theorem cubeOsc_const (b : ℝ) (Q : Cube d) : cubeOsc (fun _ ↦ b) Q = 0 :=
  le_antisymm ((cubeOsc_le _ Q b).trans (by simp)) zero_le

@[simp]
theorem cubeOsc_zero (Q : Cube d) : cubeOsc (0 : EuclideanSpace ℝ (Fin d) → ℝ) Q = 0 :=
  cubeOsc_const 0 Q

@[simp]
theorem cubeOsc_add_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (Q : Cube d) :
    cubeOsc (fun x ↦ f x + c) Q = cubeOsc f Q := by
  simp only [cubeOsc]
  refine (Equiv.addRight (-c)).iInf_congr fun b ↦ ?_
  simp only [Equiv.coe_addRight]
  refine laverage_congr (.of_forall fun x ↦ ?_)
  ring_nf

@[simp]
theorem cubeOsc_sub_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (Q : Cube d) :
    cubeOsc (fun x ↦ f x - c) Q = cubeOsc f Q := by
  simp [sub_eq_add_neg]

/-- Adding an a.e.-constant offset on `Q` preserves `cubeOsc`. -/
theorem cubeOsc_congr_add_const_ae {Q : Cube d} {c : ℝ}
    (h : ∀ᵐ x ∂volume.restrict Q.toSet, g x = f x + c) :
    cubeOsc g Q = cubeOsc f Q :=
  (cubeOsc_congr_ae_restrict h).trans (cubeOsc_add_const f c Q)

@[simp]
theorem cubeOsc_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeOsc (c • f) Q = ‖c‖ₑ * cubeOsc f Q := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hle : ∀ (a : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ), a ≠ 0 →
      ‖a‖ₑ * cubeOsc h Q ≤ cubeOsc (a • h) Q := by
    intro a h ha
    rw [cubeOsc]
    refine le_iInf fun b ↦ ?_
    calc ‖a‖ₑ * cubeOsc h Q
        ≤ ‖a‖ₑ * ⨍⁻ x in Q.toSet, ‖h x - a⁻¹ * b‖ₑ ∂volume :=
          mul_le_mul_right (cubeOsc_le h Q (a⁻¹ * b)) _
      _ = ⨍⁻ x in Q.toSet, ‖a‖ₑ * ‖h x - a⁻¹ * b‖ₑ ∂volume :=
          (TauCeti.laverage_const_mul eNorm_ne_top _).symm
      _ = ⨍⁻ x in Q.toSet, ‖(a • h) x - b‖ₑ ∂volume := by
          refine laverage_congr (.of_forall fun x ↦ ?_)
          change ‖a‖ₑ * ‖h x - a⁻¹ * b‖ₑ = ‖a * h x - b‖ₑ
          rw [← eNorm_mul, mul_sub, mul_inv_cancel_left₀ ha]
  refine le_antisymm ?_ (hle c f hc)
  have hinv := hle c⁻¹ (c • f) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc] at hinv
  have hmul := mul_le_mul_right hinv ‖c‖ₑ
  rwa [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul] at hmul

@[simp]
theorem cubeOsc_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeOsc (-f) Q = cubeOsc f Q := by
  simpa using cubeOsc_const_smul (-1 : ℝ) f Q

/-- Subadditivity of `cubeOsc` on a cube `Q`. -/
theorem cubeOsc_add_le {Q : Cube d} (hf : AEStronglyMeasurable f (volume.restrict Q.toSet))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeOsc (f + g) Q ≤ cubeOsc f Q + cubeOsc g Q := by
  by_cases htop : cubeOsc f Q + cubeOsc g Q = ∞
  · rw [htop]; exact le_top
  rw [ENNReal.add_eq_top, not_or] at htop
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨b₁, hb₁⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right htop.1 hε2.ne')
  obtain ⟨b₂, hb₂⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right htop.2 hε2.ne')
  calc cubeOsc (f + g) Q
      ≤ ⨍⁻ x in Q.toSet, ‖(f + g) x - (b₁ + b₂)‖ₑ ∂volume := cubeOsc_le (f + g) Q (b₁ + b₂)
    _ ≤ ⨍⁻ x in Q.toSet, (‖f x - b₁‖ₑ + ‖g x - b₂‖ₑ) ∂volume := by
        refine setLAverage_mono_ae Q.toSet (.of_forall fun x ↦ ?_)
        change ‖f x + g x - (b₁ + b₂)‖ₑ ≤ ‖f x - b₁‖ₑ + ‖g x - b₂‖ₑ
        rw [add_sub_add_comm]
        exact eNorm_add_le _ _
    _ = (⨍⁻ x in Q.toSet, ‖f x - b₁‖ₑ ∂volume) + ⨍⁻ x in Q.toSet, ‖g x - b₂‖ₑ ∂volume := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq,
          lintegral_add_left' (f := fun x ↦ ‖f x - b₁‖ₑ) (hf.sub aestronglyMeasurable_const).eNorm,
          ENNReal.add_div]
    _ ≤ (cubeOsc f Q + (ε : ℝ≥0∞) / 2) + (cubeOsc g Q + (ε : ℝ≥0∞) / 2) :=
        add_le_add hb₁.le hb₂.le
    _ = cubeOsc f Q + cubeOsc g Q + ε := by
        calc (cubeOsc f Q + (ε : ℝ≥0∞) / 2) + (cubeOsc g Q + (ε : ℝ≥0∞) / 2)
            = cubeOsc f Q + cubeOsc g Q + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ac_rfl
          _ = cubeOsc f Q + cubeOsc g Q + ε := by rw [ENNReal.add_halves]

/-- Subadditivity of `cubeOsc` for differences. -/
theorem cubeOsc_sub_le {Q : Cube d} (hf : AEStronglyMeasurable f (volume.restrict Q.toSet))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeOsc (f - g) Q ≤ cubeOsc f Q + cubeOsc g Q := by
  simpa [sub_eq_add_neg] using cubeOsc_add_le hf (-g)

/-- The infimal cube oscillation is at most the centered mean oscillation about `cubeAvg f Q`. -/
theorem cubeOsc_le_setLAverage_sub_cubeAvg (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeOsc f Q ≤ ⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ∂volume :=
  cubeOsc_le f Q (cubeAvg f Q)

/-- The centered mean oscillation about `cubeAvg f Q` is at most twice the infimal oscillation
`cubeOsc f Q` for any integrable function on `Q`. -/
theorem setLAverage_sub_cubeAvg_le_two_mul_cubeOsc {Q : Cube d}
    (hf : IntegrableOn f Q.toSet volume) :
    (⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ∂volume) ≤ 2 * cubeOsc f Q := by
  have hle : ∀ b : ℝ,
      (⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ∂volume) ≤
        2 * ⨍⁻ x in Q.toSet, ‖f x - b‖ₑ ∂volume :=
    fun b ↦ TauCeti.setLAverage_enorm_sub_setAverage_le hf b
  rw [mul_comm (2 : ℝ≥0∞),
    ← ENNReal.div_le_iff_le_mul (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
  exact le_cubeOsc_iff.2 fun b ↦
    (ENNReal.div_le_iff_le_mul (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)).2
      (by simpa [mul_comm] using hle b)

/-- Unfolding identity for `cubeBMOSeminorm`. -/
theorem cubeBMOSeminorm_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm f = ⨆ Q : Cube d, cubeOsc f Q := rfl

/-- On every cube `Q`, `cubeOsc f Q ≤ cubeBMOSeminorm f`. -/
theorem cubeOsc_le_cubeBMOSeminorm (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeOsc f Q ≤ cubeBMOSeminorm f := le_iSup (cubeOsc f) Q

/-- Upper-bound characterization of `cubeBMOSeminorm`. -/
theorem cubeBMOSeminorm_le_iff {a : ℝ≥0∞} :
    cubeBMOSeminorm f ≤ a ↔ ∀ Q : Cube d, cubeOsc f Q ≤ a := iSup_le_iff

/-- `cubeBMOSeminorm` depends only on the Lebesgue almost-everywhere class of `f`. -/
theorem cubeBMOSeminorm_congr_ae (h : f =ᵐ[volume] g) :
    cubeBMOSeminorm f = cubeBMOSeminorm g := iSup_congr fun Q ↦ cubeOsc_congr_ae h Q

@[simp]
theorem cubeBMOSeminorm_const (b : ℝ) :
    cubeBMOSeminorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ b) = 0 := by simp [cubeBMOSeminorm]

@[simp]
theorem cubeBMOSeminorm_zero :
    cubeBMOSeminorm (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := cubeBMOSeminorm_const 0

@[simp]
theorem cubeBMOSeminorm_add_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    cubeBMOSeminorm (fun x ↦ f x + c) = cubeBMOSeminorm f :=
  iSup_congr fun Q ↦ cubeOsc_add_const f c Q

@[simp]
theorem cubeBMOSeminorm_sub_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    cubeBMOSeminorm (fun x ↦ f x - c) = cubeBMOSeminorm f :=
  iSup_congr fun Q ↦ cubeOsc_sub_const f c Q

@[simp]
theorem cubeBMOSeminorm_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm (c • f) = ‖c‖ₑ * cubeBMOSeminorm f := by
  simp only [cubeBMOSeminorm, cubeOsc_const_smul, ENNReal.mul_iSup]

@[simp]
theorem cubeBMOSeminorm_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm (-f) = cubeBMOSeminorm f := by
  simpa using cubeBMOSeminorm_const_smul (-1 : ℝ) f

/-- Subadditivity of `cubeBMOSeminorm` on almost-everywhere strongly measurable functions. -/
theorem cubeBMOSeminorm_add_le (hf : AEStronglyMeasurable f volume)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm (f + g) ≤ cubeBMOSeminorm f + cubeBMOSeminorm g :=
  cubeBMOSeminorm_le_iff.2 fun Q ↦
    (cubeOsc_add_le hf.restrict g).trans
      (add_le_add (cubeOsc_le_cubeBMOSeminorm f Q) (cubeOsc_le_cubeBMOSeminorm g Q))

/-- Subadditivity of `cubeBMOSeminorm` for differences. -/
theorem cubeBMOSeminorm_sub_le (hf : AEStronglyMeasurable f volume)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm (f - g) ≤ cubeBMOSeminorm f + cubeBMOSeminorm g := by
  simpa [sub_eq_add_neg] using cubeBMOSeminorm_add_le hf (-g)

/-- Essential supremum bound on `cubeBMOSeminorm`: `‖f‖_{BMO} ≤ ‖f‖_{L^∞}`, proven by testing
`cubeOsc` against the constant `0`. -/
theorem cubeBMOSeminorm_le_eLpNorm_top (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm f ≤ eLpNorm f ∞ volume := by
  refine cubeBMOSeminorm_le_iff.2 fun Q ↦ (cubeOsc_le f Q 0).trans ?_
  have hae : ∀ᵐ x ∂volume.restrict Q.toSet, ‖f x - 0‖ₑ ≤ eLpNorm f ∞ volume :=
    ae_restrict_of_ae (ae_le_eLpNormEssSup.mono fun x hx ↦ by
      simpa using hx.trans eLpNormEssSup_le_eLpNorm_top)
  exact (laverage_le_essSup _).trans (essSup_le_of_ae_le _ hae)

/-- Unfolding equivalence for `MemCubeBMO`. -/
theorem memCubeBMO_iff :
    MemCubeBMO f ↔ LocallyIntegrable f volume ∧ cubeBMOSeminorm f < ∞ := Iff.rfl

theorem MemCubeBMO.locallyIntegrable (hf : MemCubeBMO f) : LocallyIntegrable f volume := hf.1

/-- Every function in `MemCubeBMO` is integrable on every axis-parallel cube. -/
theorem MemCubeBMO.integrableOn_cube (hf : MemCubeBMO f) (Q : Cube d) :
    IntegrableOn f Q.toSet volume := hf.1.integrableOn_isCompact Q.isCompact_toSet

theorem MemCubeBMO.cubeBMOSeminorm_lt_top (hf : MemCubeBMO f) : cubeBMOSeminorm f < ∞ := hf.2

theorem MemCubeBMO.cubeBMOSeminorm_ne_top (hf : MemCubeBMO f) : cubeBMOSeminorm f ≠ ∞ := hf.2.ne

theorem MemCubeBMO.congr_ae (hf : MemCubeBMO f) (h : f =ᵐ[volume] g) : MemCubeBMO g :=
  ⟨hf.1.congr h, cubeBMOSeminorm_congr_ae h ▸ hf.2⟩

theorem memCubeBMO_const (b : ℝ) : MemCubeBMO (fun _ : EuclideanSpace ℝ (Fin d) ↦ b) :=
  ⟨locallyIntegrable_const b, by simp⟩

theorem memCubeBMO_zero : MemCubeBMO (0 : EuclideanSpace ℝ (Fin d) → ℝ) := memCubeBMO_const 0

theorem MemCubeBMO.const_smul (hf : MemCubeBMO f) (c : ℝ) : MemCubeBMO (c • f) :=
  ⟨hf.1.smul c, by rw [cubeBMOSeminorm_const_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

theorem MemCubeBMO.neg (hf : MemCubeBMO f) : MemCubeBMO (-f) :=
  ⟨hf.1.neg, by rw [cubeBMOSeminorm_neg]; exact hf.2⟩

theorem MemCubeBMO.add (hf : MemCubeBMO f) (hg : MemCubeBMO g) : MemCubeBMO (f + g) :=
  ⟨hf.1.add hg.1,
    (cubeBMOSeminorm_add_le hf.1.aestronglyMeasurable g).trans_lt
      (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

theorem MemCubeBMO.sub (hf : MemCubeBMO f) (hg : MemCubeBMO g) : MemCubeBMO (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Essentially bounded functions belong to `MemCubeBMO`. -/
theorem memCubeBMO_of_memLp_top (hf : MemLp f ∞ volume) : MemCubeBMO f :=
  ⟨hf.locallyIntegrable le_top,
    (cubeBMOSeminorm_le_eLpNorm_top f).trans_lt hf.eLpNorm_lt_top⟩

/-! ### Equivalence with `TauCeti.MemBMO` and `TauCeti.bmoSeminorm` -/

/-- Explicit dimensional constant bounding `cubeBMOSeminorm` by `TauCeti.bmoSeminorm`. -/
noncomputable def cubeToBallBMOConst (d : ℕ) : ℝ≥0 := ((2 * Real.sqrt d) ^ d).toNNReal

/-- Explicit dimensional constant bounding `TauCeti.bmoSeminorm` by `cubeBMOSeminorm`. -/
noncomputable def ballToCubeBMOConst (d : ℕ) : ℝ≥0 := (2 * Real.sqrt d ^ d).toNNReal

theorem cubeToBallBMOConst_pos [NeZero d] : 0 < cubeToBallBMOConst d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  exact Real.toNNReal_pos.2 (by positivity)

theorem ballToCubeBMOConst_pos : 0 < ballToCubeBMOConst d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [ballToCubeBMOConst]
  · have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    exact Real.toNNReal_pos.2 (by positivity)

/-- Upper bound on `cubeBMOSeminorm` in terms of the ball-based `TauCeti.bmoSeminorm`. -/
theorem cubeBMOSeminorm_le_bmoSeminorm [NeZero d] (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm f ≤ cubeToBallBMOConst d * TauCeti.bmoSeminorm f volume := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  refine cubeBMOSeminorm_le_iff.2 fun Q ↦ ?_
  set R := Real.sqrt d * Q.ℓ
  have hR : 0 < R := mul_pos hs Q.ℓ_pos
  have hQB : Q.toSet ⊆ ball Q.c R :=
    Q.toSet_subset_closedBall.trans <| closedBall_subset_ball <| by
      change Real.sqrt d * (Q.ℓ / 2) < Real.sqrt d * Q.ℓ
      nlinarith [Q.ℓ_pos]
  let Qbig : Cube d := Q.dilate (2 * Real.sqrt d) (by positivity)
  have hBQ : ball Q.c R ⊆ Qbig.toSet := by
    refine ball_subset_closedBall.trans ?_
    have : R = Qbig.ℓ / 2 := by simp only [Qbig, Cube.dilate_ℓ, R]; ring
    rw [this]
    exact Qbig.closedBall_subset_toSet
  have hvol : volume (ball Q.c R) / volume Q.toSet ≤ cubeToBallBMOConst d := by
    refine ENNReal.div_le_of_le_mul ((measure_mono hBQ).trans_eq ?_)
    have hQbig : volume Qbig.toSet =
        ENNReal.ofReal ((2 * Real.sqrt d) ^ d) * volume Q.toSet :=
      Q.volume_dilate_toSet (by positivity)
    rwa [cubeToBallBMOConst, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
  calc cubeOsc f Q
      ≤ ⨍⁻ x in Q.toSet, ‖f x - ⨍ z in ball Q.c R, f z ∂volume‖ₑ ∂volume :=
        cubeOsc_le f Q _
    _ ≤ volume (ball Q.c R) / volume Q.toSet *
          ⨍⁻ x in ball Q.c R, ‖f x - ⨍ z in ball Q.c R, f z ∂volume‖ₑ ∂volume :=
        TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hQB measure_ball_lt_top.ne
    _ ≤ cubeToBallBMOConst d * TauCeti.bmoSeminorm f volume :=
        mul_le_mul' hvol (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f volume Q.c R)

/-- Upper bound on the ball-based `TauCeti.bmoSeminorm` in terms of `cubeBMOSeminorm` for locally
integrable functions. -/
theorem bmoSeminorm_le_cubeBMOSeminorm [NeZero d] (hf : LocallyIntegrable f volume) :
    TauCeti.bmoSeminorm f volume ≤ ballToCubeBMOConst d * cubeBMOSeminorm f := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  let Q : Cube d := ⟨c, 2 * r, by positivity⟩
  have hrQ : Q.ℓ / 2 = r := by simp [Q]
  have hBQ : ball c r ⊆ Q.toSet :=
    ball_subset_closedBall.trans (hrQ ▸ Q.closedBall_subset_toSet)
  have hfB : IntegrableOn f (ball c r) volume :=
    (hf.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hvol : volume Q.toSet / volume (ball c r) ≤ ENNReal.ofReal (Real.sqrt d ^ d) := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [Q.toSet_eq_preimage_ofLp_closedBall, hrQ]
    simpa [Fintype.card_fin] using EuclideanSpace.measure_preimage_ofLp_closedBall_le volume c r
  have hC0 : (ballToCubeBMOConst d : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 ballToCubeBMOConst_pos.ne'
  have hCtop : (ballToCubeBMOConst d : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hle_osc :
      (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂volume‖ₑ ∂volume) ≤
        ballToCubeBMOConst d * cubeOsc f Q := by
    rw [mul_comm (ballToCubeBMOConst d : ℝ≥0∞),
      ← ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hCtop)]
    refine le_cubeOsc_iff.2 fun b ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hCtop), mul_comm _ (ballToCubeBMOConst d : ℝ≥0∞)]
    calc ⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂volume‖ₑ ∂volume
        ≤ 2 * ⨍⁻ y in ball c r, ‖f y - b‖ₑ ∂volume :=
          TauCeti.setLAverage_enorm_sub_setAverage_le hfB b
      _ ≤ 2 * (volume Q.toSet / volume (ball c r) * ⨍⁻ y in Q.toSet, ‖f y - b‖ₑ ∂volume) := by
          gcongr
          exact TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hBQ Q.volume_toSet_ne_top
      _ ≤ 2 * (ENNReal.ofReal (Real.sqrt d ^ d) * ⨍⁻ y in Q.toSet, ‖f y - b‖ₑ ∂volume) := by
          gcongr
      _ = ballToCubeBMOConst d * ⨍⁻ y in Q.toSet, ‖f y - b‖ₑ ∂volume := by
          rw [← mul_assoc, ballToCubeBMOConst, ← ENNReal.ofReal_coe_nnreal,
            Real.coe_toNNReal _ (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat]
  exact hle_osc.trans (mul_le_mul_right (cubeOsc_le_cubeBMOSeminorm f Q) _)

/-- Two-sided equivalence of `cubeBMOSeminorm` and `TauCeti.bmoSeminorm` with positive dimensional
constants. -/
theorem exists_cubeBMOSeminorm_equiv_bmoSeminorm [NeZero d] :
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, LocallyIntegrable f volume →
        cubeBMOSeminorm f ≤ C₁ * TauCeti.bmoSeminorm f volume ∧
          TauCeti.bmoSeminorm f volume ≤ C₂ * cubeBMOSeminorm f :=
  ⟨cubeToBallBMOConst d, ballToCubeBMOConst d, cubeToBallBMOConst_pos, ballToCubeBMOConst_pos,
    fun hf ↦ ⟨cubeBMOSeminorm_le_bmoSeminorm _, bmoSeminorm_le_cubeBMOSeminorm hf⟩⟩

/-- Cube-based `MemCubeBMO` coincides with ball-based `TauCeti.MemBMO` on $\mathbb{R}^d$. -/
theorem memCubeBMO_iff_memBMO [NeZero d] :
    MemCubeBMO f ↔ TauCeti.MemBMO f volume := by
  rw [memCubeBMO_iff, TauCeti.memBMO_iff]
  refine ⟨fun ⟨hf, hfin⟩ ↦ ⟨hf, ?_⟩, fun ⟨hf, hfin⟩ ↦ ⟨hf, ?_⟩⟩
  · exact (bmoSeminorm_le_cubeBMOSeminorm hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)
  · exact (cubeBMOSeminorm_le_bmoSeminorm f).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)

/-- A locally integrable function on $\mathbb{R}^d$ (`d ≥ 1`) has zero `cubeBMOSeminorm` if and
only if it is almost everywhere equal to a constant. -/
theorem cubeBMOSeminorm_eq_zero_iff [NeZero d] (hf : LocallyIntegrable f volume) :
    cubeBMOSeminorm f = 0 ↔ ∃ b : ℝ, f =ᵐ[volume] fun _ ↦ b := by
  rw [← TauCeti.bmoSeminorm_eq_zero_iff hf]
  refine ⟨fun h ↦ nonpos_iff_eq_zero.1 ?_, fun h ↦ nonpos_iff_eq_zero.1 ?_⟩
  · simpa [h] using bmoSeminorm_le_cubeBMOSeminorm hf
  · simpa [h] using cubeBMOSeminorm_le_bmoSeminorm f

/-! ### Nested and dyadic cube average differences -/

/-- Difference of cube averages across a nested pair `Q₁ ⊆ Q₂` controlled by the volume ratio
`(Q₂.ℓ / Q₁.ℓ)^d` and `cubeOsc f Q₂`. -/
theorem enorm_cubeAvg_sub_le_of_subset {Q₁ Q₂ : Cube d} (hsub : Q₁.toSet ⊆ Q₂.toSet)
    (hf : IntegrableOn f Q₂.toSet volume) :
    ‖cubeAvg f Q₁ - cubeAvg f Q₂‖ₑ ≤
      2 * ENNReal.ofReal ((Q₂.ℓ / Q₁.ℓ) ^ d) * cubeOsc f Q₂ := by
  have hvol : volume Q₂.toSet / volume Q₁.toSet = ENNReal.ofReal ((Q₂.ℓ / Q₁.ℓ) ^ d) := by
    rw [Q₂.volume_toSet, Q₁.volume_toSet,
      ← ENNReal.ofReal_div_of_pos (pow_pos Q₁.ℓ_pos d), div_pow]
  calc ‖cubeAvg f Q₁ - cubeAvg f Q₂‖ₑ
      ≤ volume Q₂.toSet / volume Q₁.toSet *
          ⨍⁻ x in Q₂.toSet, ‖f x - cubeAvg f Q₂‖ₑ ∂volume :=
        TauCeti.enorm_setAverage_sub_le_of_subset hsub Q₁.volume_toSet_ne_zero
          Q₂.volume_toSet_ne_top (hf.mono_set hsub).aestronglyMeasurable (cubeAvg f Q₂)
    _ ≤ ENNReal.ofReal ((Q₂.ℓ / Q₁.ℓ) ^ d) * (2 * cubeOsc f Q₂) := by
        rw [hvol]
        exact mul_le_mul_right (setLAverage_sub_cubeAvg_le_two_mul_cubeOsc hf) _
    _ = 2 * ENNReal.ofReal ((Q₂.ℓ / Q₁.ℓ) ^ d) * cubeOsc f Q₂ := by ring

/-- Single doubling step for concentric cube averages:
`‖f_Q - f_{2Q}‖ₑ ≤ 2 · 2^d · cubeOsc f (2Q)`. -/
theorem enorm_cubeAvg_sub_dilate_two_le (Q : Cube d)
    (hf : IntegrableOn f (Q.dilate 2 two_pos).toSet volume) :
    ‖cubeAvg f Q - cubeAvg f (Q.dilate 2 two_pos)‖ₑ ≤
      (2 * 2 ^ d : ℝ≥0) * cubeOsc f (Q.dilate 2 two_pos) := by
  refine (enorm_cubeAvg_sub_le_of_subset (Q.toSet_subset_dilate_of_one_le two_pos one_le_two)
    hf).trans_eq ?_
  rw [Cube.dilate_ℓ, mul_div_cancel_right₀ _ Q.ℓ_ne_zero, ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]
  push_cast
  ring

/-- Telescopic sum bound for averages across dyadic dilations `2^k Q` in terms of the individual
oscillations `cubeOsc f (2^{j+1} Q)`. -/
theorem enorm_cubeAvg_sub_dilate_two_pow_le_sum (hf : LocallyIntegrable f volume)
    (Q : Cube d) (k : ℕ) :
    ‖cubeAvg f Q - cubeAvg f (Q.dilate (2 ^ k) (by positivity))‖ₑ ≤
      ∑ j ∈ Finset.range k,
        (2 * 2 ^ d : ℝ≥0) * cubeOsc f (Q.dilate (2 ^ (j + 1)) (by positivity)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set Qk := Q.dilate (2 ^ k) (by positivity)
    set Qk1 := Q.dilate (2 ^ (k + 1)) (by positivity)
    have hQk1 : Qk1 = Qk.dilate 2 two_pos := by
      simp only [Qk1, Qk]
      rw [Cube.dilate_dilate]
      congr 1
      ring
    have htri : ‖cubeAvg f Q - cubeAvg f Qk1‖ₑ ≤
        ‖cubeAvg f Q - cubeAvg f Qk‖ₑ + ‖cubeAvg f Qk - cubeAvg f Qk1‖ₑ := by
      simpa only [eDist_eq_eNorm_sub] using edist_triangle (cubeAvg f Q) (cubeAvg f Qk) _
    rw [Finset.sum_range_succ]
    refine htri.trans (add_le_add ih ?_)
    have hstep := enorm_cubeAvg_sub_dilate_two_le Qk
      (hf.integrableOn_isCompact (Qk.dilate 2 two_pos).isCompact_toSet)
    simpa only [← hQk1] using hstep

/-- Dyadic telescopic drift bound for cube averages:
`‖f_Q - f_{2^k Q}‖ₑ ≤ (2 · 2^d) · k · ‖f‖_{BMO}`. -/
theorem enorm_cubeAvg_sub_dilate_two_pow_le (hf : LocallyIntegrable f volume)
    (Q : Cube d) (k : ℕ) :
    ‖cubeAvg f Q - cubeAvg f (Q.dilate (2 ^ k) (by positivity))‖ₑ ≤
      (2 * 2 ^ d : ℝ≥0) * k * cubeBMOSeminorm f := by
  calc ‖cubeAvg f Q - cubeAvg f (Q.dilate (2 ^ k) (by positivity))‖ₑ
      ≤ ∑ j ∈ Finset.range k,
          (2 * 2 ^ d : ℝ≥0) * cubeOsc f (Q.dilate (2 ^ (j + 1)) (by positivity)) :=
        enorm_cubeAvg_sub_dilate_two_pow_le_sum hf Q k
    _ ≤ ∑ _j ∈ Finset.range k, (2 * 2 ^ d : ℝ≥0) * cubeBMOSeminorm f :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_right (cubeOsc_le_cubeBMOSeminorm f _) _
    _ = (2 * 2 ^ d : ℝ≥0) * k * cubeBMOSeminorm f := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Dimensional constant for the logarithmic nested-cube average inequality. -/
noncomputable def nestedCubeLogConst (d : ℕ) : ℝ≥0 :=
  ((2 * 2 ^ d : ℝ) * (1 / Real.log 2 + 2) + 2 * 4 ^ d).toNNReal

theorem nestedCubeLogConst_pos : 0 < nestedCubeLogConst d := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact Real.toNNReal_pos.2 (by positivity)

/-- Logarithmic drift bound for averages on arbitrary nested cubes `Q₁ ⊆ Q₂`:
`‖f_{Q₁} - f_{Q₂}‖ₑ ≤ C_d · (log (Q₂.ℓ / Q₁.ℓ) + 1) · ‖f‖_{BMO}`. -/
theorem enorm_cubeAvg_sub_le_mul_log [NeZero d] (hf : LocallyIntegrable f volume)
    {Q₁ Q₂ : Cube d} (hsub : Q₁.toSet ⊆ Q₂.toSet) :
    ‖cubeAvg f Q₁ - cubeAvg f Q₂‖ₑ ≤
      nestedCubeLogConst d * ENNReal.ofReal (Real.log (Q₂.ℓ / Q₁.ℓ) + 1) *
        cubeBMOSeminorm f := by
  have hℓ : Q₁.ℓ ≤ Q₂.ℓ := Cube.ℓ_le_of_toSet_subset hsub
  have hrat1 : 1 ≤ Q₂.ℓ / Q₁.ℓ := (one_le_div Q₁.ℓ_pos).2 hℓ
  have hlog_nonneg : 0 ≤ Real.log (Q₂.ℓ / Q₁.ℓ) := Real.log_nonneg hrat1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set t := Real.log (Q₂.ℓ / Q₁.ℓ) / Real.log 2
  have ht_nonneg : 0 ≤ t := div_nonneg hlog_nonneg hlog2.le
  set m : ℕ := ⌊t⌋₊ + 2
  let R : Cube d := Q₁.dilate (2 ^ m) (by positivity)
  have hm_gt : 2 * (Q₂.ℓ / Q₁.ℓ) < (2 : ℝ) ^ m := by
    have hlt : t + 1 < (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.lt_floor_add_one t]
    have hmul : Real.log (Q₂.ℓ / Q₁.ℓ) + Real.log 2 < (m : ℝ) * Real.log 2 := by
      have := mul_lt_mul_of_pos_right hlt hlog2
      rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
    have hexp := Real.exp_lt_exp.2 hmul
    rwa [Real.exp_add, Real.exp_log (by positivity), Real.exp_log two_pos, mul_comm _ (2 : ℝ),
      Real.exp_nat_mul, Real.exp_log two_pos] at hexp
  have hQ₂R : Q₂.toSet ⊆ R.toSet := by
    rw [Cube.toSet_subset_toSet_iff]
    intro i
    have hi := Cube.toSet_subset_toSet_iff.1 hsub i
    have hc : |Q₂.c i - R.c i| ≤ (Q₂.ℓ - Q₁.ℓ) / 2 := by
      simp only [R, Cube.dilate_c, abs_sub_comm]
      linarith
    have hRℓ : 2 * Q₂.ℓ < R.ℓ := by
      simp only [R, Cube.dilate_ℓ]
      rw [← mul_div_assoc] at hm_gt
      exact (div_lt_iff₀ Q₁.ℓ_pos).1 hm_gt
    linarith [Q₁.ℓ_pos]
  have hR_le : R.ℓ / Q₂.ℓ ≤ 4 := by
    have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_nonneg
    have hpow : (2 : ℝ) ^ ⌊t⌋₊ ≤ Q₂.ℓ / Q₁.ℓ := by
      calc (2 : ℝ) ^ ⌊t⌋₊ = Real.exp (⌊t⌋₊ * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log two_pos]
        _ ≤ Real.exp (t * Real.log 2) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hfloor hlog2.le)
        _ = Q₂.ℓ / Q₁.ℓ := by
            rw [div_mul_cancel₀ _ hlog2.ne', Real.exp_log (by positivity)]
    have hRm : R.ℓ = 4 * (2 : ℝ) ^ ⌊t⌋₊ * Q₁.ℓ := by
      simp only [R, Cube.dilate_ℓ, m, pow_add]
      ring
    rw [hRm, div_le_iff₀ Q₂.ℓ_pos]
    have hmul := mul_le_mul_of_nonneg_right hpow Q₁.ℓ_nonneg
    rw [div_mul_cancel₀ _ Q₁.ℓ_ne_zero] at hmul
    nlinarith
  have hstep1 : ‖cubeAvg f Q₁ - cubeAvg f R‖ₑ ≤
      ENNReal.ofReal ((2 * 2 ^ d : ℝ) * (1 / Real.log 2 + 2) *
        (Real.log (Q₂.ℓ / Q₁.ℓ) + 1)) * cubeBMOSeminorm f := by
    refine (enorm_cubeAvg_sub_dilate_two_pow_le hf Q₁ m).trans ?_
    refine mul_le_mul_left ?_ _
    have hm_le : (m : ℝ) ≤ (1 / Real.log 2 + 2) * (Real.log (Q₂.ℓ / Q₁.ℓ) + 1) := by
      have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_eq : t = (1 / Real.log 2) * Real.log (Q₂.ℓ / Q₁.ℓ) := by ring
      simp only [m, Nat.cast_add, Nat.cast_ofNat]
      nlinarith [one_div_pos.2 hlog2]
    calc ((2 * 2 ^ d : ℝ≥0) : ℝ≥0∞) * m
        = ENNReal.ofReal ((2 * 2 ^ d : ℝ) * m) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat]
          push_cast; rfl
      _ ≤ ENNReal.ofReal ((2 * 2 ^ d : ℝ) *
            ((1 / Real.log 2 + 2) * (Real.log (Q₂.ℓ / Q₁.ℓ) + 1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm_le (by positivity))
      _ = _ := by ring_nf
  have hstep2 : ‖cubeAvg f Q₂ - cubeAvg f R‖ₑ ≤
      ENNReal.ofReal ((2 * 4 ^ d : ℝ) * (Real.log (Q₂.ℓ / Q₁.ℓ) + 1)) * cubeBMOSeminorm f := by
    calc ‖cubeAvg f Q₂ - cubeAvg f R‖ₑ
        ≤ 2 * ENNReal.ofReal ((R.ℓ / Q₂.ℓ) ^ d) * cubeOsc f R :=
          enorm_cubeAvg_sub_le_of_subset hQ₂R (hf.integrableOn_isCompact R.isCompact_toSet)
      _ ≤ ENNReal.ofReal (2 * 4 ^ d) * cubeBMOSeminorm f := by
          refine mul_le_mul' ?_ (cubeOsc_le_cubeBMOSeminorm f R)
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          have hRQnonneg : 0 ≤ R.ℓ / Q₂.ℓ := div_nonneg R.ℓ_nonneg Q₂.ℓ_nonneg
          exact pow_le_pow_left₀ hRQnonneg hR_le d
      _ ≤ ENNReal.ofReal ((2 * 4 ^ d : ℝ) * (Real.log (Q₂.ℓ / Q₁.ℓ) + 1)) *
            cubeBMOSeminorm f := by
          have h24 : (0 : ℝ) ≤ 2 * 4 ^ d := by positivity
          have h1le : 1 ≤ Real.log (Q₂.ℓ / Q₁.ℓ) + 1 := by linarith
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right h24 h1le)) _
  have htri : ‖cubeAvg f Q₁ - cubeAvg f Q₂‖ₑ ≤
      ‖cubeAvg f Q₁ - cubeAvg f R‖ₑ + ‖cubeAvg f Q₂ - cubeAvg f R‖ₑ := by
    rw [eNorm_sub_rev (cubeAvg f Q₂)]
    simpa only [eDist_eq_eNorm_sub] using edist_triangle (cubeAvg f Q₁) (cubeAvg f R) _
  refine (htri.trans (add_le_add hstep1 hstep2)).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 * 2 ^ d : ℝ) * (1 / Real.log 2 + 2) * (Real.log (Q₂.ℓ / Q₁.ℓ) + 1) +
        (2 * 4 ^ d : ℝ) * (Real.log (Q₂.ℓ / Q₁.ℓ) + 1) =
      ((2 * 2 ^ d : ℝ) * (1 / Real.log 2 + 2) + 2 * 4 ^ d) * (Real.log (Q₂.ℓ / Q₁.ℓ) + 1) by ring,
    ENNReal.ofReal_mul (by positivity), nestedCubeLogConst, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (by positivity)]

end HomogeneousBMO

/-! ### Local and global cube $L^2$ John--Nirenberg inequality -/

section CubeJohnNirenberg

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Explicit dimensional constant in the cube $L^2$ John--Nirenberg inequality. -/
noncomputable def cubeJohnNirenbergL2Const (d : ℕ) : ℝ≥0 :=
  ((2 * 2 ^ (d + 2) / Real.log (3 / 2)) * Real.sqrt 7).toNNReal

theorem cubeJohnNirenbergL2Const_pos : 0 < cubeJohnNirenbergL2Const d := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  exact Real.toNNReal_pos.2 (by positivity)

/-- **Local cube $L^2$ John--Nirenberg inequality** with explicit constant: if `f` is integrable on
`Q` and `cubeOsc f R ≤ M` on every subcube `R ⊆ Q`, then
`(⨍⁻_Q ‖f - f_Q‖ₑ^2)^(1/2) ≤ C_d · M`. -/
theorem setLAverage_enorm_sub_cubeAvg_sq_rpow_le_local {Q : Cube d} {M : ℝ≥0}
    (hf : IntegrableOn f Q.toSet volume)
    (hM : ∀ R : Cube d, R.toSet ⊆ Q.toSet → cubeOsc f R ≤ M) :
    (⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) ≤
      cubeJohnNirenbergL2Const d * (M : ℝ≥0∞) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · have hosc0 : ⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ∂volume = 0 := by
      refine nonpos_iff_eq_zero.1 ((setLAverage_sub_cubeAvg_le_two_mul_cubeOsc hf).trans ?_)
      simpa using mul_le_mul_right (hM Q Subset.rfl) 2
    have hae := TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
      hf.aestronglyMeasurable Q.volume_toSet_ne_top hosc0
    have hl0 : ⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ^ (2 : ℝ) ∂volume = 0 := by
      rw [setLAverage_eq, ENNReal.div_eq_zero_iff]
      refine Or.inl ((lintegral_eq_zero_iff' ?_).2 ?_)
      · exact (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.pow_const (2 : ℝ)
      · filter_upwards [hae] with x hx
        simp [cubeAvg, hx]
    rw [hl0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hMpos : (0 : ℝ) < M := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hM0)
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : (volume : Measure (EuclideanSpace ℝ (Fin d))).map e = (1 : ℝ≥0∞) • volume :=
    map_toLp_symm_volume_fin d
  let g : (Fin d → ℝ) → ℝ := fun y ↦ f (toLp 2 y)
  have hge : ∀ x, g (e x) = f x := fun x ↦ by
    simp [g, e, MeasurableEquiv.toLp_symm_apply]
  have hpre : ∀ S : Set (Fin d → ℝ), e ⁻¹' S = ofLp ⁻¹' S := fun S ↦ by
    rw [MeasurableEquiv.coe_toLp_symm]
  set c₀ := ofLp Q.c
  set r₀ := Q.ℓ / 2
  have hB₀ : e ⁻¹' closedBall c₀ r₀ = Q.toSet := by
    rw [hpre, Q.toSet_eq_preimage_ofLp_closedBall]
  have hg : IntegrableOn g (closedBall c₀ r₀) volume := by
    have hmap : IntegrableOn g (closedBall c₀ r₀)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).map e) := by
      rw [integrableOn_map_equiv, hB₀]
      simpa [Function.comp_def, hge] using hf
    rwa [he, one_smul] at hmap
  set M' : ℝ≥0 := 2 * M
  have hMg : ∀ y ρ, closedBall y ρ ⊆ closedBall c₀ r₀ →
      ⨍⁻ z in closedBall y ρ, ‖g z - ⨍ w in closedBall y ρ, g w ∂volume‖ₑ ∂volume ≤ M' := by
    intro y ρ hy
    rcases isEmpty_or_nonempty (Fin d) with hEmpty | hNonempty
    · rcases lt_or_ge ρ 0 with hρ | hρ
      · simp [closedBall_eq_empty.2 hρ]
      have hconst : g = fun _ ↦ g y := funext fun z ↦ congrArg g (Subsingleton.elim z y)
      by_cases h0 : volume (closedBall y ρ) = 0
      · simp [Measure.restrict_eq_zero.2 h0]
      have htop : volume (closedBall y ρ) ≠ ∞ := measure_closedBall_lt_top.ne
      rw [hconst, setAverage_const h0 htop]
      simp
    rcases le_or_gt ρ 0 with hρ | hρ
    · rw [setLAverage_eq, setLIntegral_measure_zero _ _
        ((subsingleton_closedBall y hρ).measure_zero _), ENNReal.zero_div]
      exact zero_le
    let R : Cube d := ⟨toLp 2 y, 2 * ρ, by positivity⟩
    have hRpre : e ⁻¹' closedBall y ρ = R.toSet := by
      rw [hpre, R.toSet_eq_preimage_ofLp_closedBall]
      simp [R]
    have hRQ : R.toSet ⊆ Q.toSet := by
      rw [← hRpre, ← hB₀]
      exact preimage_mono hy
    rw [← TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul he
      one_ne_zero ENNReal.one_ne_top g (closedBall y ρ), hRpre]
    simp_rw [hge]
    exact (setLAverage_sub_cubeAvg_le_two_mul_cubeOsc (hf.mono_set hRQ)).trans
      (by simpa [M', ENNReal.coe_mul] using mul_le_mul_right (hM R hRQ) 2)
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set A : ℝ := Real.log (3 / 2) / 2 ^ (d + 2)
  have hA : 0 < A := div_pos hlog (by positivity)
  set σ : ℝ := A / M
  have hσ : 0 < σ := div_pos hA hMpos
  have hexp_arg : σ * (2 ^ (Fintype.card (Fin d) + 1) * (M' : ℝ)) = Real.log (3 / 2) := by
    simp only [Fintype.card_fin, σ, A, M', NNReal.coe_mul, NNReal.coe_ofNat]
    have hpow : (2 : ℝ) ^ (d + 2) = 2 ^ (d + 1) * 2 := by ring
    field_simp [hMpos.ne']
    ring
  have hρ : Real.exp (σ * (2 ^ (Fintype.card (Fin d) + 1) * (M' : ℝ))) < 2 := by
    rw [hexp_arg, Real.exp_log (by norm_num)]
    norm_num
  have hJN := TauCeti.setLIntegral_exp_mul_norm_sub_setAverage_closedBall_le hg hMg hρ
  have hconst7 : 1 + 2 * Real.exp (σ * (2 ^ (Fintype.card (Fin d) + 1) * (M' : ℝ))) /
      (2 - Real.exp (σ * (2 ^ (Fintype.card (Fin d) + 1) * (M' : ℝ)))) = 7 := by
    rw [hexp_arg, Real.exp_log (by norm_num)]
    norm_num
  rw [hconst7] at hJN
  have havg : ⨍ w in closedBall c₀ r₀, g w ∂volume = cubeAvg f Q := by
    rw [← TauCeti.setAverage_comp_preimage_of_map_eq_smul he one_ne_zero ENNReal.one_ne_top g,
      hB₀]
    simp_rw [hge]
    rfl
  rw [havg] at hJN
  have hint_eq := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul he
    (fun y ↦ ENNReal.ofReal (Real.exp (σ * ‖g y - cubeAvg f Q‖))) (closedBall c₀ r₀)
  rw [hB₀, one_mul] at hint_eq
  simp_rw [hge] at hint_eq
  have hvol_eq : volume Q.toSet = volume (closedBall c₀ r₀) := by
    rw [← hB₀, hpre, EuclideanSpace.measure_preimage_ofLp he, one_mul]
  have hexp_Q : ∫⁻ x in Q.toSet, ENNReal.ofReal (Real.exp (σ * ‖f x - cubeAvg f Q‖)) ∂volume ≤
      ENNReal.ofReal 7 * volume Q.toSet := by
    rw [hint_eq, hvol_eq]
    exact hJN
  have hpt : ∀ x, ‖f x - cubeAvg f Q‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 / σ) ^ 2) * ENNReal.ofReal (Real.exp (σ * ‖f x - cubeAvg f Q‖)) := by
    intro x
    set v := ‖f x - cubeAvg f Q‖
    have hv : 0 ≤ v := norm_nonneg _
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg hv zero_le_two, Real.rpow_two,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu : σ * v / 2 ≤ Real.exp (σ * v / 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hsq : (σ * v / 2) ^ 2 ≤ Real.exp (σ * v) := by
      calc (σ * v / 2) ^ 2 ≤ Real.exp (σ * v / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hu 2
        _ = Real.exp (σ * v) := by rw [← Real.exp_nat_mul]; ring_nf
    calc v ^ 2 = (2 / σ) ^ 2 * (σ * v / 2) ^ 2 := by field_simp [hσ.ne']
      _ ≤ (2 / σ) ^ 2 * Real.exp (σ * v) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have hsq_bound : ⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (((2 / A) * Real.sqrt 7 * M) ^ 2) := by
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ x in Q.toSet, ENNReal.ofReal ((2 / σ) ^ 2) *
            ENNReal.ofReal (Real.exp (σ * ‖f x - cubeAvg f Q‖)) ∂volume :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((2 / σ) ^ 2) *
            ∫⁻ x in Q.toSet, ENNReal.ofReal (Real.exp (σ * ‖f x - cubeAvg f Q‖)) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 / σ) ^ 2) * (ENNReal.ofReal 7 * volume Q.toSet) := by
          gcongr
      _ = ENNReal.ofReal (((2 / A) * Real.sqrt 7 * M) ^ 2) * volume Q.toSet := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have h2σ : 2 / σ = 2 / A * M := by
            simp only [σ]
            field_simp [hA.ne', hMpos.ne']
          have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
          rw [h2σ]
          nlinarith [h7]
  have hpos_val : 0 ≤ 2 / A * Real.sqrt 7 * (M : ℝ) := by positivity
  calc (⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal ((2 / A * Real.sqrt 7 * M) ^ 2) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hsq_bound (by positivity)
    _ = ENNReal.ofReal (2 / A * Real.sqrt 7 * M) := by
        have hsq_eq : ((2 / A * Real.sqrt 7 * (M : ℝ)) ^ 2) ^ ((1 : ℝ) / 2) =
            2 / A * Real.sqrt 7 * M := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos_val]
          norm_num
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg (2 / A * Real.sqrt 7 * (M : ℝ)))
          (by norm_num : (0 : ℝ) ≤ 1 / 2), hsq_eq]
    _ = cubeJohnNirenbergL2Const d * (M : ℝ≥0∞) := by
        have hAeq : 2 / A = 2 * 2 ^ (d + 2) / Real.log (3 / 2) := by
          simp only [A]
          field_simp [hlog.ne']
        have hc_eq : ((2 * 2 ^ (d + 2) / Real.log (3 / 2) * Real.sqrt 7).toNNReal : ℝ) =
            2 * 2 ^ (d + 2) / Real.log (3 / 2) * Real.sqrt 7 :=
          Real.coe_toNNReal _ (by positivity)
        rw [hAeq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
          cubeJohnNirenbergL2Const, ← ENNReal.ofReal_coe_nnreal]
        congr 2

/-- Existential statement of the **local cube $L^2$ John--Nirenberg inequality**. -/
theorem exists_cube_l2_johnNirenberg_local :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (Q : Cube d) (M : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      IntegrableOn f Q.toSet volume →
      (∀ R : Cube d, R.toSet ⊆ Q.toSet → cubeOsc f R ≤ M) →
      (⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) ≤
        C * (M : ℝ≥0∞) :=
  ⟨cubeJohnNirenbergL2Const d, cubeJohnNirenbergL2Const_pos,
    fun _ _ _ hf hM ↦ setLAverage_enorm_sub_cubeAvg_sq_rpow_le_local hf hM⟩

/-- **Global cube $L^2$ John--Nirenberg inequality**: for every locally integrable `f` and every
cube `Q`, `(⨍⁻_Q ‖f - f_Q‖ₑ^2)^(1/2) ≤ C_d · ‖f‖_{BMO}`. -/
theorem setLAverage_enorm_sub_cubeAvg_sq_rpow_le (hf : LocallyIntegrable f volume) (Q : Cube d) :
    (⨍⁻ x in Q.toSet, ‖f x - cubeAvg f Q‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) ≤
      cubeJohnNirenbergL2Const d * cubeBMOSeminorm f := by
  rcases eq_or_ne (cubeBMOSeminorm f) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 cubeJohnNirenbergL2Const_pos.ne')]
    exact le_top
  set M : ℝ≥0 := (cubeBMOSeminorm f).toNNReal
  have hM : cubeBMOSeminorm f = M := (ENNReal.coe_toNNReal htop).symm
  rw [hM]
  refine setLAverage_enorm_sub_cubeAvg_sq_rpow_le_local
    (hf.integrableOn_isCompact Q.isCompact_toSet) fun R _ ↦ ?_
  rw [← hM]
  exact cubeOsc_le_cubeBMOSeminorm f R

/-- Local `eLpNorm` form of the cube $L^2$ John--Nirenberg inequality on `Q.toSet`. -/
theorem eLpNorm_sub_cubeAvg_two_restrict_le_local {Q : Cube d} {M : ℝ≥0}
    (hf : IntegrableOn f Q.toSet volume)
    (hM : ∀ R : Cube d, R.toSet ⊆ Q.toSet → cubeOsc f R ≤ M) :
    eLpNorm (fun x ↦ f x - cubeAvg f Q) 2 (volume.restrict Q.toSet) ≤
      cubeJohnNirenbergL2Const d * (M : ℝ≥0∞) * (volume Q.toSet) ^ ((1 : ℝ) / 2) := by
  have hfm : AEStronglyMeasurable (fun x ↦ f x - cubeAvg f Q) (volume.restrict Q.toSet) :=
    hf.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hl := TauCeti.laverage_rpow_enorm_rpow_inv_eq (μ := volume.restrict Q.toSet)
    (p := 2) two_ne_zero ENNReal.ofNat_ne_top hfm
  simp only [ENNReal.toReal_ofNat, Measure.restrict_apply_univ, ← one_div] at hl
  have hpos : (volume Q.toSet) ^ ((1 : ℝ) / 2) ≠ 0 :=
    (ENNReal.rpow_pos Q.volume_toSet_pos Q.volume_toSet_ne_top).ne'
  have htop : (volume Q.toSet) ^ ((1 : ℝ) / 2) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) Q.volume_toSet_ne_top
  rw [← ENNReal.div_le_iff hpos htop, ← hl]
  exact setLAverage_enorm_sub_cubeAvg_sq_rpow_le_local hf hM

/-- Global `eLpNorm` form of the cube $L^2$ John--Nirenberg inequality on `Q.toSet`. -/
theorem eLpNorm_sub_cubeAvg_two_restrict_le (hf : LocallyIntegrable f volume) (Q : Cube d) :
    eLpNorm (fun x ↦ f x - cubeAvg f Q) 2 (volume.restrict Q.toSet) ≤
      cubeJohnNirenbergL2Const d * cubeBMOSeminorm f * (volume Q.toSet) ^ ((1 : ℝ) / 2) := by
  have hfm : AEStronglyMeasurable (fun x ↦ f x - cubeAvg f Q) (volume.restrict Q.toSet) :=
    (hf.integrableOn_isCompact Q.isCompact_toSet).aestronglyMeasurable.sub
      aestronglyMeasurable_const
  have hl := TauCeti.laverage_rpow_enorm_rpow_inv_eq (μ := volume.restrict Q.toSet)
    (p := 2) two_ne_zero ENNReal.ofNat_ne_top hfm
  simp only [ENNReal.toReal_ofNat, Measure.restrict_apply_univ, ← one_div] at hl
  have hpos : (volume Q.toSet) ^ ((1 : ℝ) / 2) ≠ 0 :=
    (ENNReal.rpow_pos Q.volume_toSet_pos Q.volume_toSet_ne_top).ne'
  have htop : (volume Q.toSet) ^ ((1 : ℝ) / 2) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) Q.volume_toSet_ne_top
  rw [← ENNReal.div_le_iff hpos htop, ← hl]
  exact setLAverage_enorm_sub_cubeAvg_sq_rpow_le hf Q

/-- Every function in `MemCubeBMO` belongs to $L^2(Q)$ on every axis-parallel cube `Q`. -/
theorem MemCubeBMO.memLp_two_restrict (hf : MemCubeBMO f) (Q : Cube d) :
    MemLp f 2 (volume.restrict Q.toSet) := by
  have : IsFiniteMeasure (volume.restrict Q.toSet) :=
    isFiniteMeasure_restrict.2 Q.volume_toSet_ne_top
  have hfm : AEStronglyMeasurable f (volume.restrict Q.toSet) :=
    (hf.integrableOn_cube Q).aestronglyMeasurable
  have hsub : MemLp (fun x ↦ f x - cubeAvg f Q) 2 (volume.restrict Q.toSet) := by
    rw [memLp_iff]
    exact (eLpNorm_sub_cubeAvg_two_restrict_le hf.1 Q).trans_lt <|
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) Q.volume_toSet_ne_top)
  convert hsub.add (memLp_const (cubeAvg f Q)) using 1
  ext x
  simp

end CubeJohnNirenberg


end Papers.arxiv_2308_10887

end
