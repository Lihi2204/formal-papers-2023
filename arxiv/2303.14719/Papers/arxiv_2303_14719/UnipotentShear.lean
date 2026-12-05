module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Shirandami, "Dense forests
   constructed from grids", arXiv:2303.14719 (arXiv:2303.14719v1),
   https://arxiv.org/abs/2303.14719, DOI: https://doi.org/10.1007/s00209-023-03331-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2303_14719.MetricalTheory

/-!
# Unipotent Shear Matrices, Rotated Unions, and Projective Measure Bounds

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the unipotent shear
subgroup `T(x) ∈ GL_{d+1}(ℝ)`, rotated unions `⋃ j, Y_j F`, the compiling Erratum 4
counterexamples to literal right-sheared grid unions, and the unified unipotent projective-distance
measure bound on compact cubes from Victor Shirandami, *Dense Forests Constructed from Grids*
(`arXiv:2303.14719v1`, `main.tex`, lines 144–178).

## Main declarations

- **Unipotent shears & rotated unions**: `unipotentShearMat`, `unipotentShearMat_def`,
  `unipotentShearMat_apply`, `unipotentShearMat_apply_castSucc_last`, `unipotentShearMat_zero`,
  `unipotentShearMat_mul_add`, `det_unipotentShearMat`, `unipotentShearGL`, `unipotentShearGL_def`,
  `unipotentShearGL_coe`, `unipotentShearGL_zero`, `unipotentShearGL_mul_add`,
  `unipotentShearGL_inv`, `unipotentShearMat_mulVec_castSucc`, `unipotentShearMat_mulVec_last`,
  `rotatedSetUnion`, `rotatedSetUnion_def`, `mem_rotatedSetUnion_iff`, `soToGL`,
  `soToGL_inv_coe`, `rotatedSetUnion_gridUnion_eq_iUnion`.
- **Erratum 4 counterexamples & unipotent measure bound**:
  `metricalTheorem'_literal_counterexample`, `metricalTheorem'_forall_rotations_counterexample`,
  `volume_unipotentShear_sineDist_lt_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.14719v1`, lines 144–178):
- Equation `\label{rotated sets}` (lines 149–152): `rotatedSetUnion`,
  `rotatedSetUnion_gridUnion_eq_iUnion`.
- Unipotent shear matrix `T(x)` (lines 153–162): `unipotentShearMat`, `unipotentShearGL`.
- Erratum 4 counterexamples for `\label{metrical theorem'}` (lines 149–176):
  `metricalTheorem'_literal_counterexample`, `metricalTheorem'_forall_rotations_counterexample`.
- Unipotent analogue of Lemma `\label{measure lemma}` (line 177):
  `volume_unipotentShear_sineDist_lt_le`.

## Formalization Notes

- **Erratum 4 (`\label{metrical theorem'}`, lines 149–176)**: Right-multiplying by `T(x_i)` fixes
  `ℝ^d × {0}` pointwise, so whenever a nonzero `w ∈ ℝ^{d+1}` satisfies
  `(Y_j M_i)⁻¹ w ∈ ℝ^d × {0}` for all `i, j`, the union
  `⋃ j, Y_j (⋃ i, M_i T(x_i) ℤ^{d+1} + g_i)` fails to be a dense forest for *every* `x` and `g`
  (`metricalTheorem'_literal_counterexample`, `metricalTheorem'_forall_rotations_counterexample`).
  See `Papers.arxiv_2303_14719.UnipotentMetrical` and `README.md#formalization-notes` for
  the sharp repairs.
-/

@[expose] public section

open scoped ENNReal Matrix RealInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2303_14719

local notation "Euc(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Sph(" n ")" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "eCLM" => Matrix.toEuclideanCLM (𝕜 := ℝ)
local notation "pMk" => Projectivization.mk ℝ
local notation "sphNe" => ne_zero_of_mem_unit_sphere

/-! ### Section 1: Unipotent Shear Matrices and Rotated Unions -/

section UnipotentShear
/-- The `(d + 1) × (d + 1)` upper-triangular unipotent shear matrix `T(x)` with `1` on the
diagonal, `x i` in entry `(i.castSucc, Fin.last d)`, and `0` elsewhere. -/
def unipotentShearMat {d : ℕ} (x : Fin d → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun r c ↦
    if r = c then 1 else if c = Fin.last d then if h : r.val < d then x ⟨r.val, h⟩ else 0 else 0

/-- Definitional unfolding of `unipotentShearMat`. -/
theorem unipotentShearMat_def {d : ℕ} (x : Fin d → ℝ) :
    unipotentShearMat x = Matrix.of fun r c ↦
      if r = c then 1 else if c = Fin.last d then if h : r.val < d then x ⟨r.val, h⟩ else 0
      else 0 := rfl

/-- Entrywise formula for `unipotentShearMat`. -/
@[simp, grind =]
theorem unipotentShearMat_apply {d : ℕ} (x : Fin d → ℝ) (r c : Fin (d + 1)) :
    unipotentShearMat x r c =
      if r = c then 1 else if c = Fin.last d then if h : r.val < d then x ⟨r.val, h⟩ else 0
      else 0 := rfl

/-- Last-column entry of `unipotentShearMat x` at row `i.castSucc`. -/
@[grind =]
theorem unipotentShearMat_apply_castSucc_last {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    unipotentShearMat x i.castSucc (Fin.last d) = x i := by
  simp [unipotentShearMat_apply, Fin.castSucc_ne_last i, i.isLt]

/-- At `x = 0`, `unipotentShearMat` is the identity matrix. -/
@[simp, grind =]
theorem unipotentShearMat_zero {d : ℕ} : unipotentShearMat (0 : Fin d → ℝ) = 1 := by
  ext r c; by_cases hrc : r = c
  · subst hrc; simp
  · simp only [unipotentShearMat_apply, hrc, ↓reduceIte, Matrix.one_apply_ne hrc]; split_ifs <;> rfl

/-- `x ↦ T(x)` is a homomorphism from `(Fin d → ℝ, +)` to matrix multiplication. -/
@[simp, grind =]
theorem unipotentShearMat_mul_add {d : ℕ} (x y : Fin d → ℝ) :
    unipotentShearMat x * unipotentShearMat y = unipotentShearMat (x + y) := by
  ext r c; rw [Matrix.mul_apply]; refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · rw [Finset.sum_eq_single (Fin.last d)]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fin.sum_univ_castSucc, Finset.sum_eq_single i]
      · simp [add_comm]
      · intro k _ hki
        have h1 : i.castSucc ≠ k.castSucc := fun h ↦ hki (Fin.castSucc_injective d h).symm
        simp [h1, Fin.castSucc_ne_last k]
      · intro h; exact absurd (Finset.mem_univ i) h
  · rw [Finset.sum_eq_single j.castSucc]
    · by_cases hrj : r = j.castSucc
      · subst hrj; simp
      · simp [hrj, Fin.castSucc_ne_last j]
    · intro k _ hkj; simp [hkj, Fin.castSucc_ne_last j]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Every unipotent shear matrix `T(x)` has determinant `1`. -/
@[simp, grind =]
theorem det_unipotentShearMat {d : ℕ} (x : Fin d → ℝ) : (unipotentShearMat x).det = 1 := by
  have htri : (unipotentShearMat x).BlockTriangular id := fun r c hrc ↦ by
    have hlt : c < r := hrc
    have hcl : c ≠ Fin.last d := fun h ↦ not_lt_of_ge (Fin.le_last r) (h ▸ hlt)
    simp [ne_of_gt hlt, hcl]
  rw [Matrix.det_of_isUpperTriangular htri]; simp

/-- The unipotent shear matrix `T(x)` viewed as an element of `GL (Fin (d + 1)) ℝ`. -/
noncomputable def unipotentShearGL {d : ℕ} (x : Fin d → ℝ) : GL (Fin (d + 1)) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (unipotentShearMat x)
    (by rw [det_unipotentShearMat]; exact one_ne_zero)

/-- Definitional unfolding of `unipotentShearGL`. -/
theorem unipotentShearGL_def {d : ℕ} (x : Fin d → ℝ) :
    unipotentShearGL x = Matrix.GeneralLinearGroup.mkOfDetNeZero (unipotentShearMat x)
      (by rw [det_unipotentShearMat]; exact one_ne_zero) := rfl

/-- Underlying matrix of `unipotentShearGL x`. -/
@[simp, grind =]
theorem unipotentShearGL_coe {d : ℕ} (x : Fin d → ℝ) :
    ((unipotentShearGL x : GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      unipotentShearMat x := rfl

/-- At `x = 0`, `unipotentShearGL` is `1`. -/
@[simp, grind =]
theorem unipotentShearGL_zero {d : ℕ} : unipotentShearGL (0 : Fin d → ℝ) = 1 :=
  Units.ext (by simp [unipotentShearGL_coe])

/-- Multiplication of unipotent shears adds their shear vectors. -/
@[simp, grind =]
theorem unipotentShearGL_mul_add {d : ℕ} (x y : Fin d → ℝ) :
    unipotentShearGL x * unipotentShearGL y = unipotentShearGL (x + y) :=
  Units.ext (unipotentShearMat_mul_add x y)

/-- The inverse of `unipotentShearGL x` is `unipotentShearGL (-x)`. -/
@[simp, grind =]
theorem unipotentShearGL_inv {d : ℕ} (x : Fin d → ℝ) :
    (unipotentShearGL x)⁻¹ = unipotentShearGL (-x) :=
  inv_eq_of_mul_eq_one_right
    (by rw [unipotentShearGL_mul_add, add_neg_cancel, unipotentShearGL_zero])

/-- Action of `T(x)` on the first `d` coordinates of a vector `v`. -/
@[simp, grind =]
theorem unipotentShearMat_mulVec_castSucc {d : ℕ} (x : Fin d → ℝ) (v : Fin (d + 1) → ℝ)
    (i : Fin d) :
    (unipotentShearMat x).mulVec v i.castSucc = v i.castSucc + x i * v (Fin.last d) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have h1 : i.castSucc ≠ k.castSucc := fun h ↦ hki (Fin.castSucc_injective d h).symm
    simp [h1, Fin.castSucc_ne_last k]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Action of `T(x)` on the last coordinate of a vector `v`. -/
@[simp, grind =]
theorem unipotentShearMat_mulVec_last {d : ℕ} (x : Fin d → ℝ) (v : Fin (d + 1) → ℝ) :
    (unipotentShearMat x).mulVec v (Fin.last d) = v (Fin.last d) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro k _ hkl; simp [hkl.symm, hkl]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Rotated union `⋃ j : Fin (d + 1), Y_j F` of `d + 1` rotated copies of `F ⊆ ℝ^{d+1}`. -/
def rotatedSetUnion {d : ℕ} (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (F : Set (EuclideanSpace ℝ (Fin (d + 1)))) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  ⋃ j : Fin (d + 1), (fun v : Euc(d + 1) ↦ WithLp.toLp 2 ((Y j).1.mulVec v)) '' F

/-- Definitional unfolding of `rotatedSetUnion`. -/
theorem rotatedSetUnion_def {d : ℕ}
    (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (F : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    rotatedSetUnion Y F =
      ⋃ j : Fin (d + 1), (fun v : Euc(d + 1) ↦ WithLp.toLp 2 ((Y j).1.mulVec v)) '' F := rfl

/-- Membership characterization for `rotatedSetUnion`. -/
@[simp, grind =]
theorem mem_rotatedSetUnion_iff {d : ℕ}
    {Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ}
    {F : Set (EuclideanSpace ℝ (Fin (d + 1)))} {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ rotatedSetUnion Y F ↔
      ∃ j : Fin (d + 1), ∃ v ∈ F, WithLp.toLp 2 ((Y j).1.mulVec v) = z := by
  simp [rotatedSetUnion_def]
end UnipotentShear

/-! ### Section 2: Helpers for `SO(d+1)`, `GL(d+1)`, and Rotated Grid Unions -/

section RotatedGridHelpers
private lemma gl_mul_inv_one {n : ℕ} (A : GL (Fin n) ℝ) : A.1 * A⁻¹.1 = 1 := by
  change (A * A⁻¹ : GL (Fin n) ℝ).1 = 1; simp

private lemma gl_inv_mul_one {n : ℕ} (A : GL (Fin n) ℝ) : A⁻¹.1 * A.1 = 1 := by
  change (A⁻¹ * A : GL (Fin n) ℝ).1 = 1; simp

/-- Canonical inclusion of `SO(n)` into `GL (Fin n) ℝ`. -/
noncomputable def soToGL {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    GL (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero R.1
    (by rw [(Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2]; exact one_ne_zero)

/-- Underlying matrix of `(soToGL R)⁻¹` equals `R⁻¹.1`. -/
@[grind =]
theorem soToGL_inv_coe {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (((soToGL R)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = R⁻¹.1 := by
  have h1 : (soToGL R)⁻¹.1 * ((soToGL R).1 * R⁻¹.1) = (soToGL R)⁻¹.1 := by
    rw [show (soToGL R).1 * R⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel R), Matrix.mul_one]
  rwa [← Matrix.mul_assoc, gl_inv_mul_one (soToGL R), Matrix.one_mul, eq_comm] at h1

private lemma gl_nonsing_inv_eq {n : ℕ} (A : GL (Fin n) ℝ) : A.1⁻¹ = A⁻¹.1 := by
  calc A.1⁻¹ = A.1⁻¹ * (A.1 * A⁻¹.1) := by rw [gl_mul_inv_one, Matrix.mul_one]
    _ = (A.1⁻¹ * A.1) * A⁻¹.1 := (Matrix.mul_assoc _ _ _).symm
    _ = A⁻¹.1 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr A.det_ne_zero), Matrix.one_mul]

/-- Decomposes `rotatedSetUnion Y (gridUnion A g)` as the `(d + 1) × k` double union of affine
grids `matrixGrid (soToGL (Y j) * A i).1 (Y_j g_i)`. -/
theorem rotatedSetUnion_gridUnion_eq_iUnion {d k : ℕ}
    (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (A : Fin k → GL (Fin (d + 1)) ℝ) (g : Fin k → Euc(d + 1)) :
    rotatedSetUnion Y (gridUnion A g) = ⋃ j : Fin (d + 1), ⋃ i : Fin k,
      matrixGrid (soToGL (Y j) * A i).1 (WithLp.toLp 2 ((Y j).1.mulVec (g i))) := by
  ext z; simp only [mem_rotatedSetUnion_iff, mem_gridUnion_iff, mem_matrixGrid_iff, Set.mem_iUnion]
  have hpt : ∀ (j : Fin (d + 1)) (i : Fin k) (q : Fin (d + 1) → ℤ),
      WithLp.toLp 2 ((Y j).1.mulVec (WithLp.toLp 2 ((A i).1.mulVec fun l ↦ (q l : ℝ)) + g i)) =
        WithLp.toLp 2 ((soToGL (Y j) * A i).1.mulVec fun l ↦ (q l : ℝ)) +
          WithLp.toLp 2 ((Y j).1.mulVec (g i)) := fun j i q ↦ by
    ext r; change ((Y j).1.mulVec ((A i).1.mulVec (fun l ↦ (q l : ℝ)) + g i)) r =
      ((soToGL (Y j) * A i).1.mulVec (fun l ↦ (q l : ℝ))) r + ((Y j).1.mulVec (g i)) r
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec]; rfl
  exact ⟨fun ⟨j, _, ⟨i, q, rfl⟩, h⟩ ↦ ⟨j, i, q, h.symm.trans (hpt j i q)⟩,
    fun ⟨j, i, q, h⟩ ↦ ⟨j, _, ⟨i, q, rfl⟩, (hpt j i q).trans h.symm⟩⟩

private lemma not_isDenseForest_rotated_of_common_last_zero {d k : ℕ}
    (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (M : Fin k → GL (Fin (d + 1)) ℝ) (w : Euc(d + 1)) (hw : w ≠ 0)
    (hlast : ∀ (j : Fin (d + 1)) (i : Fin k),
      ((M i)⁻¹.1.mulVec ((Y j)⁻¹.1.mulVec w)) (Fin.last d) = 0)
    (x : Fin k → Fin d → ℝ) (g : Fin k → Euc(d + 1)) :
    ¬ IsDenseForest (rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g)) := by
  by_cases hk : k = 0
  · subst hk
    rw [show rotatedSetUnion Y (gridUnion (fun i : Fin 0 ↦ M i * unipotentShearGL (x i)) g) = ∅ by
      ext z; simp [mem_rotatedSetUnion_iff, mem_gridUnion_iff]]
    exact not_isDenseForest_empty (Nat.succ_pos d)
  · set A : Fin ((d + 1) * k) → GL (Fin (d + 1)) ℝ := fun p ↦
      soToGL (Y (finProdFinEquiv.symm p).1) *
        (M (finProdFinEquiv.symm p).2 * unipotentShearGL (x (finProdFinEquiv.symm p).2))
    set g' : Fin ((d + 1) * k) → Euc(d + 1) := fun p ↦
      WithLp.toLp 2 ((Y (finProdFinEquiv.symm p).1).1.mulVec (g (finProdFinEquiv.symm p).2))
    have hEq : rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g) =
        gridUnion A g' := by
      rw [rotatedSetUnion_gridUnion_eq_iUnion]; ext z; simp only [Set.mem_iUnion, mem_gridUnion_iff]
      refine ⟨fun ⟨j, i, hz⟩ ↦ ⟨finProdFinEquiv (j, i), ?_⟩,
        fun ⟨p, hz⟩ ↦ ⟨(finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2, hz⟩⟩
      simpa only [A, g', Equiv.symm_apply_apply] using hz
    rw [hEq]; intro ⟨V, hV⟩
    let b : Sph(d + 1) := ⟨‖w‖⁻¹ • w, by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
    have hvis : ∀ ε > 0, ∀ a, HasDirectionalVisibility (gridUnion A g') ε a b :=
      fun ε hε a ↦ ⟨V ε / 2, half_pos (hV ε hε).1, (hV ε hε).2 a b⟩
    obtain ⟨p, hli⟩ := ((tfae_hasDirectionalVisibility_gridUnion A g' b).out 1 3).mp hvis
    set j := (finProdFinEquiv.symm p).1; set i := (finProdFinEquiv.symm p).2
    have hAinv : (A p)⁻¹.1 = unipotentShearMat (-(x i)) * (M i)⁻¹.1 * (Y j)⁻¹.1 := by
      dsimp [A]; rw [mul_inv_rev, mul_inv_rev, unipotentShearGL_inv]
      change unipotentShearMat (-(x i)) * (M i)⁻¹.1 * (soToGL (Y j))⁻¹.1 = _; rw [soToGL_inv_coe]
    exact hli.ne_zero (Fin.last d) <| by
      change ((A p)⁻¹.1.mulVec (‖w‖⁻¹ • (w : Fin (d + 1) → ℝ))) (Fin.last d) = 0
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hAinv, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unipotentShearMat_mulVec_last, hlast j i,
        mul_zero]
end RotatedGridHelpers

/-! ### Section 3: Erratum 4 Compiling Counterexamples -/

section Erratum4Counterexamples
private def cyclicRotMat (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ := match j with
  | 0 => Matrix.of fun r c ↦ match r, c with | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0
  | 1 => Matrix.of fun r c ↦ match r, c with | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => 1 | _, _ => 0
  | 2 => 1

private def cyclicRotSO (j : Fin 3) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨cyclicRotMat j, by
    rw [Matrix.mem_specialOrthogonalGroup_iff]; fin_cases j
    · refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, by simp [cyclicRotMat, Matrix.det_fin_three]⟩
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [cyclicRotMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
    · refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, by simp [cyclicRotMat, Matrix.det_fin_three]⟩
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [cyclicRotMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
    · exact ⟨one_mem _, Matrix.det_one⟩⟩

/-- **Erratum 4 concrete counterexample (`d = 2`, arbitrary `k`)**: with the three cyclic rotations
`Y : Fin 3 → SO(3)` satisfying `Y j *ᵥ e₂ = e_j` and the unimodular matrix
`M = [[1, 0, 0], [1, 1, 0], [1, 0, 1]] ∈ GL_3(ℝ)`, for **every** `x : Fin k → (Fin 2 → ℝ)` and
**every** `g : Fin k → ℝ³`, the rotated union
`rotatedSetUnion Y (gridUnion (fun i ↦ M * unipotentShearGL (x i)) g)` is **never** a dense
forest — refuting the literal right-shear statement on a set of full Lebesgue measure. -/
theorem metricalTheorem'_literal_counterexample (k : ℕ) :
    ∃ (Y : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (M : Fin k → GL (Fin 3) ℝ),
      (∀ j : Fin 3, (Y j).1.mulVec (Pi.single (Fin.last 2) (1 : ℝ)) = Pi.single j (1 : ℝ)) ∧
      ∀ (x : Fin k → Fin 2 → ℝ) (g : Fin k → EuclideanSpace ℝ (Fin 3)), ¬ IsDenseForest
            (rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g)) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c ↦ match r, c with
    | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 2 => 1 | _, _ => 0
  let M₀ : GL (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero A (by simp [A, Matrix.det_fin_three])
  refine ⟨cyclicRotSO, fun _ ↦ M₀, fun j ↦ ?_, fun x g ↦ ?_⟩
  · ext r; fin_cases j <;> fin_cases r <;>
      simp [cyclicRotSO, cyclicRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · let w : Euc(3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    refine not_isDenseForest_rotated_of_common_last_zero cyclicRotSO (fun _ ↦ M₀) w
      (fun h0 ↦ by have := congrArg (fun v : Euc(3) ↦ v 0) h0; simp [w] at this)
      (fun j _ ↦ ?_) x g
    have hYj_fix : (cyclicRotSO j).1.mulVec (w : Fin 3 → ℝ) = (w : Fin 3 → ℝ) := by
      ext r; fin_cases j <;> fin_cases r <;>
        simp [cyclicRotSO, cyclicRotMat, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hYj_inv_fix : (cyclicRotSO j)⁻¹.1.mulVec (w : Fin 3 → ℝ) = (w : Fin 3 → ℝ) := by
      have h1 : (cyclicRotSO j)⁻¹.1 * (cyclicRotSO j).1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel (cyclicRotSO j))
      rw [← hYj_fix, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, hYj_fix]
    have hAe0 : M₀.1.mulVec (Pi.single (0 : Fin 3) (1 : ℝ)) = (w : Fin 3 → ℝ) := by
      ext r; fin_cases r <;> simp [M₀, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hM0inv : M₀⁻¹.1.mulVec (w : Fin 3 → ℝ) = Pi.single (0 : Fin 3) (1 : ℝ) := by
      rw [← hAe0, Matrix.mulVec_mulVec, show M₀⁻¹.1 * M₀.1 = 1 from by
        change (M₀⁻¹ * M₀ : GL (Fin 3) ℝ).1 = 1; simp, Matrix.one_mulVec]
    rw [hYj_inv_fix, hM0inv]; simp

/-- **Erratum 4 universal `d = 2` counterexample**: for **every** triple of rotations
`Y : Fin 3 → SO(3)` and every `k : ℕ`, there exists `M₀ ∈ GL_3(ℝ)` such that taking `M_i = M₀`
yields a rotated right-sheared grid union that is **never** a dense forest for *any*
`x : Fin k → (Fin 2 → ℝ)` and *any* `g : Fin k → ℝ³`. -/
theorem metricalTheorem'_forall_rotations_counterexample (k : ℕ)
    (Y : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ M₀ : GL (Fin 3) ℝ, ∀ (x : Fin k → Fin 2 → ℝ) (g : Fin k → EuclideanSpace ℝ (Fin 3)),
        ¬ IsDenseForest
            (rotatedSetUnion Y (gridUnion (fun i ↦ M₀ * unipotentShearGL (x i)) g)) := by
  let colsMat : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun v ↦ Matrix.of fun r j ↦ ((Y j)⁻¹.1.mulVec v) r
  let P : (Fin 3 → ℝ) → ℝ := fun v ↦ (colsMat v).det
  have hP_cont : Continuous P := Continuous.matrix_det <|
    continuous_pi fun r ↦ continuous_pi fun j ↦
      show Continuous fun v : Fin 3 → ℝ ↦ ∑ l : Fin 3, (Y j)⁻¹.1 r l * v l by fun_prop
  have hP_odd : ∀ v : Fin 3 → ℝ, P (-v) = -P v := fun v ↦ by
    have hneg : colsMat (-v) = (-1 : ℝ) • colsMat v := by ext r j; simp [colsMat, Matrix.mulVec_neg]
    rw [show P (-v) = (colsMat (-v)).det from rfl, hneg, Matrix.det_smul]; norm_num [P]
  let γ : ℝ → Fin 3 → ℝ := fun θ ↦ ![Real.cos θ, Real.sin θ, 0]
  have hγ_cont : Continuous γ := continuous_pi fun i ↦ by
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
    · exact continuous_const
  have hγ_ne : ∀ θ : ℝ, γ θ ≠ 0 := fun θ h0 ↦ by
    have h0' : Real.cos θ = 0 := by simpa [γ] using congrFun h0 0
    have h1' : Real.sin θ = 0 := by simpa [γ] using congrFun h0 1
    have hsc := Real.sin_sq_add_cos_sq θ; rw [h0', h1'] at hsc; norm_num at hsc
  have hγ_pi : γ Real.pi = -(γ 0) := by ext i; fin_cases i <;> simp [γ]
  obtain ⟨θ₀, -, hθ₀⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, (P ∘ γ) θ = 0 := by
    have hcont : ContinuousOn (P ∘ γ) (Set.Icc 0 Real.pi) := (hP_cont.comp hγ_cont).continuousOn
    have hpi : (P ∘ γ) Real.pi = -((P ∘ γ) 0) := by
      change P (γ Real.pi) = -P (γ 0); rw [hγ_pi, hP_odd]
    rcases le_total ((P ∘ γ) 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hcont ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hcont ⟨by linarith, hge⟩
  set w0 : Fin 3 → ℝ := γ θ₀
  obtain ⟨n, hn_ne, hn_zero⟩ := Matrix.exists_mulVec_eq_zero_iff (M := (colsMat w0)ᵀ).mpr
    (by rw [Matrix.det_transpose]; exact hθ₀)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin 3, n r₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hn_ne (funext hall)
  let e : Fin 3 ≃ Fin 3 := Equiv.swap (Fin.last 2) r₀
  let Nmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c ↦
    if r = Fin.last 2 then n c else if c = e r then 1 else 0
  have hdetN : Nmat.det ≠ 0 := by
    fin_cases r₀
    · rw [show Nmat.det = -(n 0) by simp [Nmat, e, Matrix.det_fin_three, Equiv.swap_apply_def]]
      exact neg_ne_zero.mpr hr₀
    · rw [show Nmat.det = -(n 1) by simp [Nmat, e, Matrix.det_fin_three, Equiv.swap_apply_def]]
      exact neg_ne_zero.mpr hr₀
    · rw [show Nmat.det = n 2 by simp [Nmat, e, Matrix.det_fin_three]]; exact hr₀
  let Ngl : GL (Fin 3) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero Nmat hdetN
  refine ⟨Ngl⁻¹, fun x g ↦ ?_⟩
  refine not_isDenseForest_rotated_of_common_last_zero Y (fun _ ↦ Ngl⁻¹) (WithLp.toLp 2 w0)
    (fun h0 ↦ hγ_ne θ₀ (funext fun r ↦ congrArg (fun v : Euc(3) ↦ v r) h0)) (fun j _ ↦ ?_) x g
  rw [inv_inv]; change (Nmat.mulVec ((Y j)⁻¹.1.mulVec w0)) (Fin.last 2) = 0
  simpa [Nmat, colsMat, Matrix.mulVec, dotProduct, mul_comm] using congrFun hn_zero j
end Erratum4Counterexamples

/-! ### Section 4: Unified Unipotent Projective-Distance Measure Bound -/

section MeasureBound
private lemma volume_pi_Icc_le {d : ℕ} (a b : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hle : ∀ i : Fin d, b i - a i ≤ s) :
    volume (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)) ≤ ENNReal.ofReal (s ^ d) := by
  rw [MeasureTheory.volume_pi_pi]
  calc ∏ i : Fin d, volume (Set.Icc (a i) (b i))
      = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by simp [Real.volume_Icc]
    _ ≤ ∏ _i : Fin d, ENNReal.ofReal s :=
        Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal (hle i)
    _ = ENNReal.ofReal (s ^ d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hs]

private lemma toEuclideanCLE_opNorm_pos {d : ℕ} (L : Euc(d + 1) ≃L[ℝ] Euc(d + 1)) :
    0 < ‖(L : Euc(d + 1) →L[ℝ] Euc(d + 1))‖ := by
  by_contra hle; push Not at hle
  have h0 : (L : Euc(d + 1) →L[ℝ] Euc(d + 1)) = 0 := norm_le_zero_iff.mp hle
  let e0 : Euc(d + 1) := EuclideanSpace.single (Fin.last d) 1
  have he0 : e0 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : Euc(d + 1) ↦ v (Fin.last d)) h; simp [e0] at this
  exact he0 (L.injective (by simpa using congrArg (fun f : _ →L[ℝ] _ ↦ f e0) h0))

private lemma abs_div_last_sub_le_of_sineDist_lt {d : ℕ} {w v : Euc(d + 1)} (hw : w ≠ 0)
    (hv : v ≠ 0) {c₀ W η : ℝ} (hc₀ : 0 < c₀) (hW : ‖w‖ ≤ W) (hcw : c₀ ≤ |w (Fin.last d)|)
    (hvL : v (Fin.last d) ≠ 0) (hsd_le : (pMk w hw).sineDist (pMk v hv) ≤ η)
    (hsd_lt : (pMk w hw).sineDist (pMk v hv) < c₀ / (2 * ‖w‖)) (i : Fin d) :
    |v i.castSucc / v (Fin.last d) - w i.castSucc / w (Fin.last d)| ≤
      (1 + W / c₀) * (2 * W / c₀) * η := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hW_pos : 0 < W := hw_pos.trans_le hW; have hvL_pos : 0 < |v (Fin.last d)| := abs_pos.mpr hvL
  have hwL_ne : w (Fin.last d) ≠ 0 := abs_pos.mp (hc₀.trans_le hcw)
  let c : ℝ := ⟪v, w⟫ / ‖w‖ ^ 2
  have hproj : ‖v - c • w‖ = ‖v‖ * (pMk v hv).sineDist (pMk w hw) := by
    rw [Projectivization.sineDist_eq_norm_sub_proj_div hv hw, mul_div_cancel₀ _ hv_pos.ne']
  have hv_div : ‖v‖ / |v (Fin.last d)| ≤ 2 * W / c₀ := by
    let c' : ℝ := ⟪w, v⟫ / ‖v‖ ^ 2
    have hproj' : ‖w - c' • v‖ = ‖w‖ * (pMk w hw).sineDist (pMk v hv) := by
      rw [Projectivization.sineDist_eq_norm_sub_proj_div hw hv, mul_div_cancel₀ _ hw_pos.ne']
    have hc'_le : |c'| * ‖v‖ ≤ ‖w‖ := by
      have h1 := abs_real_inner_le_norm w v; dsimp [c']
      rw [abs_div, abs_of_pos (sq_pos_of_pos hv_pos), div_mul_eq_mul_div,
        div_le_iff₀ (sq_pos_of_pos hv_pos)]; nlinarith
    have hlast' : |w (Fin.last d) - c' * v (Fin.last d)| ≤ ‖w - c' • v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - c' • v) (Fin.last d)
    have hbd : ‖w - c' • v‖ ≤ c₀ / 2 := by
      rw [hproj']
      exact (mul_le_mul_of_nonneg_left hsd_lt.le hw_pos.le).trans_eq (by field_simp [hw_pos.ne'])
    have hsub_ge : c₀ / 2 ≤ |c'| * |v (Fin.last d)| := by
      have htri := abs_sub_abs_le_abs_sub (w (Fin.last d)) (c' * v (Fin.last d))
      rw [abs_mul] at htri; linarith
    have hprod_W : c₀ / 2 ≤ W * (|v (Fin.last d)| / ‖v‖) := calc
      c₀ / 2 ≤ |c'| * |v (Fin.last d)| := hsub_ge
      _ = (|c'| * ‖v‖) * (|v (Fin.last d)| / ‖v‖) := by field_simp [hv_pos.ne']
      _ ≤ ‖w‖ * (|v (Fin.last d)| / ‖v‖) := mul_le_mul_of_nonneg_right hc'_le (by positivity)
      _ ≤ W * (|v (Fin.last d)| / ‖v‖) := mul_le_mul_of_nonneg_right hW (by positivity)
    rw [div_le_div_iff₀ hvL_pos hc₀]; have hmul := mul_le_mul_of_nonneg_right hprod_W hv_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hv_pos.ne'] at hmul; linarith
  have halg : v i.castSucc / v (Fin.last d) - w i.castSucc / w (Fin.last d) =
      ((v i.castSucc - c * w i.castSucc) -
        (v (Fin.last d) - c * w (Fin.last d)) * (w i.castSucc / w (Fin.last d))) /
        v (Fin.last d) := by field_simp [hvL, hwL_ne]; ring
  have h1 : |v i.castSucc - c * w i.castSucc| ≤ ‖v - c • w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - c • w) i.castSucc
  have h2 : |v (Fin.last d) - c * w (Fin.last d)| ≤ ‖v - c • w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - c • w) (Fin.last d)
  have h3 : |w i.castSucc / w (Fin.last d)| ≤ W / c₀ := by
    rw [abs_div]; exact div_le_div₀ hW_pos.le
      ((show |w i.castSucc| ≤ ‖w‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i.castSucc).trans hW) hc₀ hcw
  rw [halg, abs_div]
  calc _ ≤ (|v i.castSucc - c * w i.castSucc| +
          |v (Fin.last d) - c * w (Fin.last d)| * |w i.castSucc / w (Fin.last d)|) /
        |v (Fin.last d)| := div_le_div_of_nonneg_right (by
        simpa [abs_mul] using abs_sub (v i.castSucc - c * w i.castSucc)
          ((v (Fin.last d) - c * w (Fin.last d)) * (w i.castSucc / w (Fin.last d)))) hvL_pos.le
    _ ≤ (‖v - c • w‖ + ‖v - c • w‖ * (W / c₀)) / |v (Fin.last d)| := div_le_div_of_nonneg_right
          (add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _))) hvL_pos.le
    _ = (1 + W / c₀) * (‖v‖ / |v (Fin.last d)|) * (pMk v hv).sineDist (pMk w hw) := by
        rw [hproj]; ring
    _ ≤ (1 + W / c₀) * (2 * W / c₀) * η := by
        rw [Projectivization.sineDist_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hv_div (by positivity)) hsd_le
          (Projectivization.sineDist_nonneg _ _) (by positivity)

/-- **Unified unipotent projective-distance measure bound**: given a compact cube `B_R = [-R, R]^d`,
an invertible matrix `A ∈ GL_{d+1}(ℝ)`, and `c₀ > 0`, there exists `C_meas > 0` (depending only on
`d, R, A, c₀`, independent of both `b` and `p`) such that for every unit direction `b ∈ S^d` with
`|((A⁻¹) b) (Fin.last d)| ≥ c₀`, every `p ∈ ℝ^{d+1}`, and every `η ≥ 0`,
`volume { x ∈ B_R | d_sin([b], [A T(x) p]) < η } ≤ ENNReal.ofReal (C_meas * η ^ d)`. -/
theorem volume_unipotentShear_sineDist_lt_le {d : ℕ} {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (A : GL (Fin (d + 1)) ℝ) :
    ∃ C_meas > 0, ∀ (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
        c₀ ≤ |((A⁻¹).1.mulVec (b : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)| →
        ∀ (p : EuclideanSpace ℝ (Fin (d + 1))) (η : ℝ), 0 ≤ η → volume
            {x : Fin d → ℝ | (∀ i : Fin d, x i ∈ Set.Icc (-R) R) ∧
              ∃ hAp : WithLp.toLp 2 ((A.1 * unipotentShearMat x).mulVec p) ≠ 0,
                Projectivization.sineDist
                  (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
                    (ne_zero_of_mem_unit_sphere b))
                  (Projectivization.mk ℝ
                    (WithLp.toLp 2 ((A.1 * unipotentShearMat x).mulVec p)) hAp) < η} ≤
            ENNReal.ofReal (C_meas * η ^ d) := by
  let L : Euc(d + 1) ≃L[ℝ] Euc(d + 1) := A.1.toEuclideanCLE A.det_ne_zero
  set W : ℝ := ‖(L.symm : Euc(d + 1) →L[ℝ] Euc(d + 1))‖
  set K : ℝ := W * ‖(L : Euc(d + 1) →L[ℝ] Euc(d + 1))‖
  have hW_pos : 0 < W := toEuclideanCLE_opNorm_pos L.symm
  have hK_pos : 0 < K := mul_pos hW_pos (toEuclideanCLE_opNorm_pos L)
  set η_thr : ℝ := c₀ / (2 * K * W); have hη_thr_pos : 0 < η_thr := by positivity
  set C₄ : ℝ := (1 + W / c₀) * (2 * W / c₀) * K
  set C_meas : ℝ := max ((2 * R / η_thr) ^ d) ((2 * C₄) ^ d)
  have hC_meas_pos : 0 < C_meas := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_meas, hC_meas_pos, fun b hcw p η hη ↦ ?_⟩
  let w : Euc(d + 1) := L.symm b.1
  have hw_eq : ∀ r : Fin (d + 1), w r = ((A⁻¹).1.mulVec b.1) r := fun r ↦ by
    change (L.symm b.1) r = _; rw [Matrix.toEuclideanCLE_symm_apply, gl_nonsing_inv_eq]; rfl
  have hw_ne : w ≠ 0 := fun h0 ↦ sphNe b (by simpa [w] using congrArg L h0)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_le_W : ‖w‖ ≤ W := by
    simpa [w, W, norm_eq_of_mem_sphere b, mul_one] using
      (L.symm : Euc(d + 1) →L[ℝ] Euc(d + 1)).le_opNorm b.1
  have hcw' : c₀ ≤ |w (Fin.last d)| := by rwa [hw_eq]
  have hwL_ne : w (Fin.last d) ≠ 0 := abs_pos.mp (hc₀.trans_le hcw')
  set S : Set (Fin d → ℝ) := {x : Fin d → ℝ | (∀ i : Fin d, x i ∈ Set.Icc (-R) R) ∧
      ∃ hAp : WithLp.toLp 2 ((A.1 * unipotentShearMat x).mulVec p) ≠ 0,
        (pMk b.1 (sphNe b)).sineDist
          (pMk (WithLp.toLp 2 ((A.1 * unipotentShearMat x).mulVec p)) hAp) < η}
  by_cases hlarge : η_thr ≤ η
  · calc volume S ≤ volume (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R) :=
          measure_mono fun x hx i _ ↦ hx.1 i
      _ ≤ ENNReal.ofReal ((2 * R) ^ d) :=
          volume_pi_Icc_le (fun _ ↦ -R) (fun _ ↦ R) (by positivity) fun _ ↦ by linarith
      _ ≤ ENNReal.ofReal (C_meas * η ^ d) := ENNReal.ofReal_le_ofReal <| by
          rw [show (2 * R) ^ d = (2 * R / η_thr) ^ d * η_thr ^ d by
            rw [← mul_pow, div_mul_cancel₀ _ hη_thr_pos.ne']]
          exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hη_thr_pos.le hlarge d)
            (by positivity) hC_meas_pos.le
  · push Not at hlarge
    have hKη_lt : K * η < c₀ / (2 * ‖w‖) := calc
      K * η < K * η_thr := mul_lt_mul_of_pos_left hlarge hK_pos
      _ = c₀ / (2 * W) := by dsimp [η_thr]; field_simp [hK_pos.ne', hW_pos.ne']
      _ ≤ c₀ / (2 * ‖w‖) := div_le_div_of_nonneg_left hc₀.le (by positivity) (by linarith)
    have hsd_tr : ∀ x : Fin d → ℝ,
        ∀ hAp : WithLp.toLp 2 ((A.1 * unipotentShearMat x).mulVec p) ≠ 0,
        (pMk b.1 (sphNe b)).sineDist
          (pMk (WithLp.toLp 2 ((A.1 * unipotentShearMat x).mulVec p)) hAp) < η →
        ∃ hv : WithLp.toLp 2 ((unipotentShearMat x).mulVec p) ≠ 0, (pMk w hw_ne).sineDist
            (pMk (WithLp.toLp 2 ((unipotentShearMat x).mulVec p)) hv) ≤ K * η :=
      fun x hAp hdist ↦ by
        let v : Euc(d + 1) := WithLp.toLp 2 ((unipotentShearMat x).mulVec p)
        have hLv : L v = WithLp.toLp 2 ((A.1 * unipotentShearMat x).mulVec p) := by
          ext r; rw [Matrix.toEuclideanCLE_apply]
          change (A.1.mulVec ((unipotentShearMat x).mulVec p)) r = _; rw [Matrix.mulVec_mulVec]
        have hv_ne : v ≠ 0 := fun h0 ↦ hAp (by rw [← hLv, h0, map_zero])
        have hmap := Projectivization.sineDist_map_le_opNorm_mul_opNorm_inv L.symm
          (pMk b.1 (sphNe b)) (pMk (L v) (hLv.symm ▸ hAp))
        rw [show Projectivization.map L.symm.toLinearMap L.symm.injective (pMk b.1 (sphNe b)) =
              pMk w hw_ne by rw [Projectivization.map_mk]; rfl,
            show Projectivization.map L.symm.toLinearMap L.symm.injective
              (pMk (L v) (hLv.symm ▸ hAp)) = pMk v hv_ne by
              rw [Projectivization.map_mk]
              exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simp⟩,
            show pMk (L v) (hLv.symm ▸ hAp) =
              pMk (WithLp.toLp 2 ((A.1 * unipotentShearMat x).mulVec p)) hAp from
              (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simpa using hLv.symm⟩] at hmap
        exact ⟨hv_ne, hmap.trans (mul_le_mul_of_nonneg_left hdist.le hK_pos.le)⟩
    by_cases hpL : p (Fin.last d) = 0
    · have hemp : S = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨-, hAp, hdist⟩
        obtain ⟨hv_ne, hsd_le⟩ := hsd_tr x hAp hdist
        set v : Euc(d + 1) := WithLp.toLp 2 ((unipotentShearMat x).mulVec p)
        have hv_last : v (Fin.last d) = 0 := by
          change ((unipotentShearMat x).mulVec p) (Fin.last d) = 0
          rw [unipotentShearMat_mulVec_last, hpL]
        have hsd_ge : c₀ / ‖w‖ ≤ (pMk w hw_ne).sineDist (pMk v hv_ne) := by
          rw [Projectivization.sineDist_eq_norm_sub_proj_div hw_ne hv_ne]
          exact div_le_div_of_nonneg_right (hcw'.trans (by
            simpa [Real.norm_eq_abs, hv_last] using
              PiLp.norm_apply_le (w - (⟪w, v⟫ / ‖v‖ ^ 2) • v) (Fin.last d))) hw_pos.le
        have hhalf : c₀ / (2 * ‖w‖) < c₀ / ‖w‖ := by
          rw [div_lt_div_iff₀ (by positivity) hw_pos]; nlinarith
        linarith
      rw [hemp, measure_empty]; exact bot_le
    · let center : Fin d → ℝ :=
        fun i ↦ w i.castSucc / w (Fin.last d) - p i.castSucc / p (Fin.last d)
      have hsub : S ⊆ Set.pi Set.univ (fun i : Fin d ↦
          Set.Icc (center i - C₄ * η) (center i + C₄ * η)) := by
        rintro x ⟨-, hAp, hdist⟩ i _; obtain ⟨hv_ne, hsd_le⟩ := hsd_tr x hAp hdist
        set v : Euc(d + 1) := WithLp.toLp 2 ((unipotentShearMat x).mulVec p)
        have hvL : v (Fin.last d) = p (Fin.last d) := unipotentShearMat_mulVec_last x p
        have hdiff := abs_div_last_sub_le_of_sineDist_lt hw_ne hv_ne hc₀ hw_le_W hcw'
          (hvL.symm ▸ hpL) hsd_le (hsd_le.trans_lt hKη_lt) i
        have hxi_eq : x i - center i =
            v i.castSucc / v (Fin.last d) - w i.castSucc / w (Fin.last d) := by
          have hv_i : v i.castSucc = p i.castSucc + x i * p (Fin.last d) :=
            unipotentShearMat_mulVec_castSucc x p i
          dsimp [center]; rw [hvL, hv_i]; field_simp [hpL, hwL_ne]; ring
        have habs : |x i - center i| ≤ C₄ * η := by
          rw [hxi_eq]; exact hdiff.trans_eq (by dsimp [C₄]; ring)
        exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
      calc volume S ≤ volume (Set.pi Set.univ fun i : Fin d ↦
              Set.Icc (center i - C₄ * η) (center i + C₄ * η)) := measure_mono hsub
        _ ≤ ENNReal.ofReal ((2 * C₄ * η) ^ d) :=
            volume_pi_Icc_le _ _ (by positivity) fun _ ↦ by linarith
        _ = ENNReal.ofReal ((2 * C₄) ^ d * η ^ d) := by rw [mul_pow]
        _ ≤ ENNReal.ofReal (C_meas * η ^ d) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
end MeasureBound

end Papers.arxiv_2303_14719
