module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Kalarickal, David Rotunno, Salil
   Singh, and Tomasz Tkocz, "Convexity properties of sections of 1-symmetric bodies and
   Rademacher sums", arXiv:2312.13922 (v3), https://arxiv.org/abs/2312.13922 (published in
   Proc. Amer. Math. Soc. Ser. B 12 (2025), 187-196). Original paper copyright (c) 2023-2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Geometry.Convex.Busemann.IntersectionBody
public import PaperLib.Geometry.Convex.LpProjectionBody.Bodies

import PaperLib.Geometry.Convex.Busemann.IntersectionWitnesses
import PaperLib.Optimization.VariationalAnalysis.OrderStatisticSubdiff

/-!
# Sections of $1$-Symmetric Convex Bodies, Schur-Concavity, and $\ell_\infty$ Monotonicity

Formalization of Section 1 (`eq:VK-def`, `eq:VKa-def`, Theorem 1 / `thm:Schur`, Theorem 2 /
`thm:Bus`, Aliev's cube theorem), Section 2.1 (proof of Theorem 1), and Section 3.1 (Aliev's
extreme-point lemma extension for origin-symmetric bodies and Theorem 6 / `thm:l_infty`) of
Joseph Kalarickal, David Rotunno, Salil Singh, and Tomasz Tkocz, *"Convexity properties of
sections of 1-symmetric bodies and Rademacher sums"* (`arXiv:2312.13922v3`), proved under standard
Lean axioms.

## Main declarations

* **Symmetries and $1$-symmetric convex bodies (`Papers.arxiv_2312_13922`)**:
  - `Papers.arxiv_2312_13922.coordReflection`, `Papers.arxiv_2312_13922.coordPermIso`,
    `Papers.arxiv_2312_13922.signFlipIso`, `Papers.arxiv_2312_13922.absVec`:
    coordinate reflections, coordinate permutations, sign flips, and coordinatewise absolute value
    on `EuclideanSpace ℝ (Fin n)`.
  - `Papers.arxiv_2312_13922.IsUnconditional`,
    `Papers.arxiv_2312_13922.IsCoordPermInvariant`, `Papers.arxiv_2312_13922.IsOneSymmetric`,
    `Papers.arxiv_2312_13922.IsOneSymmetricConvexBody`,
    `Papers.arxiv_2312_13922.IsOneSymmetricConvexBody.isCenteredSymmetricConvexBody`,
    `Papers.arxiv_2312_13922.isOneSymmetricConvexBody_iff_centeredSymmetric`:
    coordinate-hyperplane symmetry, permutation invariance, $1$-symmetric convex bodies, and
    bridges to `Convex.IsCenteredSymmetricConvexBody`.
* **Chessboard cutting functional and Theorem 1 (`thm:Schur`)**:
  - `Papers.arxiv_2312_13922.posOrthant`, `Papers.arxiv_2312_13922.IsSchurConvexOn`,
    `Papers.arxiv_2312_13922.IsSchurConcaveOn`,
    `Papers.arxiv_2312_13922.weightedSectionVolume` (`eq:VKa-def`),
    `Papers.arxiv_2312_13922.affineSectionChessboardSlice`,
    `Papers.arxiv_2312_13922.chessboardConstant` (`eq:VK-def`).
  - `Papers.arxiv_2312_13922.chessboardConstant_eq_sSup_weightedSectionVolume`,
    `Papers.arxiv_2312_13922.isGreatest_chessboardConstant_of_isCenteredSymmetricConvexBody`:
    reduction of $\beta_K$ to central sections for arbitrary origin-symmetric convex bodies.
  - `Papers.arxiv_2312_13922.isSchurConvexOn_busemannSectionNorm`,
    `Papers.arxiv_2312_13922.isSchurConcaveOn_weightedSectionVolume_posOrthant`,
    `Papers.arxiv_2312_13922.isSchurConcaveOn_weightedSectionVolume_posOrthant_ne_zero`,
    `Papers.arxiv_2312_13922.chessboardConstant_eq_of_isOneSymmetricConvexBody`,
    `Papers.arxiv_2312_13922.isGreatest_chessboardConstant_of_isOneSymmetricConvexBody`: Theorem 1
    (`thm:Schur`) and diagonal maximization
    $\beta_K = \sqrt{n}\,\mathrm{vol}_{n-1}(K \cap (1,\dots,1)^\perp)$.
* **Busemann's theorem (`thm:Bus`, Theorem 2)**:
  - `Papers.arxiv_2312_13922.busemannMinkowskiSpace`,
    `Papers.arxiv_2312_13922.norm_busemannMinkowskiSpace_eq`,
    `Papers.arxiv_2312_13922.busemannSectionNorm_isNorm`: `MinkowskiNormedSpace` and norm
    axioms for $N_K$.
* **$\ell_\infty$ monotonicity and Aliev's lemma (`thm:l_infty`, Theorem 6)**:
  - `Papers.arxiv_2312_13922.exists_signVec_le_busemannSectionNorm_of_mem_linfUnitBall`:
    extreme-point attainment on $[-1, 1]^n$ for arbitrary origin-symmetric convex bodies.
  - `Papers.arxiv_2312_13922.busemannSectionNorm_update_mono`,
    `Papers.arxiv_2312_13922.busemannSectionNorm_mono_on_posOrthant`,
    `Papers.arxiv_2312_13922.isGreatest_busemannSectionNorm_unitCube`: coordinatewise
    monotonicity of $N_K$ on $\mathbb{R}_+^n$ and attainment of
    $\max_{x \in [0, 1]^n} N_K(x) = N_K(1, \dots, 1)$.
* **Concrete non-degenerate witnesses**:
  - `Papers.arxiv_2312_13922.unitCubeBody` ($Q_n = [-1/2, 1/2]^n$),
    `Papers.arxiv_2312_13922.isOneSymmetricConvexBody_unitCubeBody`,
    `Papers.arxiv_2312_13922.isOneSymmetricConvexBody_l1UnitBall`,
    `Papers.arxiv_2312_13922.isOneSymmetricConvexBody_lpUnitBall`,
    `Papers.arxiv_2312_13922.isOneSymmetricConvexBody_closedBall`,
    `Papers.arxiv_2312_13922.chessboardConstant_unitCubeBody_eq`,
    `Papers.arxiv_2312_13922.chessboardConstant_closedBall_fin_two`,
    `Papers.arxiv_2312_13922.chessboardConstant_closedBall_fin_three`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.13922v3`):
* Section 1 (`eq:VK-def`, `eq:VKa-def`, lines 107–119):
  `Papers.arxiv_2312_13922.affineSectionChessboardSlice`,
  `Papers.arxiv_2312_13922.chessboardConstant`,
  `Papers.arxiv_2312_13922.weightedSectionVolume`,
  `Papers.arxiv_2312_13922.chessboardConstant_eq_sSup_weightedSectionVolume`,
  `Papers.arxiv_2312_13922.isGreatest_chessboardConstant_of_isCenteredSymmetricConvexBody`,
  `Papers.arxiv_2312_13922.chessboardConstant_unitCubeBody_eq`.
* Section 1 (majorization & $1$-symmetry, lines 121–134):
  `Papers.arxiv_2312_13922.posOrthant`, `Papers.arxiv_2312_13922.IsSchurConvexOn`,
  `Papers.arxiv_2312_13922.IsSchurConcaveOn`,
  `Papers.arxiv_2312_13922.simplex_min_majorizedBy`,
  `Papers.arxiv_2312_13922.simplex_majorizedBy_basis`,
  `Papers.arxiv_2312_13922.IsUnconditional`,
  `Papers.arxiv_2312_13922.IsCoordPermInvariant`, `Papers.arxiv_2312_13922.IsOneSymmetric`,
  `Papers.arxiv_2312_13922.IsOneSymmetricConvexBody`.
* Section 1 & Section 2.1 (`thm:Schur`, lines 136–138 and 201–216):
  `Papers.arxiv_2312_13922.isSchurConvexOn_busemannSectionNorm`,
  `Papers.arxiv_2312_13922.isSchurConcaveOn_weightedSectionVolume_posOrthant`,
  `Papers.arxiv_2312_13922.isSchurConcaveOn_weightedSectionVolume_posOrthant_ne_zero`,
  `Papers.arxiv_2312_13922.chessboardConstant_eq_of_isOneSymmetricConvexBody`,
  `Papers.arxiv_2312_13922.isGreatest_chessboardConstant_of_isOneSymmetricConvexBody`.
* Section 1 (`thm:Bus`, `eq:def-N`, lines 143–149):
  `Papers.arxiv_2312_13922.busemannMinkowskiSpace`,
  `Papers.arxiv_2312_13922.norm_busemannMinkowskiSpace_eq`,
  `Papers.arxiv_2312_13922.busemannSectionNorm_isNorm`.
* Section 3.1 (lines 282–288, `thm:l_infty`):
  `Papers.arxiv_2312_13922.exists_signVec_le_busemannSectionNorm_of_mem_linfUnitBall`,
  `Papers.arxiv_2312_13922.busemannSectionNorm_update_mono`,
  `Papers.arxiv_2312_13922.busemannSectionNorm_mono_on_posOrthant`,
  `Papers.arxiv_2312_13922.busemannSectionNorm_le_allOnes_of_mem_unitCube`,
  `Papers.arxiv_2312_13922.isGreatest_busemannSectionNorm_unitCube`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Convex Filter Finset MeasureTheory Metric Module Set
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2312_13922

/-! ### Coordinate Reflections, Permutations, and $1$-Symmetric Convex Bodies -/

section Symmetry

/-- Reflection across the `j`-th coordinate hyperplane `{x | x j = 0}` on
`EuclideanSpace ℝ (Fin n)`. -/
def coordReflection {n : ℕ} (j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (Function.update x.ofLp j (-x j))
  invFun x := WithLp.toLp 2 (Function.update x.ofLp j (-x j))
  left_inv x := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  right_inv x := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  map_add' x y := by
    ext i
    by_cases hij : i = j
    · subst hij; simp [add_comm]
    · simp [hij]
  map_smul' c x := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖x i‖ ^ 2) (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [hij]

/-- Coordinate evaluation of `Papers.arxiv_2312_13922.coordReflection`. -/
@[simp, grind =]
theorem coordReflection_apply {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordReflection j x i = Function.update x.ofLp j (-x j) i :=
  rfl

/-- `Papers.arxiv_2312_13922.coordReflection` is self-inverse. -/
@[simp, grind =]
theorem coordReflection_symm {n : ℕ} (j : Fin n) :
    (coordReflection j).symm = coordReflection j :=
  rfl

/-- Coordinate permutation linear isometry `x ↦ x ∘ σ` on `EuclideanSpace ℝ (Fin n)`. -/
def coordPermIso {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (x.ofLp ∘ σ)
  invFun x := WithLp.toLp 2 (x.ofLp ∘ σ.symm)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact σ.sum_comp Finset.univ (fun i ↦ ‖x i‖ ^ 2) (by simp)

/-- Coordinate evaluation of `Papers.arxiv_2312_13922.coordPermIso`. -/
@[simp, grind =]
theorem coordPermIso_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : coordPermIso σ x i = x (σ i) :=
  rfl

/-- Sign-flip linear isometry `x ↦ (ε j * x j)_j` on `EuclideanSpace ℝ (Fin n)`. -/
def signFlipIso {n : ℕ} (ε : Fin n → ℤˣ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun j ↦ ((ε j : ℤ) : ℝ) * x j)
  invFun x := WithLp.toLp 2 (fun j ↦ ((ε j : ℤ) : ℝ) * x j)
  left_inv x := by
    ext j
    rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
  right_inv x := by
    ext j
    rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
  map_add' _ _ := by ext j; simp [mul_add]
  map_smul' _ _ := by ext j; simp; ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]

/-- Coordinate evaluation of `Papers.arxiv_2312_13922.signFlipIso`. -/
@[simp, grind =]
theorem signFlipIso_apply {n : ℕ} (ε : Fin n → ℤˣ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    signFlipIso ε x j = ((ε j : ℤ) : ℝ) * x j :=
  rfl

/-- Coordinatewise absolute value vector `(|x_1|, …, |x_n|)` in `EuclideanSpace ℝ (Fin n)`. -/
def absVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ |x j|)

/-- Definitional unfolding of `Papers.arxiv_2312_13922.absVec`. -/
theorem absVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    absVec x = WithLp.toLp 2 (fun j ↦ |x j|) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2312_13922.absVec`. -/
@[simp, grind =]
theorem absVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    absVec x j = |x j| :=
  rfl

/-- Every vector `x` satisfies `signFlipIso ε x = absVec x` for
`ε j := if x j < 0 then -1 else 1`. -/
theorem exists_signFlipIso_eq_absVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ ε : Fin n → ℤˣ, signFlipIso ε x = absVec x := by
  refine ⟨fun j ↦ if x j < 0 then -1 else 1, ?_⟩
  ext j
  by_cases hj : x j < 0
  · simp [hj, abs_of_neg hj]
  · simp [hj, abs_of_nonneg (not_lt.mp hj)]

/-- A set `K ⊆ EuclideanSpace ℝ (Fin n)` is *unconditional* if it is symmetric with respect to
every coordinate hyperplane `{x | x_j = 0}`. -/
def IsUnconditional {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ K → coordReflection j x ∈ K

/-- Definitional unfolding of `Papers.arxiv_2312_13922.IsUnconditional`. -/
theorem isUnconditional_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsUnconditional K ↔
      ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ K → coordReflection j x ∈ K :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2312_13922.IsUnconditional`. -/
@[simp, grind =]
theorem isUnconditional_iff {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsUnconditional K ↔
      ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ K → coordReflection j x ∈ K :=
  Iff.rfl

/-- Image invariance under coordinate reflection for unconditional sets. -/
theorem IsUnconditional.image_coordReflection_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsUnconditional K) (j : Fin n) : coordReflection j '' K = K := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hK j x hx,
    fun hy ↦ ⟨coordReflection j y, hK j y hy, (coordReflection j).apply_symm_apply y⟩⟩

/-- Every unconditional set is invariant under arbitrary coordinate sign flips. -/
theorem IsUnconditional.signFlipIso_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsUnconditional K) (ε : Fin n → ℤˣ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    signFlipIso ε x ∈ K := by
  classical
  have hind : ∀ (s : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)), y ∈ K →
      WithLp.toLp 2 (fun j ↦ if j ∈ s then -y j else y j) ∈ K := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y hy
      convert hy using 1
      ext j
      simp
    | insert a s ha ih =>
      intro y hy
      have hrefl := hK a (WithLp.toLp 2 (fun j ↦ if j ∈ s then -y j else y j)) (ih y hy)
      convert hrefl using 1
      ext j
      by_cases hij : j = a
      · subst hij
        simp only [Finset.mem_insert, true_or, ↓reduceIte,
          coordReflection_apply, Function.update_self, ha]
      · simp [hij]
  let s : Finset (Fin n) := Finset.univ.filter fun j ↦ ε j = -1
  convert hind s x hx using 1
  ext j
  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [s, h]

/-- Image invariance under `signFlipIso` for unconditional sets. -/
theorem IsUnconditional.image_signFlipIso_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsUnconditional K) (ε : Fin n → ℤˣ) : signFlipIso ε '' K = K := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hK.signFlipIso_mem ε hx,
    fun hy ↦ ⟨signFlipIso ε y, hK.signFlipIso_mem ε hy, (signFlipIso ε).symm_apply_apply y⟩⟩

/-- Every unconditional set is centrally symmetric around the origin (`-K ⊆ K`). -/
theorem IsUnconditional.neg_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsUnconditional K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) : -x ∈ K := by
  have h := hK.signFlipIso_mem (fun _ ↦ -1) hx
  convert h using 1
  ext j
  simp

/-- A set `K ⊆ EuclideanSpace ℝ (Fin n)` is *coordinate-permutation invariant* if it is preserved
by every permutation of coordinates `coordPermIso σ`. -/
def IsCoordPermInvariant {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)), x ∈ K → coordPermIso σ x ∈ K

/-- Definitional unfolding of `Papers.arxiv_2312_13922.IsCoordPermInvariant`. -/
theorem isCoordPermInvariant_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsCoordPermInvariant K ↔
      ∀ (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)), x ∈ K → coordPermIso σ x ∈ K :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2312_13922.IsCoordPermInvariant`. -/
@[simp, grind =]
theorem isCoordPermInvariant_iff {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsCoordPermInvariant K ↔
      ∀ (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)), x ∈ K → coordPermIso σ x ∈ K :=
  Iff.rfl

/-- Image invariance under `coordPermIso` for coordinate-permutation invariant sets. -/
theorem IsCoordPermInvariant.image_coordPermIso_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCoordPermInvariant K) (σ : Equiv.Perm (Fin n)) : coordPermIso σ '' K = K := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hK σ x hx,
    fun hy ↦ ⟨coordPermIso σ.symm y, hK σ.symm y hy, (coordPermIso σ).apply_symm_apply y⟩⟩

/-- A set `K ⊆ EuclideanSpace ℝ (Fin n)` is *$1$-symmetric* if it is symmetric with respect to
every coordinate hyperplane `{x | x_j = 0}` and invariant under all coordinate permutations. -/
def IsOneSymmetric {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsUnconditional K ∧ IsCoordPermInvariant K

/-- Definitional unfolding of `Papers.arxiv_2312_13922.IsOneSymmetric`. -/
theorem isOneSymmetric_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsOneSymmetric K ↔ IsUnconditional K ∧ IsCoordPermInvariant K :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2312_13922.IsOneSymmetric`. -/
@[simp, grind =]
theorem isOneSymmetric_iff {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsOneSymmetric K ↔ IsUnconditional K ∧ IsCoordPermInvariant K :=
  Iff.rfl

/-- A subset `K ⊆ EuclideanSpace ℝ (Fin n)` is a *$1$-symmetric convex body* if it is a compact
convex set with nonempty interior that is $1$-symmetric. -/
def IsOneSymmetricConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ IsOneSymmetric K

/-- Definitional unfolding of `Papers.arxiv_2312_13922.IsOneSymmetricConvexBody`. -/
theorem isOneSymmetricConvexBody_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsOneSymmetricConvexBody K ↔
      Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ IsOneSymmetric K :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2312_13922.IsOneSymmetricConvexBody`. -/
@[simp, grind =]
theorem isOneSymmetricConvexBody_iff {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsOneSymmetricConvexBody K ↔
      Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ IsOneSymmetric K :=
  Iff.rfl

/-- Any compact, convex, origin-symmetric set with nonempty interior in a real normed space is a
centered symmetric convex body (`0 ∈ interior K`). -/
theorem isCenteredSymmetricConvexBody_of_compact_nonemptyInterior_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty)
    (hneg : ∀ x ∈ K, -x ∈ K) : IsCenteredSymmetricConvexBody K := by
  have hneg_int : ∀ x ∈ interior K, -x ∈ interior K := by
    intro x hx
    have hK_neg : (Homeomorph.neg E) '' K = K := by
      ext y
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hneg z hz, fun hy ↦ ⟨-y, hneg y hy, neg_neg y⟩⟩
    have himg : (Homeomorph.neg E) '' interior K = interior K := by
      rw [(Homeomorph.neg E).image_interior K, hK_neg]
    rw [← himg]
    exact ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hint
  have h0 : (0 : E) ∈ interior K := by
    have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) = 0 := by module
    rw [← hmid]
    exact hconv.interior hx₀ (hneg_int x₀ hx₀) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hconv, hcomp.isClosed, hcomp.isBounded, h0, hneg⟩

/-- Every $1$-symmetric convex body is a centered symmetric convex body. -/
theorem IsOneSymmetricConvexBody.isCenteredSymmetricConvexBody {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K) :
    IsCenteredSymmetricConvexBody K :=
  isCenteredSymmetricConvexBody_of_compact_nonemptyInterior_neg hK.1 hK.2.1 hK.2.2.1
    fun _ hx ↦ hK.2.2.2.1.neg_mem hx

/-- Equivalence between `IsOneSymmetricConvexBody K` and
`IsCenteredSymmetricConvexBody K ∧ IsOneSymmetric K`. -/
theorem isOneSymmetricConvexBody_iff_centeredSymmetric {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsOneSymmetricConvexBody K ↔ IsCenteredSymmetricConvexBody K ∧ IsOneSymmetric K := by
  refine ⟨fun hK ↦ ⟨hK.isCenteredSymmetricConvexBody, hK.2.2.2⟩, fun ⟨hB, hS⟩ ↦ ?_⟩
  exact ⟨hB.convex, Metric.isCompact_of_isClosed_isBounded hB.isClosed hB.isBounded,
    ⟨0, hB.zero_mem_interior⟩, hS⟩

end Symmetry

/-! ### Chessboard Cutting Constant, $V_K(a)$, and Theorem 2 (`thm:Bus`) -/

section ChessboardAndBusemann

/-- The nonnegative orthant `ℝ₊ⁿ = {x ∈ ℝⁿ | ∀ i, 0 ≤ x_i}`. -/
def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 0 ≤ x i}

/-- Definitional unfolding of `Papers.arxiv_2312_13922.posOrthant`. -/
theorem posOrthant_def (n : ℕ) :
    posOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2312_13922.posOrthant`. -/
@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ posOrthant n ↔ ∀ i : Fin n, 0 ≤ x i :=
  Iff.rfl

/-- `posOrthant n` is convex. -/
theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The $0$-homogeneous weighted central section volume `eq:VKa-def`:
`V_K(a) = (‖a‖₁ / |a|) * vol_{n-1}(K ∩ aᗮ)`. At `a = 0`, `‖0‖ = 0`, giving `0`. -/
def weightedSectionVolume {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((∑ i : Fin n, |a i|) / ‖a‖) * centralSectionVolume K a

/-- Definitional unfolding of `Papers.arxiv_2312_13922.weightedSectionVolume`. -/
theorem weightedSectionVolume_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) :
    weightedSectionVolume K a = ((∑ i : Fin n, |a i|) / ‖a‖) * centralSectionVolume K a :=
  rfl

/-- `weightedSectionVolume` vanishes at `0`. -/
@[simp, grind =]
theorem weightedSectionVolume_zero {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    weightedSectionVolume K 0 = 0 := by
  simp [weightedSectionVolume_def]

/-- `weightedSectionVolume` is everywhere nonnegative. -/
theorem weightedSectionVolume_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) : 0 ≤ weightedSectionVolume K a :=
  mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg a))
    (centralSectionVolume_nonneg K a)

/-- `weightedSectionVolume` is invariant under negation. -/
@[simp, grind =]
theorem weightedSectionVolume_neg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) :
    weightedSectionVolume K (-a) = weightedSectionVolume K a := by
  simp [weightedSectionVolume_def]

/-- `weightedSectionVolume` is $0$-homogeneous for all nonzero scalars `c ≠ 0`. -/
@[simp, grind =]
theorem weightedSectionVolume_smul {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    {c : ℝ} (hc : c ≠ 0) (a : EuclideanSpace ℝ (Fin n)) :
    weightedSectionVolume K (c • a) = weightedSectionVolume K a := by
  rw [weightedSectionVolume_def, weightedSectionVolume_def, norm_smul, Real.norm_eq_abs,
    centralSectionVolume_smul K hc a]
  have hsum : ∑ i : Fin n, |(c • a) i| = |c| * ∑ i : Fin n, |a i| := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  rw [hsum, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Relation between `weightedSectionVolume` and `busemannSectionNorm` away from `0`:
`V_K(a) = ‖a‖₁ / N_K(a)`. -/
theorem weightedSectionVolume_eq_l1Norm_div_busemannSectionNorm {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    weightedSectionVolume K a = (∑ i : Fin n, |a i|) / busemannSectionNorm K a := by
  have hV : 0 < centralSectionVolume K a := centralSectionVolume_pos hK a
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [weightedSectionVolume_def, busemannSectionNorm_def]
  field_simp [hV.ne', hn.ne']

/-- Evaluation of `weightedSectionVolume K` at the diagonal vector `(1, …, 1)` for `n ≥ 1`:
`V_K(1, …, 1) = √n * vol_{n-1}(K ∩ (1, …, 1)ᗮ)`. -/
theorem weightedSectionVolume_allOnes {n : ℕ} (hn : 1 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    weightedSectionVolume K (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) =
      Real.sqrt n * centralSectionVolume K (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hnorm : ‖ones‖ = Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]
    simp [ones]
  have h1 : ∑ i : Fin n, |ones i| = n := by simp [ones]
  have hsqrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [weightedSectionVolume_def, h1, hnorm]
  congr 1
  rw [div_eq_iff hsqrt, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Coordinate reflections preserve `weightedSectionVolume` when `K` is unconditional. -/
theorem IsUnconditional.weightedSectionVolume_coordReflection {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsUnconditional K) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    weightedSectionVolume K (coordReflection j a) = weightedSectionVolume K a := by
  have hnorm : ‖coordReflection j a‖ = ‖a‖ := (coordReflection j).norm_map a
  have hsum : ∑ i : Fin n, |coordReflection j a i| = ∑ i : Fin n, |a i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hvol : centralSectionVolume K (coordReflection j a) = centralSectionVolume K a := by
    simpa only [hK.image_coordReflection_eq j] using
      centralSectionVolume_image_linearIsometryEquiv (coordReflection j) K a
  rw [weightedSectionVolume_def, weightedSectionVolume_def, hnorm, hsum, hvol]

/-- Arbitrary coordinate sign flips preserve `weightedSectionVolume` when `K` is unconditional. -/
theorem IsUnconditional.weightedSectionVolume_signFlipIso {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsUnconditional K) (ε : Fin n → ℤˣ)
    (a : EuclideanSpace ℝ (Fin n)) :
    weightedSectionVolume K (signFlipIso ε a) = weightedSectionVolume K a := by
  have hnorm : ‖signFlipIso ε a‖ = ‖a‖ := (signFlipIso ε).norm_map a
  have hsum : ∑ i : Fin n, |signFlipIso ε a i| = ∑ i : Fin n, |a i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  have hvol : centralSectionVolume K (signFlipIso ε a) = centralSectionVolume K a := by
    simpa only [hK.image_signFlipIso_eq ε] using
      centralSectionVolume_image_linearIsometryEquiv (signFlipIso ε) K a
  rw [weightedSectionVolume_def, weightedSectionVolume_def, hnorm, hsum, hvol]

/-- Unconditionality: `V_K(|a_1|, …, |a_n|) = V_K(a_1, …, a_n)`. -/
theorem IsUnconditional.weightedSectionVolume_absVec {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsUnconditional K)
    (a : EuclideanSpace ℝ (Fin n)) :
    weightedSectionVolume K (absVec a) = weightedSectionVolume K a := by
  obtain ⟨ε, hε⟩ := exists_signFlipIso_eq_absVec a
  rw [← hε]
  exact hK.weightedSectionVolume_signFlipIso ε a

/-- Coordinate permutations preserve `weightedSectionVolume` when `K` is permutation-invariant. -/
theorem IsCoordPermInvariant.weightedSectionVolume_coordPermIso {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCoordPermInvariant K)
    (σ : Equiv.Perm (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    weightedSectionVolume K (coordPermIso σ a) = weightedSectionVolume K a := by
  have hnorm : ‖coordPermIso σ a‖ = ‖a‖ := (coordPermIso σ).norm_map a
  have hsum : ∑ i : Fin n, |coordPermIso σ a i| = ∑ i : Fin n, |a i| :=
    σ.sum_comp Finset.univ (fun i ↦ |a i|) (by simp)
  have hvol : centralSectionVolume K (coordPermIso σ a) = centralSectionVolume K a := by
    simpa only [hK.image_coordPermIso_eq σ] using
      centralSectionVolume_image_linearIsometryEquiv (coordPermIso σ) K a
  rw [weightedSectionVolume_def, weightedSectionVolume_def, hnorm, hsum, hvol]

/-- Coordinate reflections preserve `busemannSectionNorm` when `K` is unconditional. -/
theorem IsUnconditional.busemannSectionNorm_coordReflection {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsUnconditional K) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    busemannSectionNorm K (coordReflection j a) = busemannSectionNorm K a := by
  simpa only [hK.image_coordReflection_eq j] using
    busemannSectionNorm_image_linearIsometryEquiv (coordReflection j) K a

/-- Coordinate permutations preserve `busemannSectionNorm` when `K` is permutation-invariant. -/
theorem IsCoordPermInvariant.busemannSectionNorm_coordPermIso {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCoordPermInvariant K)
    (σ : Equiv.Perm (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    busemannSectionNorm K (coordPermIso σ a) = busemannSectionNorm K a := by
  simpa only [hK.image_coordPermIso_eq σ] using
    busemannSectionNorm_image_linearIsometryEquiv (coordPermIso σ) K a

/-- The normalized hyperplane section volume `(‖a‖₁ / |a|) * vol_{n-1}(K ∩ (t a + aᗮ))` appearing
in the chessboard cutting constant `eq:VK-def`. -/
def affineSectionChessboardSlice {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ((∑ i : Fin n, |a i|) / ‖a‖) *
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real
      (K ∩ ((t • a) +ᵥ ((ℝ ∙ a)ᗮ : Set (EuclideanSpace ℝ (Fin n)))))

/-- Definitional unfolding of `Papers.arxiv_2312_13922.affineSectionChessboardSlice`. -/
theorem affineSectionChessboardSlice_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    affineSectionChessboardSlice K a t =
      ((∑ i : Fin n, |a i|) / ‖a‖) *
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real
          (K ∩ ((t • a) +ᵥ ((ℝ ∙ a)ᗮ : Set (EuclideanSpace ℝ (Fin n))))) :=
  rfl

/-- At `t = 0` and `a ≠ 0`, `affineSectionChessboardSlice K a 0 = weightedSectionVolume K a`. -/
theorem affineSectionChessboardSlice_zero {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    affineSectionChessboardSlice K a 0 = weightedSectionVolume K a := by
  rw [affineSectionChessboardSlice_def, weightedSectionVolume_def, centralSectionVolume_def]
  have hvol := hausdorffMeasureReal_inter_vadd_orthogonal_eq K ha 0
  simp only [finrank_euclideanSpace_fin, zero_smul, add_zero] at hvol
  rw [zero_smul, hvol]

/-- For any centered symmetric convex body `K`, `a ≠ 0`, and `t : ℝ`, the shifted hyperplane
slice never exceeds the central slice:
`affineSectionChessboardSlice K a t ≤ weightedSectionVolume K a`. -/
theorem affineSectionChessboardSlice_le_weightedSectionVolume {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (t : ℝ) :
    affineSectionChessboardSlice K a t ≤ weightedSectionVolume K a := by
  rw [affineSectionChessboardSlice_def, weightedSectionVolume_def]
  have hcoeff : 0 ≤ (∑ i : Fin n, |a i|) / ‖a‖ :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg a)
  have hvol :
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real
          (K ∩ ((t • a) +ᵥ ((ℝ ∙ a)ᗮ : Set (EuclideanSpace ℝ (Fin n))))) ≤
        centralSectionVolume K a := by
    have h1 := hausdorffMeasureReal_inter_vadd_orthogonal_eq K ha t
    simp only [finrank_euclideanSpace_fin] at h1
    rw [h1]
    exact volumeReal_hyperplaneSection_le_centralSectionVolume hK a t
  exact mul_le_mul_of_nonneg_left hvol hcoeff

/-- The Bárány–Frankl chessboard cutting constant `eq:VK-def`:
`β_K = sup_{a ≠ 0, t ∈ ℝ} (‖a‖₁ / |a|) * vol_{n-1}(K ∩ (t a + aᗮ))`. -/
def chessboardConstant {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {r : ℝ | ∃ (a : EuclideanSpace ℝ (Fin n)) (t : ℝ),
    a ≠ 0 ∧ r = affineSectionChessboardSlice K a t}

/-- Definitional unfolding of `Papers.arxiv_2312_13922.chessboardConstant`. -/
theorem chessboardConstant_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    chessboardConstant K =
      sSup {r : ℝ | ∃ (a : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        a ≠ 0 ∧ r = affineSectionChessboardSlice K a t} :=
  rfl

private lemma l1_div_norm_le_sqrt {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, |a i|) / ‖a‖ ≤ Real.sqrt n := by
  by_cases ha : a = 0
  · subst ha; simp [Real.sqrt_nonneg]
  have hn_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [div_le_iff₀ hn_pos]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |a i|)
  have hleft : ∑ i : Fin n, (1 : ℝ) * |a i| = ∑ i : Fin n, |a i| := by simp
  have h1 : √(∑ _ : Fin n, (1 : ℝ) ^ 2) = Real.sqrt n := by simp
  have h2 : √(∑ i : Fin n, |a i| ^ 2) = ‖a‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs]
  rw [hleft, h1, h2] at hcs
  exact hcs

/-- For `n ≥ 1` and any centered symmetric convex body `K`, the chessboard constant `β_K` reduces
to the supremum of central sections: `β_K = sup_{a ≠ 0} V_K(a)`. -/
theorem chessboardConstant_eq_sSup_weightedSectionVolume {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K) :
    chessboardConstant K =
      sSup {r : ℝ | ∃ a : EuclideanSpace ℝ (Fin n), a ≠ 0 ∧ r = weightedSectionVolume K a} := by
  let S₁ := {r : ℝ | ∃ (a : EuclideanSpace ℝ (Fin n)) (t : ℝ),
    a ≠ 0 ∧ r = affineSectionChessboardSlice K a t}
  let S₀ := {r : ℝ | ∃ a : EuclideanSpace ℝ (Fin n), a ≠ 0 ∧ r = weightedSectionVolume K a}
  have he₀ : (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at hc
  have hS₀_ne : S₀.Nonempty := ⟨weightedSectionVolume K (EuclideanSpace.single ⟨0, hn⟩ 1),
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, he₀, rfl⟩⟩
  have hS₁_ne : S₁.Nonempty := ⟨affineSectionChessboardSlice K (EuclideanSpace.single ⟨0, hn⟩ 1) 0,
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, he₀, rfl⟩⟩
  obtain ⟨_, C, _, hC_pos, hbounds⟩ := centralSectionVolume_bounds hK
  have hbound_w : ∀ a : EuclideanSpace ℝ (Fin n), a ≠ 0 →
      weightedSectionVolume K a ≤ Real.sqrt n * C := fun a ha ↦ by
    rw [weightedSectionVolume_def]
    exact mul_le_mul (l1_div_norm_le_sqrt a) (hbounds a ha).2
      (centralSectionVolume_nonneg K a) (Real.sqrt_nonneg n)
  have hS₀_bdd : BddAbove S₀ := ⟨Real.sqrt n * C, by
    rintro _ ⟨a, ha, rfl⟩; exact hbound_w a ha⟩
  have hS₁_bdd : BddAbove S₁ := ⟨Real.sqrt n * C, by
    rintro _ ⟨a, t, ha, rfl⟩
    exact (affineSectionChessboardSlice_le_weightedSectionVolume hK ha t).trans
      (hbound_w a ha)⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hS₁_ne ?_
    rintro _ ⟨a, t, ha, rfl⟩
    exact (affineSectionChessboardSlice_le_weightedSectionVolume hK ha t).trans
      (le_csSup hS₀_bdd ⟨a, ha, rfl⟩)
  · refine csSup_le hS₀_ne ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [← affineSectionChessboardSlice_zero K ha]
    exact le_csSup hS₁_bdd ⟨a, 0, ha, rfl⟩

/-- For `n ≥ 1` and any centered symmetric convex body `K`, the chessboard cutting supremum
`β_K` is attained as an actual maximum `V_K(a₀)` at some unit vector `a₀ ∈ S^{n-1}`. -/
theorem isGreatest_chessboardConstant_of_isCenteredSymmetricConvexBody {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K) :
    ∃ a₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsGreatest {r : ℝ | ∃ (a : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        a ≠ 0 ∧ r = affineSectionChessboardSlice K a t} (weightedSectionVolume K a₀) := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
    simp [PiLp.norm_single]
  have hne_of_sph : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, a ≠ 0 := fun a ha h0 ↦ by
    have hnorm := mem_sphere_zero_iff_norm.mp ha
    simp [h0] at hnorm
  have hcont : ContinuousOn (weightedSectionVolume K)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have hcont_num : Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |a i|) := by
      fun_prop
    have hcont_den : Continuous (busemannSectionNorm K) := continuous_busemannSectionNorm hK
    have hquot : ContinuousOn (fun a : EuclideanSpace ℝ (Fin n) ↦
        (∑ i : Fin n, |a i|) / busemannSectionNorm K a)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      hcont_num.continuousOn.div hcont_den.continuousOn fun a ha ↦
        (busemannSectionNorm_pos hK (hne_of_sph a ha)).ne'
    refine hquot.congr fun a ha ↦ ?_
    exact weightedSectionVolume_eq_l1Norm_div_busemannSectionNorm hK (hne_of_sph a ha)
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn hne hcont
  have ha₀_ne : a₀ ≠ 0 := hne_of_sph a₀ ha₀_mem
  refine ⟨a₀, ha₀_mem, ⟨⟨a₀, 0, ha₀_ne, (affineSectionChessboardSlice_zero K ha₀_ne).symm⟩, ?_⟩⟩
  rintro _ ⟨a, t, ha, rfl⟩
  refine (affineSectionChessboardSlice_le_weightedSectionVolume hK ha t).trans ?_
  have hunit_mem : (‖a‖⁻¹ • a) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hhom : weightedSectionVolume K (‖a‖⁻¹ • a) = weightedSectionVolume K a :=
    weightedSectionVolume_smul K (inv_ne_zero (norm_ne_zero_iff.mpr ha)) a
  have hle : weightedSectionVolume K (‖a‖⁻¹ • a) ≤ weightedSectionVolume K a₀ := ha₀_max hunit_mem
  rwa [hhom] at hle

/-- **Theorem 2 (`thm:Bus`, Busemann 1949)**: for any centered symmetric convex body `K`,
`busemannSectionNorm K` induces a genuine `NormedAddCommGroup` and `NormedSpace ℝ` structure on
`EuclideanSpace ℝ (Fin n)` via `MinkowskiNormedSpace (intersectionBody K) _`. -/
abbrev busemannMinkowskiSpace {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCenteredSymmetricConvexBody K) : Type :=
  MinkowskiNormedSpace (intersectionBody K) (isCenteredSymmetricConvexBody_intersectionBody hK)

/-- Evaluation of the norm on `Papers.arxiv_2312_13922.busemannMinkowskiSpace` equals
`busemannSectionNorm K`. -/
theorem norm_busemannMinkowskiSpace_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCenteredSymmetricConvexBody K) (x : EuclideanSpace ℝ (Fin n)) :
    ‖MinkowskiNormedSpace.toMinkowski (intersectionBody K)
      (isCenteredSymmetricConvexBody_intersectionBody hK) x‖ = busemannSectionNorm K x := by
  rw [MinkowskiNormedSpace.norm_eq_gauge]
  exact gauge_intersectionBody hK x

/-- **Theorem 2 (`thm:Bus`, explicit norm axioms)**: `N_K = busemannSectionNorm K` satisfies
positivity/definiteness, absolute homogeneity, and the triangle inequality. -/
theorem busemannSectionNorm_isNorm {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCenteredSymmetricConvexBody K) :
    (∀ x, 0 ≤ busemannSectionNorm K x) ∧
      (∀ x, busemannSectionNorm K x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        busemannSectionNorm K (c • x) = |c| * busemannSectionNorm K x) ∧
      (∀ x y, busemannSectionNorm K (x + y) ≤
        busemannSectionNorm K x + busemannSectionNorm K y) :=
  ⟨busemannSectionNorm_nonneg K, fun _ ↦ busemannSectionNorm_eq_zero_iff hK,
    busemannSectionNorm_smul K, busemannSectionNorm_add_le hK⟩

end ChessboardAndBusemann

/-! ### Schur-Convexity / Schur-Concavity and Theorem 1 (`thm:Schur`) -/

section SchurConcavity

/-- A function `φ : EuclideanSpace ℝ (Fin n) → ℝ` is *Schur-convex* on `D` if `x ≺ y`
(`TauCeti.MajorizedBy x.ofLp y.ofLp`) for `x, y ∈ D` implies `φ x ≤ φ y`. -/
def IsSchurConvexOn {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, x ∈ D → y ∈ D →
    TauCeti.MajorizedBy x.ofLp y.ofLp → φ x ≤ φ y

/-- Definitional unfolding of `Papers.arxiv_2312_13922.IsSchurConvexOn`. -/
theorem isSchurConvexOn_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSchurConvexOn D φ ↔
      ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, x ∈ D → y ∈ D →
        TauCeti.MajorizedBy x.ofLp y.ofLp → φ x ≤ φ y :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2312_13922.IsSchurConvexOn`. -/
@[simp, grind =]
theorem isSchurConvexOn_iff {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSchurConvexOn D φ ↔
      ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, x ∈ D → y ∈ D →
        TauCeti.MajorizedBy x.ofLp y.ofLp → φ x ≤ φ y :=
  Iff.rfl

/-- A function `φ : EuclideanSpace ℝ (Fin n) → ℝ` is *Schur-concave* on `D` if `x ≺ y`
(`TauCeti.MajorizedBy x.ofLp y.ofLp`) for `x, y ∈ D` implies `φ y ≤ φ x`. -/
def IsSchurConcaveOn {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, x ∈ D → y ∈ D →
    TauCeti.MajorizedBy x.ofLp y.ofLp → φ y ≤ φ x

/-- Definitional unfolding of `Papers.arxiv_2312_13922.IsSchurConcaveOn`. -/
theorem isSchurConcaveOn_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSchurConcaveOn D φ ↔
      ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, x ∈ D → y ∈ D →
        TauCeti.MajorizedBy x.ofLp y.ofLp → φ y ≤ φ x :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2312_13922.IsSchurConcaveOn`. -/
@[simp, grind =]
theorem isSchurConcaveOn_iff {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSchurConcaveOn D φ ↔
      ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, x ∈ D → y ∈ D →
        TauCeti.MajorizedBy x.ofLp y.ofLp → φ y ≤ φ x :=
  Iff.rfl

/-- Equivalence between `TauCeti.MajorizedBy a.ofLp b.ofLp` and the prefix-sum definition on
nonincreasing rearrangements `∑_{i < k} a_i^* ≤ ∑_{i < k} b_i^*` (`k ≤ n - 1`) with equal total
mass (`lines 121–122`). -/
theorem majorizedBy_iff_nonincreasing_prefixSum_le {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    TauCeti.MajorizedBy a.ofLp b.ofLp ↔
      (∀ k ≤ n - 1,
        TauCeti.prefixSum k (TauCeti.decSort a.ofLp) ≤
          TauCeti.prefixSum k (TauCeti.decSort b.ofLp)) ∧
      ∑ i : Fin n, a i = ∑ i : Fin n, b i := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff]
  refine ⟨fun ⟨hk, hs⟩ ↦ ⟨fun k _ ↦ hk k, hs⟩, fun ⟨hk, hs⟩ ↦ ⟨fun k ↦ ?_, hs⟩⟩
  by_cases hkn : k ≤ n - 1
  · exact hk k hkn
  · have hge : n ≤ k := by omega
    rw [TauCeti.prefixSum_of_le hge, TauCeti.prefixSum_of_le hge, TauCeti.sum_decSort,
      TauCeti.sum_decSort]
    exact hs.le

/-- Any vector `x : EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) majorizes its constant-average vector
`((∑ x_i) / n, …, (∑ x_i) / n)`. -/
theorem constAvg_majorizedBy {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.MajorizedBy
      (WithLp.toLp 2 (fun _ : Fin n ↦ (∑ i : Fin n, x i) / n)).ofLp x.ofLp := by
  rw [VariationalAnalysis.majorizedBy_iff_mem_convexHull_perm_euclideanSpace]
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ
  have hSne : S.Nonempty := Finset.univ_nonempty
  let cardP : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hcardP_pos : 0 < cardP := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_w : ∑ _σ ∈ S, (1 / cardP : ℝ) = 1 := by
    simp [S, cardP]
  have hcomb :
      Finset.centerMass S (fun _ ↦ (1 / cardP : ℝ))
          (fun σ : Equiv.Perm (Fin n) ↦ WithLp.toLp 2 (x.ofLp ∘ σ)) =
        WithLp.toLp 2 (fun _ : Fin n ↦ (∑ i : Fin n, x i) / n) := by
    simp only [Finset.centerMass, hsum_w, inv_one, one_smul]
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Function.comp_apply]
    rw [← Finset.mul_sum]
    let fib (i : Fin n) : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ j = i
    let k : ℕ := (fib j).card
    have hcard_fib : ∀ i : Fin n, (fib i).card = k := fun i ↦ by
      refine Finset.card_bij (fun σ _ ↦ Equiv.swap j i * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ]
      · intro σ₁ _ σ₂ _ h
        exact mul_left_cancel h
      · intro τ hτ
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨Equiv.swap j i * τ, by simp [Equiv.Perm.mul_apply, hτ], ?_⟩
        ext a
        simp
    have hperm_sum : ∑ σ : Equiv.Perm (Fin n), x (σ j) = (k : ℝ) * ∑ i : Fin n, x i := by
      calc ∑ σ : Equiv.Perm (Fin n), x (σ j)
          = ∑ i : Fin n, ∑ _σ ∈ fib i, x i := by
              rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun σ : Equiv.Perm (Fin n) ↦ σ j)
                (f := fun σ ↦ x (σ j))]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
              rw [(Finset.mem_filter.mp hσ).2]
        _ = ∑ i : Fin n, (k : ℝ) * x i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_const, hcard_fib i, nsmul_eq_mul]
        _ = (k : ℝ) * ∑ i : Fin n, x i := (Finset.mul_sum _ _ _).symm
    have hcard_tot : Fintype.card (Equiv.Perm (Fin n)) = n * k := by
      calc Fintype.card (Equiv.Perm (Fin n))
          = Finset.univ.card := rfl
        _ = ∑ i : Fin n, (fib i).card := by
              rw [← Finset.card_biUnion (fun i _ i' _ hne ↦ by
                rw [Function.onFun, Finset.disjoint_left]
                intro σ h1 h2
                simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact hne (h1.symm.trans h2))]
              congr 1
              ext σ
              simp [fib]
        _ = ∑ _i : Fin n, k := Finset.sum_congr rfl fun i _ ↦ hcard_fib i
        _ = n * k := by simp
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hcard0 : Fintype.card (Equiv.Perm (Fin n)) = 0 := by rw [hcard_tot, hk0, mul_zero]
      exact Fintype.card_pos.ne' hcard0
    have hcardP_eq : cardP = (n : ℝ) * (k : ℝ) := by
      dsimp [cardP]
      exact_mod_cast hcard_tot
    rw [show ∑ σ ∈ S, x (σ j) = (k : ℝ) * ∑ i : Fin n, x i from hperm_sum, hcardP_eq]
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
    field_simp [hn_ne, hk_ne]
  rw [← hcomb]
  exact Finset.centerMass_mem_convexHull S (fun _ _ ↦ div_nonneg zero_le_one hcardP_pos.le)
    (by rw [hsum_w]; exact zero_lt_one) (fun σ _ ↦ ⟨σ, rfl⟩)

/-- Probability-simplex majorization chain (`lines 123–126`): for `n ≥ 1` and any
`x ∈ posOrthant n` with `∑ i, x i = 1`,
`(1/n, …, 1/n) ≺ x ≺ (1, 0, …, 0)`. -/
theorem simplex_min_majorizedBy {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx_nn : x ∈ posOrthant n) (hx_sum : ∑ i : Fin n, x i = 1) :
    TauCeti.MajorizedBy (WithLp.toLp 2 (fun _ : Fin n ↦ (n : ℝ)⁻¹)).ofLp x.ofLp ∧
      TauCeti.MajorizedBy x.ofLp (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)).ofLp := by
  refine ⟨?_, ?_⟩
  · have h := constAvg_majorizedBy hn x
    simpa [hx_sum, one_div] using h
  · rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, ?_⟩
    · have hsingle :
          TauCeti.decSort (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)).ofLp =
            (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)).ofLp := by
        refine TauCeti.decSort_eq_self_of_antitone fun i j hij ↦ ?_
        rcases eq_or_ne i ⟨0, hn⟩ with rfl | hi
        · by_cases hj : j = ⟨0, hn⟩
          · subst hj; exact le_rfl
          · simp [hj]
        · have hj : j ≠ ⟨0, hn⟩ := fun h0 ↦ hi (Fin.ext (by
            have hle := Fin.le_def.mp hij
            have h0v : j.1 = 0 := congrArg Fin.val h0
            omega))
          simp [hi, hj]
      rw [hsingle]
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hsum_rhs :
            TauCeti.prefixSum k (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)).ofLp = 1 := by
          rw [TauCeti.prefixSum_def]
          have hmem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hk⟩
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp
          · intro b _ hb; simp [hb]
          · intro h0; exact absurd hmem h0
        have hsum_lhs : TauCeti.prefixSum k (TauCeti.decSort x.ofLp) ≤ 1 := by
          rw [TauCeti.prefixSum_def, ← hx_sum, ← TauCeti.sum_decSort x.ofLp]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ by
            rw [TauCeti.decSort_eq_comp_sortDesc]
            exact hx_nn (Tuple.sortDesc x.ofLp i)
        exact hsum_lhs.trans_eq hsum_rhs.symm
    · rw [hx_sum]
      simp

/-- Key step in Section 2.1: if `K` is a centered symmetric convex body invariant under coordinate
permutations and `x ≺ y`, then `N_K(x) ≤ N_K(y)`. -/
theorem busemannSectionNorm_le_of_majorizedBy {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hPerm : IsCoordPermInvariant K) {x y : EuclideanSpace ℝ (Fin n)}
    (hmaj : TauCeti.MajorizedBy x.ofLp y.ofLp) :
    busemannSectionNorm K x ≤ busemannSectionNorm K y := by
  have hmem : x ∈ convexHull ℝ
      (Set.range fun σ : Equiv.Perm (Fin n) ↦ WithLp.toLp 2 (y.ofLp ∘ σ)) :=
    VariationalAnalysis.majorizedBy_iff_mem_convexHull_perm_euclideanSpace.mp hmaj
  have hconv_le : Convex ℝ
      {z : EuclideanSpace ℝ (Fin n) | busemannSectionNorm K z ≤ busemannSectionNorm K y} := by
    simpa only [Set.mem_univ, true_and] using
      (convexOn_busemannSectionNorm hK).convex_le (busemannSectionNorm K y)
  have hsub : convexHull ℝ
      (Set.range fun σ : Equiv.Perm (Fin n) ↦ WithLp.toLp 2 (y.ofLp ∘ σ)) ⊆
        {z : EuclideanSpace ℝ (Fin n) | busemannSectionNorm K z ≤ busemannSectionNorm K y} := by
    refine convexHull_min ?_ hconv_le
    rintro _ ⟨σ, rfl⟩
    rw [mem_ofPred_eq]
    exact (hPerm.busemannSectionNorm_coordPermIso σ y).le
  exact hsub hmem

/-- **Schur-convexity of `N_K` (Section 2.1)**: for any $1$-symmetric convex body `K`,
`busemannSectionNorm K` is Schur-convex on all of `EuclideanSpace ℝ (Fin n)`. -/
theorem isSchurConvexOn_busemannSectionNorm {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K) :
    IsSchurConvexOn Set.univ (busemannSectionNorm K) := fun _ _ _ _ hmaj ↦
  busemannSectionNorm_le_of_majorizedBy hK.isCenteredSymmetricConvexBody hK.2.2.2.2 hmaj

/-- **Theorem 1 (`thm:Schur`, full orthant form)**: for any $1$-symmetric convex body `K` in
`EuclideanSpace ℝ (Fin n)`, `a ↦ V_K(a)` (`weightedSectionVolume K`) is Schur-concave on
`posOrthant n` (note `x ≺ y` in `posOrthant n` forces `x = 0 ↔ y = 0`). -/
theorem isSchurConcaveOn_weightedSectionVolume_posOrthant {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K) :
    IsSchurConcaveOn (posOrthant n) (weightedSectionVolume K) := by
  intro x y hx hy hmaj
  have hB : IsCenteredSymmetricConvexBody K := hK.isCenteredSymmetricConvexBody
  have hl1_eq : (∑ i : Fin n, |x i|) = ∑ i : Fin n, |y i| := by
    have hx_abs : ∑ i : Fin n, |x i| = ∑ i : Fin n, x i :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)
    have hy_abs : ∑ i : Fin n, |y i| = ∑ i : Fin n, y i :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hy i)
    rw [hx_abs, hy_abs]
    exact hmaj.sum_eq
  by_cases hx0 : x = 0
  · have hy0 : y = 0 := by
      have hsum_y : ∑ i : Fin n, y i = 0 := by rw [← hmaj.sum_eq, hx0]; simp
      ext i
      have hle : y i ≤ 0 := (Finset.single_le_sum (fun j _ ↦ hy j) (Finset.mem_univ i)).trans_eq
        hsum_y
      exact le_antisymm (by simpa using hle) (by simpa using hy i)
    subst hx0 hy0
    simp
  · have hy0 : y ≠ 0 := by
      intro h
      have hsum_x : ∑ i : Fin n, x i = 0 := by rw [hmaj.sum_eq, h]; simp
      apply hx0
      ext i
      have hle : x i ≤ 0 := (Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)).trans_eq
        hsum_x
      exact le_antisymm (by simpa using hle) (by simpa using hx i)
    rw [weightedSectionVolume_eq_l1Norm_div_busemannSectionNorm hB hx0,
      weightedSectionVolume_eq_l1Norm_div_busemannSectionNorm hB hy0, hl1_eq]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (busemannSectionNorm_pos hB hx0)
      (busemannSectionNorm_le_of_majorizedBy hB hK.2.2.2.2 hmaj)

/-- **Theorem 1 (`thm:Schur`, nonzero orthant form)**: for any $1$-symmetric convex body `K`,
`a ↦ V_K(a)` is Schur-concave on `posOrthant n \ {0}`. -/
theorem isSchurConcaveOn_weightedSectionVolume_posOrthant_ne_zero {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K) :
    IsSchurConcaveOn (posOrthant n \ {0}) (weightedSectionVolume K) := fun _ _ hx hy hmaj ↦
  isSchurConcaveOn_weightedSectionVolume_posOrthant hK hx.1 hy.1 hmaj

/-- Diagonal bound from Theorem 1: for `n ≥ 1`, any $1$-symmetric convex body `K`, and any
nonzero `a : EuclideanSpace ℝ (Fin n)`,
`V_K(a) ≤ √n * vol_{n-1}(K ∩ (1, …, 1)ᗮ)`. -/
theorem weightedSectionVolume_le_diag_of_isOneSymmetricConvexBody {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    weightedSectionVolume K a ≤
      Real.sqrt n * centralSectionVolume K (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let c : ℝ := (∑ i : Fin n, |a i|) / n
  have hsum_pos : 0 < ∑ i : Fin n, |a i| := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, a j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact ha (PiLp.ext h0)
    exact lt_of_lt_of_le (abs_pos.mpr hj₀)
      (Finset.single_le_sum (f := fun i : Fin n ↦ |a i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j₀))
  have hc_pos : 0 < c := div_pos hsum_pos (Nat.cast_pos.mpr hn)
  have hc_mem : (c • ones) ∈ posOrthant n := fun _ ↦ by
    simp only [ones, PiLp.smul_apply, smul_eq_mul, mul_one, hc_pos.le]
  have habs_mem : absVec a ∈ posOrthant n := fun _ ↦ abs_nonneg _
  have heq :
      (c • ones).ofLp = (WithLp.toLp 2 (fun _ : Fin n ↦ (∑ i : Fin n, absVec a i) / n)).ofLp := by
    ext i
    simp [c, ones, absVec]
  have hmaj : TauCeti.MajorizedBy (c • ones).ofLp (absVec a).ofLp := by
    rw [heq]
    exact constAvg_majorizedBy hn (absVec a)
  have hschur := isSchurConcaveOn_weightedSectionVolume_posOrthant hK hc_mem habs_mem hmaj
  rw [hK.2.2.2.1.weightedSectionVolume_absVec a,
    weightedSectionVolume_smul K hc_pos.ne' ones, weightedSectionVolume_allOnes hn K] at hschur
  exact hschur

/-- **Theorem 1 (`thm:Schur`, chessboard cutting constant)**: for `n ≥ 1` and any $1$-symmetric
convex body `K` in `EuclideanSpace ℝ (Fin n)`,
`β_K = √n * vol_{n-1}(K ∩ (1, …, 1)ᗮ)`. -/
theorem chessboardConstant_eq_of_isOneSymmetricConvexBody {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K) :
    chessboardConstant K =
      Real.sqrt n * centralSectionVolume K (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp [ones] at hc
  have hB := hK.isCenteredSymmetricConvexBody
  rw [chessboardConstant_eq_sSup_weightedSectionVolume hn hB]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨weightedSectionVolume K ones, ones, hones_ne, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact weightedSectionVolume_le_diag_of_isOneSymmetricConvexBody hn hK ha
  · rw [← weightedSectionVolume_allOnes hn K]
    refine le_csSup ⟨Real.sqrt n * centralSectionVolume K ones, ?_⟩ ⟨ones, hones_ne, rfl⟩
    rintro _ ⟨a, ha, rfl⟩
    exact weightedSectionVolume_le_diag_of_isOneSymmetricConvexBody hn hK ha

/-- **Theorem 1 (`thm:Schur`, attained maximum form)**: for `n ≥ 1` and any $1$-symmetric convex
body `K`, the chessboard cutting supremum is attained at `(1, …, 1)`. -/
theorem isGreatest_chessboardConstant_of_isOneSymmetricConvexBody {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K) :
    IsGreatest
      {r : ℝ | ∃ (a : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        a ≠ 0 ∧ r = affineSectionChessboardSlice K a t}
      (Real.sqrt n * centralSectionVolume K (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))) := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp [ones] at hc
  refine ⟨⟨ones, 0, hones_ne, ?_⟩, ?_⟩
  · rw [affineSectionChessboardSlice_zero K hones_ne, weightedSectionVolume_allOnes hn K]
  · rintro _ ⟨a, t, ha, rfl⟩
    exact (affineSectionChessboardSlice_le_weightedSectionVolume
      hK.isCenteredSymmetricConvexBody ha t).trans
      (weightedSectionVolume_le_diag_of_isOneSymmetricConvexBody hn hK ha)

end SchurConcavity

/-! ### Monotonicity under $\ell_\infty$ Normalisation (Section 3.1, `thm:l_infty`) -/

section LinfMonotonicity

/-- The $\ell_\infty$ unit cube `ConvexBody.linfUnitBall n = [-1, 1]ⁿ` equals the convex hull of
its vertices `(±1, …, ±1)`. -/
theorem mem_linfUnitBall_iff_mem_convexHull_signVec {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (ConvexBody.linfUnitBall n : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ convexHull ℝ
        (Set.range fun ε : Fin n → ℤˣ ↦ WithLp.toLp 2 (fun j : Fin n ↦ ((ε j : ℤ) : ℝ))) := by
  let signVec : (Fin n → ℤˣ) → EuclideanSpace ℝ (Fin n) :=
    fun ε ↦ WithLp.toLp 2 (fun j ↦ ((ε j : ℤ) : ℝ))
  constructor
  · intro hx
    rw [SetLike.mem_coe, ConvexBody.mem_linfUnitBall] at hx
    have hind : ∀ (s : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)),
        (∀ i ∈ s, |y i| ≤ 1) → (∀ i ∉ s, y i = 1 ∨ y i = -1) →
        y ∈ convexHull ℝ (Set.range signVec) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro y _ hpm
        have hε : ∃ ε : Fin n → ℤˣ, signVec ε = y := by
          refine ⟨fun i ↦ if y i = 1 then 1 else -1, ?_⟩
          ext i
          rcases hpm i (Finset.notMem_empty i) with hi | hi
          · simp [signVec, hi]
          · simp [signVec, hi, show (-1 : ℝ) ≠ 1 by norm_num]
        obtain ⟨ε, rfl⟩ := hε
        exact subset_convexHull ℝ _ ⟨ε, rfl⟩
      | insert j s hj ih =>
        intro y hy1 hpm
        let y_pos : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update y.ofLp j (1 : ℝ))
        let y_neg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update y.ofLp j (-1 : ℝ))
        have hy_pos_mem : y_pos ∈ convexHull ℝ (Set.range signVec) := by
          refine ih y_pos (fun i hi ↦ ?_) (fun i hi ↦ ?_)
          · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simpa [y_pos, hij] using hy1 i (Finset.mem_insert_of_mem hi)
          · by_cases hij : i = j
            · subst hij; left; simp [y_pos]
            · simpa [y_pos, hij] using hpm i (by simp [Finset.mem_insert, hij, hi])
        have hy_neg_mem : y_neg ∈ convexHull ℝ (Set.range signVec) := by
          refine ih y_neg (fun i hi ↦ ?_) (fun i hi ↦ ?_)
          · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simpa [y_neg, hij] using hy1 i (Finset.mem_insert_of_mem hi)
          · by_cases hij : i = j
            · subst hij; right; simp [y_neg]
            · simpa [y_neg, hij] using hpm i (by simp [Finset.mem_insert, hij, hi])
        have hyj : |y j| ≤ 1 := hy1 j (Finset.mem_insert_self j s)
        obtain ⟨hyj_lo, hyj_hi⟩ := abs_le.mp hyj
        let a : ℝ := (1 + y j) / 2
        let b : ℝ := (1 - y j) / 2
        have ha : 0 ≤ a := by dsimp [a]; linarith
        have hb : 0 ≤ b := by dsimp [b]; linarith
        have hab : a + b = 1 := by dsimp [a, b]; ring
        have hcomb : a • y_pos + b • y_neg = y := by
          ext i
          by_cases hij : i = j
          · subst hij
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y_pos, y_neg,
              Function.update_self]
            dsimp [a, b]; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y_pos, y_neg,
              Function.update_of_ne hij]
            rw [← add_mul, hab, one_mul]
        rw [← hcomb]
        exact (convex_convexHull ℝ _) hy_pos_mem hy_neg_mem ha hb hab
    exact hind Finset.univ x (fun i _ ↦ hx i) (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))
  · intro hx
    have hsub : convexHull ℝ (Set.range signVec) ⊆
        (ConvexBody.linfUnitBall n : Set (EuclideanSpace ℝ (Fin n))) := by
      refine convexHull_min ?_ (ConvexBody.linfUnitBall n).convex
      rintro _ ⟨ε, rfl⟩
      rw [SetLike.mem_coe, ConvexBody.mem_linfUnitBall]
      intro j
      rcases Int.units_eq_one_or (ε j) with h | h <;> simp [signVec, h]
    exact hsub hx

/-- **Aliev's lemma extended to all origin-symmetric convex bodies (Section 3.1, line 284)**:
for any centered symmetric convex body `K` in `EuclideanSpace ℝ (Fin n)`, the maximum of `N_K`
over the unit $\ell_\infty$-ball `[-1, 1]ⁿ` is attained at a vertex `ε ∈ {±1}ⁿ`. -/
theorem exists_signVec_le_busemannSectionNorm_of_mem_linfUnitBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K) :
    ∃ ε : Fin n → ℤˣ, ∀ x ∈ (ConvexBody.linfUnitBall n : Set (EuclideanSpace ℝ (Fin n))),
      busemannSectionNorm K x ≤
        busemannSectionNorm K (WithLp.toLp 2 (fun j : Fin n ↦ ((ε j : ℤ) : ℝ))) := by
  let signVec : (Fin n → ℤˣ) → EuclideanSpace ℝ (Fin n) :=
    fun ε ↦ WithLp.toLp 2 (fun j ↦ ((ε j : ℤ) : ℝ))
  obtain ⟨ε₀, -, hε₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → ℤˣ))
    (fun ε ↦ busemannSectionNorm K (signVec ε)) Finset.univ_nonempty
  refine ⟨ε₀, fun x hx ↦ ?_⟩
  rw [mem_linfUnitBall_iff_mem_convexHull_signVec] at hx
  have hconv_le : Convex ℝ
      {z : EuclideanSpace ℝ (Fin n) |
        busemannSectionNorm K z ≤ busemannSectionNorm K (signVec ε₀)} := by
    simpa only [Set.mem_univ, true_and] using
      (convexOn_busemannSectionNorm hK).convex_le (busemannSectionNorm K (signVec ε₀))
  have hsub : convexHull ℝ (Set.range signVec) ⊆
      {z : EuclideanSpace ℝ (Fin n) |
        busemannSectionNorm K z ≤ busemannSectionNorm K (signVec ε₀)} := by
    refine convexHull_min ?_ hconv_le
    rintro _ ⟨ε, rfl⟩
    exact hε₀_max ε (Finset.mem_univ ε)
  exact hsub hx

private lemma even_convexOn_monotone_nonneg {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (heven : ∀ u : ℝ, f (-u) = f u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : f s ≤ f t := by
  rcases eq_or_lt_of_le (hs.trans hst) with ht0 | ht_pos
  · have hs0 : s = 0 := le_antisymm (ht0 ▸ hst) hs
    rw [hs0, ← ht0]
  · let a : ℝ := (t + s) / (2 * t)
    let b : ℝ := (t - s) / (2 * t)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hst) (by positivity)
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [ht_pos.ne']
      ring
    have hs_eq : a • t + b • (-t) = s := by
      simp only [smul_eq_mul, a, b]
      field_simp [ht_pos.ne']
      ring
    have hineq := hconv.2 (mem_univ t) (mem_univ (-t)) ha hb hab
    rw [hs_eq, smul_eq_mul, smul_eq_mul, heven t, ← add_mul, hab, one_mul] at hineq
    exact hineq

/-- **Theorem 6 (`thm:l_infty`, coordinatewise monotonicity)**: for any centered symmetric
unconditional convex body `K` (in particular, any $1$-symmetric convex body),
`busemannSectionNorm K` is nondecreasing in each coordinate on `posOrthant n`. -/
theorem busemannSectionNorm_update_mono {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody K) (hUnc : IsUnconditional K)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    busemannSectionNorm K (WithLp.toLp 2 (Function.update x.ofLp j s)) ≤
      busemannSectionNorm K (WithLp.toLp 2 (Function.update x.ofLp j t)) := by
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update x.ofLp j (0 : ℝ))
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  let L : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight ej).toAffineMap + AffineMap.const ℝ ℝ x₀
  have hL : ∀ u : ℝ, L u = WithLp.toLp 2 (Function.update x.ofLp j u) := fun u ↦ by
    ext i
    by_cases hij : i = j
    · subst hij; simp [L, x₀, ej]
    · simp [L, x₀, ej, hij]
  have hf_conv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ busemannSectionNorm K (L u)) :=
    (convexOn_busemannSectionNorm hB).comp_affineMap L
  have hf_even : ∀ u : ℝ, busemannSectionNorm K (L (-u)) = busemannSectionNorm K (L u) := fun u ↦ by
    have hrefl : L (-u) = coordReflection j (L u) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [hL]
      · simp [hL, hij]
    rw [hrefl]
    exact hUnc.busemannSectionNorm_coordReflection j (L u)
  simpa only [hL] using even_convexOn_monotone_nonneg hf_conv hf_even hs hst

/-- **Theorem 6 (`thm:l_infty`, orthant monotonicity)**: for any $1$-symmetric (or centered
symmetric unconditional) convex body `K`, if `0 ≤ x i ≤ y i` for all `i : Fin n`, then
`N_K(x) ≤ N_K(y)`. -/
theorem busemannSectionNorm_mono_on_posOrthant {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hB : IsCenteredSymmetricConvexBody K)
    (hUnc : IsUnconditional K) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posOrthant n) (hxy : ∀ i : Fin n, x i ≤ y i) :
    busemannSectionNorm K x ≤ busemannSectionNorm K y := by
  have hind : ∀ s : Finset (Fin n),
      busemannSectionNorm K x ≤
        busemannSectionNorm K (WithLp.toLp 2 (s.piecewise y.ofLp x.ofLp)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      convert le_rfl using 2
      ext i
      simp
    | insert j s hj ih =>
      let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (s.piecewise y.ofLp x.ofLp)
      have hz_j : z j = x j := by simp [z, hj]
      have hupd : WithLp.toLp 2 ((insert j s).piecewise y.ofLp x.ofLp) =
          WithLp.toLp 2 (Function.update z.ofLp j (y j)) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [z, hij]
      have hz_self : WithLp.toLp 2 (Function.update z.ofLp j (x j)) = z := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [hz_j]
        · simp [z, hij]
      have ih' : busemannSectionNorm K x ≤ busemannSectionNorm K z := ih
      refine ih'.trans ?_
      rw [hupd]
      conv_lhs => rw [← hz_self]
      exact busemannSectionNorm_update_mono hB hUnc z j (hx j) (hxy j)
  have hall := hind Finset.univ
  convert hall using 2
  ext i
  simp

/-- Theorem 6 (`thm:l_infty`) for `1`-symmetric convex bodies: `N_K(x) ≤ N_K(y)` whenever
`x, y ∈ posOrthant n` satisfy `x ≤ y`. -/
theorem IsOneSymmetricConvexBody.busemannSectionNorm_mono {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posOrthant n) (hxy : ∀ i : Fin n, x i ≤ y i) :
    busemannSectionNorm K x ≤ busemannSectionNorm K y :=
  busemannSectionNorm_mono_on_posOrthant hK.isCenteredSymmetricConvexBody hK.2.2.2.1 hx hxy

/-- **Theorem 6 (`thm:l_infty`, `[0, 1]ⁿ` bound)**: for any $1$-symmetric convex body `K` and any
`x ∈ [0, 1]ⁿ`, `N_K(x) ≤ N_K(1, …, 1)`. -/
theorem busemannSectionNorm_le_allOnes_of_mem_unitCube {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1) :
    busemannSectionNorm K x ≤
      busemannSectionNorm K (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) :=
  hK.busemannSectionNorm_mono (fun i ↦ (hx i).1) (fun i ↦ (hx i).2)

/-- **Theorem 6 (`thm:l_infty`, attained maximum on `[0, 1]ⁿ`)**:
`max_{x ∈ [0, 1]ⁿ} N_K(x) = N_K(1, …, 1)` for any $1$-symmetric convex body `K`. -/
theorem isGreatest_busemannSectionNorm_unitCube {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsOneSymmetricConvexBody K) :
    IsGreatest
      ((busemannSectionNorm K) '' {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1})
      (busemannSectionNorm K (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))) := by
  refine ⟨⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact busemannSectionNorm_le_allOnes_of_mem_unitCube hK hx

end LinfMonotonicity

/-! ### Concrete $1$-Symmetric Convex Bodies and Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- The centered unit cube `Q_n = [-1/2, 1/2]ⁿ` in `EuclideanSpace ℝ (Fin n)` (`lines 116–119`). -/
def unitCubeBody (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1 / 2}

/-- Definitional unfolding of `Papers.arxiv_2312_13922.unitCubeBody`. -/
theorem unitCubeBody_def (n : ℕ) :
    unitCubeBody n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1 / 2} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2312_13922.unitCubeBody`. -/
@[simp, grind =]
theorem mem_unitCubeBody_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCubeBody n ↔ ∀ i : Fin n, |x i| ≤ 1 / 2 :=
  Iff.rfl

/-- `unitCubeBody n` is the `1 / 2`-homothety of `ConvexBody.linfUnitBall n`. -/
theorem unitCubeBody_eq_half_smul_linfUnitBall (n : ℕ) :
    unitCubeBody n =
      (1 / 2 : ℝ) • (ConvexBody.linfUnitBall n : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x
  simp only [mem_unitCubeBody_iff, Set.mem_smul_set, SetLike.mem_coe, ConvexBody.mem_linfUnitBall]
  constructor
  · intro hx
    refine ⟨(2 : ℝ) • x, fun i ↦ ?_, by module⟩
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hx i) zero_le_two
  · rintro ⟨y, hy, rfl⟩ i
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hy i) (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- For every `n : ℕ`, `unitCubeBody n` (`Q_n = [-1/2, 1/2]ⁿ`) is a $1$-symmetric convex body. -/
theorem isOneSymmetricConvexBody_unitCubeBody (n : ℕ) :
    IsOneSymmetricConvexBody (unitCubeBody n) := by
  have hcomp : IsCompact (unitCubeBody n) := by
    rw [unitCubeBody_eq_half_smul_linfUnitBall]
    exact (ConvexBody.linfUnitBall n).isCompact.smul (1 / 2 : ℝ)
  have hconv : Convex ℝ (unitCubeBody n) := by
    rw [unitCubeBody_eq_half_smul_linfUnitBall]
    exact (ConvexBody.linfUnitBall n).convex.smul (1 / 2 : ℝ)
  have hint : (interior (unitCubeBody n)).Nonempty := by
    refine ⟨0, interior_maximal (fun x hx ↦ ?_) isOpen_ball
      (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))⟩
    intro i
    have hnorm : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact hnorm.trans (mem_ball_zero_iff.mp hx).le
  refine ⟨hconv, hcomp, hint, fun j x hx i ↦ ?_, fun σ x hx i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa using hx i
    · simp only [coordReflection_apply, Function.update_of_ne hij]
      exact hx i
  · exact hx (σ i)

/-- **Aliev's theorem for the unit cube `Q_n` (lines 116–119)**: for all `n ≥ 1`,
`β_{Q_n} = √n * vol_{n-1}(Q_n ∩ (1, …, 1)ᗮ)`. -/
theorem chessboardConstant_unitCubeBody_eq {n : ℕ} (hn : 1 ≤ n) :
    chessboardConstant (unitCubeBody n) =
      Real.sqrt n *
        centralSectionVolume (unitCubeBody n) (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) :=
  chessboardConstant_eq_of_isOneSymmetricConvexBody hn (isOneSymmetricConvexBody_unitCubeBody n)

/-- Every $\ell_q^n$ unit ball `ConvexBody.lpUnitBall n q hq` (`1 ≤ q`) is a $1$-symmetric convex
body. -/
theorem isOneSymmetricConvexBody_lpUnitBall (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    IsOneSymmetricConvexBody (ConvexBody.lpUnitBall n q hq : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨(ConvexBody.lpUnitBall n q hq).convex, (ConvexBody.lpUnitBall n q hq).isCompact,
    ⟨0, ConvexBody.zero_mem_interior_lpUnitBall n q hq⟩, fun j x hx ↦ ?_, fun σ x hx ↦ ?_⟩
  · rw [SetLike.mem_coe, ConvexBody.mem_lpUnitBall] at hx ⊢
    have hsum : ∑ i : Fin n, |coordReflection j x i| ^ q = ∑ i : Fin n, |x i| ^ q := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rwa [hsum]
  · rw [SetLike.mem_coe, ConvexBody.mem_lpUnitBall] at hx ⊢
    have hsum : ∑ i : Fin n, |coordPermIso σ x i| ^ q = ∑ i : Fin n, |x i| ^ q :=
      σ.sum_comp Finset.univ (fun i ↦ |x i| ^ q) (by simp)
    rwa [hsum]

/-- Every cross-polytope `ConvexBody.l1UnitBall n` is a $1$-symmetric convex body. -/
theorem isOneSymmetricConvexBody_l1UnitBall (n : ℕ) :
    IsOneSymmetricConvexBody (ConvexBody.l1UnitBall n : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa [ConvexBody.l1UnitBall_def] using isOneSymmetricConvexBody_lpUnitBall n 1 le_rfl

/-- Every Euclidean closed unit ball `closedBall (0 : EuclideanSpace ℝ (Fin n)) 1` is a
$1$-symmetric convex body. -/
theorem isOneSymmetricConvexBody_closedBall (n : ℕ) :
    IsOneSymmetricConvexBody (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hint : (interior (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one)⟩
  refine ⟨convex_closedBall 0 1, isCompact_closedBall 0 1, hint, fun j x hx ↦ ?_,
    fun σ x hx ↦ ?_⟩
  · simpa [mem_closedBall_zero_iff, (coordReflection j).norm_map] using hx
  · simpa [mem_closedBall_zero_iff, (coordPermIso σ).norm_map] using hx

/-- Quantitative witness in `ℝ²`: the chessboard cutting constant of the unit disk
`closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` is `2 * √2`. -/
theorem chessboardConstant_closedBall_fin_two :
    chessboardConstant (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 2 * Real.sqrt 2 := by
  rw [chessboardConstant_eq_of_isOneSymmetricConvexBody (by decide : 1 ≤ 2)
    (isOneSymmetricConvexBody_closedBall 2)]
  have hne : WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at hc
  rw [centralSectionVolume_closedBall_fin_two hne, mul_comm]
  simp

/-- Quantitative witness in `ℝ³`: the chessboard cutting constant of the unit ball
`closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1` is `π * √3`. -/
theorem chessboardConstant_closedBall_fin_three :
    chessboardConstant (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * Real.sqrt 3 := by
  rw [chessboardConstant_eq_of_isOneSymmetricConvexBody (by decide : 1 ≤ 3)
    (isOneSymmetricConvexBody_closedBall 3)]
  have hne : WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp at hc
  rw [centralSectionVolume_closedBall_fin_three hne, mul_comm]
  simp

end ConcreteWitnesses

end Papers.arxiv_2312_13922

end
