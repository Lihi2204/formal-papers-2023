module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Wang, "Locally Optimal Eigenvectors of
   Regular Simplex Tensors", arXiv:2303.00274, https://arxiv.org/abs/2303.00274v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00274.Reformulation
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Appendix: Matrix Spectral Lemmas and Constrained Second-Order Optimality

This module formalizes the Appendix of Lei Wang, *"Locally Optimal Eigenvectors of Regular
Simplex Tensors"* (`arXiv:2303.00274v2`), together with the constrained first- and second-order
optimality criteria for spherical and reformulated tensor optimization:

- Direct-sum eigenpairs, characteristic polynomial factorization, and block quadratic-form
  splitting.
- Block-matrix determinant Schur complement expansion.
- Weyl's additive eigenvalue inequalities in ascending order.
- Characteristic polynomial relation between `B * A` and `A * B` for rectangular matrices.
- Constrained first- and second-order necessary and sufficient optimality conditions, projected
  and QR-reduced Hessian characterizations, saddle-point criteria, and a sharpness counterexample
  showing that nonpositivity of the sphere Hessian on the tangent hyperplane does not exclude
  constrained saddle points.

## Main declarations

- `Papers.arxiv_2303_00274.matrixDirectSum_mulVec_inl`,
  `Papers.arxiv_2303_00274.matrixDirectSum_mulVec_inr`,
  `Papers.arxiv_2303_00274.charpoly_matrixDirectSum`,
  `Papers.arxiv_2303_00274.dotProduct_matrixDirectSum_mulVec`: direct-sum eigenpairs,
  characteristic polynomial product, and quadratic-form decomposition.
- `Papers.arxiv_2303_00274.det_fromBlocks_eq_det_mul_schur`,
  `Papers.arxiv_2303_00274.det_reindex_fromBlocks_eq_det_mul_schur`: block determinant Schur
  complement formula.
- `Papers.arxiv_2303_00274.ascendingEigenvalues`,
  `Papers.arxiv_2303_00274.le_ascendingEigenvalues_add`,
  `Papers.arxiv_2303_00274.ascendingEigenvalues_add_le`: Weyl's inequalities in ascending
  eigenvalue order.
- `Papers.arxiv_2303_00274.charpoly_mul_comm_pad_zero`,
  `Papers.arxiv_2303_00274.charpoly_mul_comm_pad_two`: rectangular product characteristic
  polynomial identity.
- `Papers.arxiv_2303_00274.isZEigenpair_and_sphereHessian_nonpos_of_isLocalMaxOn`,
  `Papers.arxiv_2303_00274.isStrictLocalMaxOn_of_sphereHessian_neg`,
  `Papers.arxiv_2303_00274.isReformulatedKKT_and_hessian_nonpos_of_isLocalMaxOn`,
  `Papers.arxiv_2303_00274.isStrictLocalMaxOn_of_reformulatedHessian_neg`,
  `Papers.arxiv_2303_00274.isStrictLocalMinOn_of_reformulatedHessian_pos`,
  `Papers.arxiv_2303_00274.isSaddlePointOn_of_reformulatedHessian_indefinite`,
  `Papers.arxiv_2303_00274.exists_symmetric_zEigenpair_sphereHessian_nonpos_isSaddlePointOn`:
  constrained second-order optimality and sharpness.
-/

public section

namespace Papers.arxiv_2303_00274

open Filter Topology
open scoped Matrix

/-! ### Direct-sum eigenpairs, characteristic polynomial, and quadratic form -/

/-- Block matrix-vector multiplication of `matrixDirectSum A B` against a vector assembled via
`Sum.elim` and `finSumFinEquiv`. -/
theorem matrixDirectSum_mulVec_sumElim {R : Type*} [CommSemiring R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (u : Fin n₁ → R) (v : Fin n₂ → R) :
    matrixDirectSum A B *ᵥ (Sum.elim u v ∘ finSumFinEquiv.symm) =
      Sum.elim (A *ᵥ u) (B *ᵥ v) ∘ finSumFinEquiv.symm := by
  ext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  have hblk (t : Fin n₁ ⊕ Fin n₂) :
      matrixDirectSum A B (finSumFinEquiv s) (finSumFinEquiv t) =
        Matrix.fromBlocks A 0 0 B s t := by
    simpa [Matrix.submatrix_apply] using
      congr_fun (congr_fun (submatrix_finSumFinEquiv_matrixDirectSum A B) s) t
  simp_rw [hblk]
  change (Matrix.fromBlocks A 0 0 B *ᵥ Sum.elim u v) s = Sum.elim (A *ᵥ u) (B *ᵥ v) s
  simp [Matrix.fromBlocks_mulVec]

/-- Embedding an eigenpair `(lam, u)` of `A` into the first block gives an eigenpair of
`matrixDirectSum A B`. -/
theorem matrixDirectSum_mulVec_inl {R : Type*} [CommSemiring R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    {u : Fin n₁ → R} {lam : R} (hu : A *ᵥ u = lam • u) :
    matrixDirectSum A B *ᵥ (Sum.elim u (0 : Fin n₂ → R) ∘ finSumFinEquiv.symm) =
      lam • (Sum.elim u (0 : Fin n₂ → R) ∘ finSumFinEquiv.symm) := by
  rw [matrixDirectSum_mulVec_sumElim, hu, Matrix.mulVec_zero]
  ext k; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  rcases s with i | j <;> simp

/-- Embedding an eigenpair `(sig, v)` of `B` into the second block gives an eigenpair of
`matrixDirectSum A B`. -/
theorem matrixDirectSum_mulVec_inr {R : Type*} [CommSemiring R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    {v : Fin n₂ → R} {sig : R} (hv : B *ᵥ v = sig • v) :
    matrixDirectSum A B *ᵥ (Sum.elim (0 : Fin n₁ → R) v ∘ finSumFinEquiv.symm) =
      sig • (Sum.elim (0 : Fin n₁ → R) v ∘ finSumFinEquiv.symm) := by
  rw [matrixDirectSum_mulVec_sumElim, Matrix.mulVec_zero, hv]
  ext k; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  rcases s with i | j <;> simp

/-- The characteristic polynomial of `matrixDirectSum A B` factors as the product of the
characteristic polynomials of `A` and `B`. -/
theorem charpoly_matrixDirectSum {R : Type*} [CommRing R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    (matrixDirectSum A B).charpoly = A.charpoly * B.charpoly := by
  rw [matrixDirectSum_def, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Quadratic-form splitting for `matrixDirectSum A B` along the `Fin.castAdd` and `Fin.natAdd`
coordinate blocks. -/
theorem dotProduct_matrixDirectSum_mulVec {R : Type*} [CommSemiring R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (w : Fin (n₁ + n₂) → R) :
    w ⬝ᵥ (matrixDirectSum A B *ᵥ w) =
      (fun i ↦ w (Fin.castAdd n₂ i)) ⬝ᵥ (A *ᵥ fun i ↦ w (Fin.castAdd n₂ i)) +
        (fun j ↦ w (Fin.natAdd n₁ j)) ⬝ᵥ (B *ᵥ fun j ↦ w (Fin.natAdd n₁ j)) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_add]; simp [matrixDirectSum_castAdd_castAdd, matrixDirectSum_castAdd_natAdd]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_add]; simp [matrixDirectSum_natAdd_castAdd, matrixDirectSum_natAdd_natAdd]

/-! ### Block determinant Schur complement -/

/-- Determinant of a `2 × 2` block matrix in terms of an invertible bottom-right block `D` and
its Schur complement `A - B * D⁻¹ * C`. -/
theorem det_fromBlocks_eq_det_mul_schur {R : Type*} [CommRing R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₁) (Fin n₂) R)
    (C : Matrix (Fin n₂) (Fin n₁) R) (D : Matrix (Fin n₂) (Fin n₂) R) (hD : IsUnit D.det) :
    (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  obtain ⟨inst⟩ := ((Matrix.isUnit_iff_isUnit_det D).mpr hD).nonempty_invertible
  let : Invertible D := inst
  rw [Matrix.det_fromBlocks₂₂ A B C D, Matrix.invOf_eq_nonsing_inv]

/-- Schur complement determinant formula for a block matrix reindexed onto `Fin (n₁ + n₂)` via
`finSumFinEquiv`. -/
theorem det_reindex_fromBlocks_eq_det_mul_schur {R : Type*} [CommRing R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₁) (Fin n₂) R)
    (C : Matrix (Fin n₂) (Fin n₁) R) (D : Matrix (Fin n₂) (Fin n₂) R) (hD : IsUnit D.det) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)).det =
      D.det * (A - B * D⁻¹ * C).det := by
  rw [Matrix.det_reindex_self, det_fromBlocks_eq_det_mul_schur A B C D hD]

/-! ### Weyl's additive eigenvalue inequalities in ascending order -/

/-- Eigenvalues of a real symmetric (Hermitian) `n × n` matrix arranged in ascending order,
defined by reversing the decreasing enumeration `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def ascendingEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : ℝ :=
  hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.rev i))

theorem ascendingEigenvalues_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    ascendingEigenvalues hA i =
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.rev i)) := by rfl

@[simp]
theorem ascendingEigenvalues_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    ascendingEigenvalues hA i =
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.rev i)) := by rfl

/-- The ascending eigenvalue enumeration `ascendingEigenvalues hA` is monotone nondecreasing. -/
theorem monotone_ascendingEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Monotone (ascendingEigenvalues hA) := by
  intro i j hij
  rw [ascendingEigenvalues_apply, ascendingEigenvalues_apply]
  apply hA.eigenvalues₀_antitone
  simp only [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_rev]; omega

/-- Lower Weyl inequality in ascending order: if `(j : ℕ) + k ≤ i`, then the `i`-th ascending
eigenvalue of `A + B` is at least the sum of the `j`-th of `A` and the `k`-th of `B`. -/
theorem le_ascendingEigenvalues_add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {i j k : Fin n} (hjk : (j : ℕ) + k ≤ i) :
    ascendingEigenvalues hA j + ascendingEigenvalues hB k ≤
      ascendingEigenvalues (hA.add hB) i := by
  rw [ascendingEigenvalues_apply, ascendingEigenvalues_apply, ascendingEigenvalues_apply]
  refine hA.le_eigenvalues₀_add hB ?_
  simp only [Fin.val_cast, Fin.val_rev, Fintype.card_fin]; omega

/-- Upper Weyl inequality in ascending order: if `(i : ℕ) + (n - 1) ≤ j + k`, then the `i`-th
ascending eigenvalue of `A + B` is at most the sum of the `j`-th of `A` and the `k`-th of `B`. -/
theorem ascendingEigenvalues_add_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {i j k : Fin n}
    (hijk : (i : ℕ) + (n - 1) ≤ j + k) :
    ascendingEigenvalues (hA.add hB) i ≤
      ascendingEigenvalues hA j + ascendingEigenvalues hB k := by
  rw [ascendingEigenvalues_apply, ascendingEigenvalues_apply, ascendingEigenvalues_apply]
  refine hA.eigenvalues₀_add_le hB ?_
  simp only [Fin.val_cast, Fin.val_rev]; omega

/-! ### Characteristic polynomial of `B * A` versus `A * B` -/

/-- For `A : Matrix (Fin m) (Fin n) R` and `B : Matrix (Fin n) (Fin m) R` with `m ≤ n`, the
characteristic polynomial of `B * A` equals `X ^ (n - m)` times that of `A * B`. -/
theorem charpoly_mul_comm_pad_zero {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) (hmn : m ≤ n) :
    (B * A).charpoly = Polynomial.X ^ (n - m) * (A * B).charpoly := by
  have hle : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := by simpa using hmn
  simpa using Matrix.charpoly_mul_comm_of_le B A hle

/-- Specialization of `charpoly_mul_comm_pad_zero` when `m + 2 = n`, padding the spectrum of
`A * B` by two zero eigenvalues. -/
theorem charpoly_mul_comm_pad_two {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) (h2 : m + 2 = n) :
    (B * A).charpoly = Polynomial.X ^ 2 * (A * B).charpoly := by
  subst h2; simpa using charpoly_mul_comm_pad_zero A B (Nat.le_add_right m 2)

/-! ### Private calculus and linear-algebra helpers for constrained second-order optimality -/

private lemma dot_self_eq_sum_sq {d : ℕ} (w : Fin d → ℝ) :
    w ⬝ᵥ w = ∑ i : Fin d, w i ^ 2 := by simp [dotProduct, sq]

private lemma unit_smul_of_ne_zero {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (r⁻¹ • w) ⬝ᵥ (r⁻¹ • w) = 1 ∧ w = r • (r⁻¹ • w) := by
  have hex : ∃ i : Fin d, w i ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hw_pos : 0 < w ⬝ᵥ w := by
    rw [dot_self_eq_sum_sq]
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (w j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  let r : ℝ := Real.sqrt (w ⬝ᵥ w)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  have hsq : r * r = w ⬝ᵥ w := Real.mul_self_sqrt hw_pos.le
  refine ⟨r, hr_pos, ?_, by simp [smul_smul, hr_pos.ne']⟩
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← hsq]
  field_simp [hr_pos.ne']

private lemma second_deriv_nonpos_of_isLocalMax_zero {g g₁ : ℝ → ℝ} {g₂ : ℝ}
    (hmax : IsLocalMax g 0) (hg : ∀ t : ℝ, HasDerivAt g (g₁ t) t) (hg₁0 : g₁ 0 = 0)
    (hg₂ : HasDerivAt g₁ g₂ 0) : g₂ ≤ 0 := by
  by_contra! hg₂_pos
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp ((hasDerivAt_iff_isLittleO.mp hg₂).bound (half_pos hg₂_pos))
  let t₀ : ℝ := min δ ε / 2
  have ht₀_pos : 0 < t₀ := half_pos (lt_min hδ_pos hε_pos)
  have ht₀_δ : t₀ < δ :=
    (div_lt_self (lt_min hδ_pos hε_pos) one_lt_two).trans_le (min_le_left _ _)
  have ht₀_ε : t₀ < ε :=
    (div_lt_self (lt_min hδ_pos hε_pos) one_lt_two).trans_le (min_le_right _ _)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g₁ ht₀_pos
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ hg t)
  have hbound := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]; exact hc_mem.2.trans ht₀_δ)
  simp only [hg₁0, sub_zero, Real.norm_eq_abs, smul_eq_mul, abs_of_pos hc_mem.1] at hbound
  have hc_pos : 0 < g₁ c := by linarith [(abs_le.mp hbound).1, mul_pos hc_mem.1 hg₂_pos]
  rw [sub_zero] at hc_eq
  have hgt : g 0 < g t₀ :=
    sub_pos.mp ((div_pos_iff_of_pos_right ht₀_pos).mp (hc_eq ▸ hc_pos))
  exact not_le_of_gt hgt (hε (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact ht₀_ε))

private noncomputable def circleArc {d : ℕ} (v u : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  Real.cos t • v + Real.sin t • u

private noncomputable def circleArcDeriv {d : ℕ} (v u : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  (-Real.sin t) • v + Real.cos t • u

private lemma circleArc_zero {d : ℕ} (v u : Fin d → ℝ) : circleArc v u 0 = v := by
  ext i; simp [circleArc]

private lemma circleArcDeriv_zero {d : ℕ} (v u : Fin d → ℝ) : circleArcDeriv v u 0 = u := by
  ext i; simp [circleArcDeriv]

private lemma continuous_circleArc {d : ℕ} (v u : Fin d → ℝ) : Continuous (circleArc v u) := by
  refine continuous_pi fun i ↦ ?_
  simp only [circleArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma hasDerivAt_circleArc {d : ℕ} (v u : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (circleArc v u) (circleArcDeriv v u t) t :=
  ((Real.hasDerivAt_cos t).smul_const v).add ((Real.hasDerivAt_sin t).smul_const u)

private lemma hasDerivAt_circleArc_coord {d : ℕ} (v u : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s ↦ circleArc v u s i) (circleArcDeriv v u t i) t :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_circleArc v u t)

private lemma hasDerivAt_circleArcDeriv_zero {d : ℕ} (v u : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t ↦ circleArcDeriv v u t i) (-v i) 0 := by
  have h := (((Real.hasDerivAt_sin 0).neg).mul_const (v i)).add
    ((Real.hasDerivAt_cos 0).mul_const (u i))
  exact h.congr_deriv (by simp)

private lemma circleArc_dotProduct_self {d : ℕ} {v u : Fin d → ℝ}
    (hv : v ⬝ᵥ v = 1) (hu : u ⬝ᵥ u = 1) (hvu : v ⬝ᵥ u = 0) (t : ℝ) :
    circleArc v u t ⬝ᵥ circleArc v u t = 1 := by
  have huv : u ⬝ᵥ v = 0 := by rwa [dotProduct_comm]
  calc circleArc v u t ⬝ᵥ circleArc v u t
    _ = (Real.cos t) ^ 2 * (v ⬝ᵥ v) + Real.cos t * Real.sin t * (v ⬝ᵥ u) +
          Real.sin t * Real.cos t * (u ⬝ᵥ v) + (Real.sin t) ^ 2 * (u ⬝ᵥ u) := by
        simp only [circleArc, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]; ring
    _ = (Real.cos t) ^ 2 + (Real.sin t) ^ 2 := by rw [hv, hu, hvu, huv]; ring
    _ = 1 := Real.cos_sq_add_sin_sq t

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt

private lemma contDiff_coord {d : ℕ} {k : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ k (fun y : Fin d → ℝ ↦ y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff

private lemma hasFDerivAt_dot_self {d : ℕ} (x : Fin d → ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ ↦ y ⬝ᵥ y)
      ((2 : ℝ) • ∑ i : Fin d, x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x := by
  have h : HasFDerivAt (fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2)
      ((2 : ℝ) • ∑ i : Fin d, x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_coord i x).pow 2).congr_fderiv ?_
    ext p
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [show (fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2) = fun y ↦ y ⬝ᵥ y from
    funext fun y ↦ (dot_self_eq_sum_sq y).symm] at h

private lemma isStrictLocalMinOn_eqCon_of_hessian {d : ℕ} {ιEq : Type*} [Fintype ιEq]
    {obj : (Fin d → ℝ) → ℝ} {eqCon : ιEq → (Fin d → ℝ) → ℝ} {S : Set (Fin d → ℝ)}
    {x : Fin d → ℝ} {μ : ιEq → ℝ} {gradL : (Fin d → ℝ) → Fin d → ℝ}
    {hessL : Fin d → (Fin d → ℝ) →L[ℝ] ℝ}
    (hS_eq : ∀ y : Fin d → ℝ, y ∈ S ↔ ∀ j : ιEq, eqCon j y = 0) (hx : x ∈ S)
    (hf_cd : ContDiffAt ℝ 2 obj x) (hEq_cd : ∀ j : ιEq, ContDiffAt ℝ 2 (eqCon j) x)
    (hlag_fd : ∀ y : Fin d → ℝ, HasFDerivAt (fun z ↦ obj z - ∑ j : ιEq, μ j * eqCon j z)
      (∑ i : Fin d, gradL y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) y)
    (hstat : ∀ i : Fin d, gradL x i = 0)
    (hhess_fd : ∀ i : Fin d, HasFDerivAt (fun y ↦ gradL y i) (hessL i) x)
    (hpd : ∀ p : Fin d → ℝ, (∀ j : ιEq, fderiv ℝ (eqCon j) x p = 0) → p ≠ 0 →
      0 < ∑ i : Fin d, hessL i p * p i) :
    Optimization.IsStrictLocalMinOn obj S x := by
  let P : Optimization.NonlinearProgram (Fin d → ℝ) ιEq Empty :=
    { obj := obj, eqCon := eqCon, ineqCon := isEmptyElim }
  have hfeas : P.feasibleSet = S := by
    ext y
    simp [P, Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff, hS_eq]
  rw [← hfeas]
  have hlag_eq : (fun z ↦ P.lagrangian z μ isEmptyElim) =
      fun z ↦ obj z - ∑ j : ιEq, μ j * eqCon j z := by
    ext z; simp [P, Optimization.NonlinearProgram.lagrangian_apply]
  have hL₁ (y : Fin d → ℝ) : HasFDerivAt (fun z ↦ P.lagrangian z μ isEmptyElim)
      (∑ i : Fin d, gradL y i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) y := by
    rw [hlag_eq]; exact hlag_fd y
  have hkkt : P.IsKKTPoint x μ isEmptyElim := by
    rw [P.isKKTPoint_iff_fderiv_lagrangian μ isEmptyElim (hf_cd.differentiableAt (by simp))
      (fun j ↦ (hEq_cd j).differentiableAt (by simp)) isEmptyElim]
    refine ⟨⟨(hS_eq x).mp hx, isEmptyElim⟩, isEmptyElim, isEmptyElim, ?_⟩
    rw [(hL₁ x).fderiv]; ext p; simp [hstat]
  have hssosc : P.HasSSOSC x μ isEmptyElim := by
    rw [P.hasSSOSC_iff]
    intro p hp hp_ne
    have hL₁_eq : (fun y ↦ fderiv ℝ (fun z ↦ P.lagrangian z μ isEmptyElim) y) = fun y ↦
        ∑ i : Fin d, gradL y i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i :=
      funext fun y ↦ (hL₁ y).fderiv
    have hL₂ : HasFDerivAt
        (fun y : Fin d → ℝ ↦ ∑ i : Fin d, gradL y i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
        (∑ i : Fin d, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)).comp (hessL i)) x :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)).hasFDerivAt).comp x
          (hhess_fd i)
    rw [P.lagrangianSecondDeriv_apply, hL₁_eq, hL₂.fderiv]
    simpa only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, _root_.one_apply_eq_self, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul] using
      hpd p ((P.mem_activeKernel_iff.mp hp).1) hp_ne
  exact P.isStrictLocalMinOn_of_ssosc hf_cd hEq_cd isEmptyElim hkkt
    ((P.hasStrictComplementarity_iff x isEmptyElim).mpr isEmptyElim) hssosc

/-! ### Constrained second-order optimality on the unit sphere -/

/-- First- and second-order necessary optimality conditions on the unit sphere: any local
maximizer `v` of `S.homogForm` on `CubicTensor.l2UnitSphere d` for a symmetric tensor `S` of
order `m ≥ 2` is a Z-eigenvector with eigenvalue `S.homogForm v` whose `sphereHessian` is
nonpositive on the tangent hyperplane `{w | v ⬝ᵥ w = 0}`. -/
theorem isZEigenpair_and_sphereHessian_nonpos_of_isLocalMaxOn {m d : ℕ} (hm : 2 ≤ m)
    {S : CubicTensor m d ℝ} (hS : S.IsSymmetric) {v : Fin d → ℝ}
    (hv : v ∈ CubicTensor.l2UnitSphere d)
    (hmax : IsLocalMaxOn S.homogForm (CubicTensor.l2UnitSphere d) v) :
    S.IsZEigenpair (S.homogForm v) v ∧
      ∀ w : Fin d → ℝ, v ⬝ᵥ w = 0 → w ⬝ᵥ (sphereHessian S (S.homogForm v) v *ᵥ w) ≤ 0 := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hv1 : v ⬝ᵥ v = 1 := CubicTensor.mem_l2UnitSphere_iff.mp hv
  have hunit (u : Fin d → ℝ) (hu1 : u ⬝ᵥ u = 1) (hvu : v ⬝ᵥ u = 0) :
      S.vecContract v ⬝ᵥ u = 0 ∧
        u ⬝ᵥ (sphereHessian S (S.homogForm v) v *ᵥ u) ≤ 0 := by
    let g : ℝ → ℝ := S.homogForm ∘ circleArc v u
    let g₁ : ℝ → ℝ := fun t ↦
      (m : ℝ) * (S.vecContract (circleArc v u t) ⬝ᵥ circleArcDeriv v u t)
    have hmem (t : ℝ) : circleArc v u t ∈ CubicTensor.l2UnitSphere d :=
      CubicTensor.mem_l2UnitSphere_iff.mpr (circleArc_dotProduct_self hv1 hu1 hvu t)
    have hg_max : IsLocalMax g 0 := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
      have hmax' : ∀ᶠ y in 𝓝 (circleArc v u 0),
          y ∈ CubicTensor.l2UnitSphere d → S.homogForm y ≤ S.homogForm v := by
        rwa [circleArc_zero]
      filter_upwards [(continuous_circleArc v u).continuousAt.preimage_mem_nhds hmax'] with t ht
      simpa [g, circleArc_zero] using ht (hmem t)
    have hg_deriv (t : ℝ) : HasDerivAt g (g₁ t) t :=
      ((hS.hasFDerivAt_homogForm hm1 (circleArc v u t)).comp_hasDerivAt t
        (hasDerivAt_circleArc v u t)).congr_deriv (by simp [g₁])
    have hg₁0 : g₁ 0 = 0 := hg_max.hasDerivAt_eq_zero (hg_deriv 0)
    have hfirst : S.vecContract v ⬝ᵥ u = 0 := by
      have h0 : (m : ℝ) * (S.vecContract v ⬝ᵥ u) = 0 := by
        simpa [g₁, circleArc_zero, circleArcDeriv_zero] using hg₁0
      exact (mul_eq_zero.mp h0).resolve_left hm_pos.ne'
    have hvec_coord (i : Fin d) : HasDerivAt (fun t ↦ S.vecContract (circleArc v u t) i)
        (((m : ℝ) - 1) * (S.matContract v *ᵥ u) i) 0 := by
      have hvc : HasFDerivAt (fun y : Fin d → ℝ ↦ S.vecContract y i)
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin d ↦ ℝ) i).comp (S.vecContractFDeriv v)) (circleArc v u 0) := by
        rw [circleArc_zero]
        exact (hasFDerivAt_coord i (S.vecContract v)).comp v (hS.hasFDerivAt_vecContract hm v)
      exact (hvc.comp_hasDerivAt (0 : ℝ) (hasDerivAt_circleArc v u 0)).congr_deriv
        (by simp [circleArcDeriv_zero])
    have hg₁_deriv : HasDerivAt g₁ ((m : ℝ) * ∑ i : Fin d,
        (((m : ℝ) - 1) * (S.matContract v *ᵥ u) i * u i + S.vecContract v i * (-v i))) 0 := by
      have hsum : HasDerivAt
          (fun t ↦ ∑ i : Fin d, S.vecContract (circleArc v u t) i * circleArcDeriv v u t i)
          (∑ i : Fin d, (((m : ℝ) - 1) * (S.matContract v *ᵥ u) i * u i +
            S.vecContract v i * (-v i))) 0 :=
        HasDerivAt.fun_sum fun i _ ↦
          ((hvec_coord i).mul (hasDerivAt_circleArcDeriv_zero v u i)).congr_deriv
            (by simp [circleArc_zero, circleArcDeriv_zero])
      exact hsum.const_mul (m : ℝ)
    have hle0 := second_deriv_nonpos_of_isLocalMax_zero hg_max hg_deriv hg₁0 hg₁_deriv
    have hquad_eq : (∑ i : Fin d,
        (((m : ℝ) - 1) * (S.matContract v *ᵥ u) i * u i + S.vecContract v i * (-v i))) =
        u ⬝ᵥ (sphereHessian S (S.homogForm v) v *ᵥ u) := by
      have hvv : ∑ i : Fin d, S.vecContract v i * v i = S.homogForm v := by
        change S.vecContract v ⬝ᵥ v = S.homogForm v
        rw [dotProduct_comm, CubicTensor.dotProduct_vecContract hm0]
      rw [sphereHessian_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      calc ∑ i : Fin d,
            (((m : ℝ) - 1) * (S.matContract v *ᵥ u) i * u i + S.vecContract v i * (-v i))
        _ = (∑ i : Fin d, ((m : ℝ) - 1) * (u i * (S.matContract v *ᵥ u) i)) -
              ∑ i : Fin d, S.vecContract v i * v i := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ((m : ℝ) - 1) * (u ⬝ᵥ (S.matContract v *ᵥ u)) - S.homogForm v * (u ⬝ᵥ u) := by
            rw [← Finset.mul_sum, hvv, hu1, mul_one]; rfl
    rw [hquad_eq] at hle0
    exact ⟨hfirst, nonpos_of_mul_nonpos_right hle0 hm_pos⟩
  have horth_all (w : Fin d → ℝ) (hvw : v ⬝ᵥ w = 0) :
      S.vecContract v ⬝ᵥ w = 0 ∧
        w ⬝ᵥ (sphereHessian S (S.homogForm v) v *ᵥ w) ≤ 0 := by
    by_cases hw : w = 0
    · subst hw; simp
    · obtain ⟨r, _, hu1, hw_eq⟩ := unit_smul_of_ne_zero hw
      obtain ⟨h1, h2⟩ := hunit (r⁻¹ • w) hu1 (by simp [dotProduct_smul, hvw])
      refine ⟨by rw [hw_eq, dotProduct_smul, h1, smul_zero], ?_⟩
      rw [hw_eq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [sq_nonneg r]
  refine ⟨(CubicTensor.isZEigenpair_iff S (S.homogForm v) v).mpr ⟨hv1, ?_⟩,
    fun w hvw ↦ (horth_all w hvw).2⟩
  ext i
  let z : Fin d → ℝ := Pi.single i 1 - (v ⬝ᵥ Pi.single i 1) • v
  have hz0 := (horth_all z (by simp [z, dotProduct_sub, dotProduct_smul, hv1])).1
  have hvv : S.vecContract v ⬝ᵥ v = S.homogForm v := by
    rw [dotProduct_comm, CubicTensor.dotProduct_vecContract hm0]
  simp only [z, dotProduct_sub, dotProduct_single, mul_one, dotProduct_smul, smul_eq_mul,
    hvv, Pi.smul_apply] at hz0 ⊢
  linarith

private lemma orthProjComplVec_mulVec {d : ℕ} (v z : Fin d → ℝ) :
    orthProjComplVec v *ᵥ z = z - (v ⬝ᵥ z) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, orthProjComplVec_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * z j = z i := by
    simp [Matrix.one_apply]
  have h2 : ∑ j : Fin d, v i * v j * z j = (∑ j : Fin d, v j * z j) * v i := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]

/-- The projected sphere Hessian `projectedSphereHessian S lam v` is negative semidefinite on all
of `ℝ^d` if and only if `sphereHessian S lam v` is nonpositive on `{w | v ⬝ᵥ w = 0}`. -/
theorem projectedSphereHessian_nonpos_iff {m d : ℕ} {S : CubicTensor m d ℝ} {lam : ℝ}
    {v : Fin d → ℝ} (hv : v ∈ CubicTensor.l2UnitSphere d) :
    (∀ z : Fin d → ℝ, z ⬝ᵥ (projectedSphereHessian S lam v *ᵥ z) ≤ 0) ↔
      (∀ w : Fin d → ℝ, v ⬝ᵥ w = 0 → w ⬝ᵥ (sphereHessian S lam v *ᵥ w) ≤ 0) := by
  have hv1 : v ⬝ᵥ v = 1 := CubicTensor.mem_l2UnitSphere_iff.mp hv
  have hquad (z : Fin d → ℝ) : z ⬝ᵥ (projectedSphereHessian S lam v *ᵥ z) =
      (orthProjComplVec v *ᵥ z) ⬝ᵥ (sphereHessian S lam v *ᵥ (orthProjComplVec v *ᵥ z)) := by
    rw [projectedSphereHessian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_orthProjComplVec v).eq,
      Matrix.mulVec_mulVec]
  refine ⟨fun h w hvw ↦ ?_, fun h z ↦ ?_⟩
  · have hw := h w
    rwa [hquad, orthProjComplVec_mulVec, hvw, zero_smul, sub_zero] at hw
  · rw [hquad]; refine h _ ?_
    rw [orthProjComplVec_mulVec, dotProduct_sub, dotProduct_smul, hv1, smul_eq_mul, mul_one,
      sub_self]

/-- QR-reduced sphere Hessian equivalence (semidefinite form): if the columns of `Q₂` span the
tangent hyperplane `{w | v ⬝ᵥ w = 0}`, then `Q₂ᵀ * sphereHessian S lam v * Q₂` is negative
semidefinite if and only if `sphereHessian S lam v` is nonpositive on `{w | v ⬝ᵥ w = 0}`. -/
theorem reducedSphereHessian_nonpos_iff {m d k : ℕ} (S : CubicTensor m d ℝ) (lam : ℝ)
    (v : Fin d → ℝ) {Q₂ : Matrix (Fin d) (Fin k) ℝ}
    (hQ_orth : ∀ u : Fin k → ℝ, v ⬝ᵥ (Q₂ *ᵥ u) = 0)
    (hQ_surj : ∀ w : Fin d → ℝ, v ⬝ᵥ w = 0 → ∃ u : Fin k → ℝ, Q₂ *ᵥ u = w) :
    (∀ u : Fin k → ℝ, u ⬝ᵥ ((Q₂ᵀ * sphereHessian S lam v * Q₂) *ᵥ u) ≤ 0) ↔
      (∀ w : Fin d → ℝ, v ⬝ᵥ w = 0 → w ⬝ᵥ (sphereHessian S lam v *ᵥ w) ≤ 0) := by
  have hquad (u : Fin k → ℝ) : u ⬝ᵥ ((Q₂ᵀ * sphereHessian S lam v * Q₂) *ᵥ u) =
      (Q₂ *ᵥ u) ⬝ᵥ (sphereHessian S lam v *ᵥ (Q₂ *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  refine ⟨fun h w hvw ↦ ?_, fun h u ↦ (hquad u).trans_le (h (Q₂ *ᵥ u) (hQ_orth u))⟩
  obtain ⟨u, rfl⟩ := hQ_surj w hvw
  exact (hquad u) ▸ h u

/-- QR-reduced sphere Hessian equivalence (strictly definite form): if `Q₂` has orthonormal
columns spanning `{w | v ⬝ᵥ w = 0}`, then `Q₂ᵀ * sphereHessian S lam v * Q₂` is negative
definite if and only if `sphereHessian S lam v` is strictly negative on nonzero vectors in
`{w | v ⬝ᵥ w = 0}`. -/
theorem reducedSphereHessian_neg_iff {m d k : ℕ} (S : CubicTensor m d ℝ) (lam : ℝ)
    (v : Fin d → ℝ) {Q₂ : Matrix (Fin d) (Fin k) ℝ}
    (hQ_iso : Q₂ᵀ * Q₂ = 1) (hQ_orth : ∀ u : Fin k → ℝ, v ⬝ᵥ (Q₂ *ᵥ u) = 0)
    (hQ_surj : ∀ w : Fin d → ℝ, v ⬝ᵥ w = 0 → ∃ u : Fin k → ℝ, Q₂ *ᵥ u = w) :
    (∀ u : Fin k → ℝ, u ≠ 0 → u ⬝ᵥ ((Q₂ᵀ * sphereHessian S lam v * Q₂) *ᵥ u) < 0) ↔
      (∀ w : Fin d → ℝ, v ⬝ᵥ w = 0 → w ≠ 0 → w ⬝ᵥ (sphereHessian S lam v *ᵥ w) < 0) := by
  have hquad (u : Fin k → ℝ) : u ⬝ᵥ ((Q₂ᵀ * sphereHessian S lam v * Q₂) *ᵥ u) =
      (Q₂ *ᵥ u) ⬝ᵥ (sphereHessian S lam v *ᵥ (Q₂ *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  constructor
  · intro h w hvw hw_ne
    obtain ⟨u, rfl⟩ := hQ_surj w hvw
    exact (hquad u) ▸ h u (fun hu0 ↦ hw_ne (by simp [hu0]))
  · intro h u hu_ne
    rw [hquad]
    refine h (Q₂ *ᵥ u) (hQ_orth u) fun hQu ↦ hu_ne ?_
    calc u = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (Q₂ᵀ * Q₂) *ᵥ u := by rw [hQ_iso]
      _ = Q₂ᵀ *ᵥ (Q₂ *ᵥ u) := (Matrix.mulVec_mulVec u Q₂ᵀ Q₂).symm
      _ = 0 := by rw [hQu, Matrix.mulVec_zero]

/-- Second-order sufficient optimality condition on the unit sphere: if `(lam, v)` is a
Z-eigenpair of a symmetric tensor `S` of order `m ≥ 2` and `sphereHessian S lam v` is strictly
negative on all nonzero vectors in `{w | v ⬝ᵥ w = 0}`, then `v` is a strict local maximizer of
`S.homogForm` on `CubicTensor.l2UnitSphere d`. -/
theorem isStrictLocalMaxOn_of_sphereHessian_neg {m d : ℕ} (hm : 2 ≤ m)
    {S : CubicTensor m d ℝ} (hS : S.IsSymmetric) {lam : ℝ} {v : Fin d → ℝ}
    (hpair : S.IsZEigenpair lam v)
    (hneg : ∀ w : Fin d → ℝ, v ⬝ᵥ w = 0 → w ≠ 0 →
      w ⬝ᵥ (sphereHessian S lam v *ᵥ w) < 0) :
    IsStrictLocalMaxOn S.homogForm (CubicTensor.l2UnitSphere d) v := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨hv1, hvec⟩ := (CubicTensor.isZEigenpair_iff S lam v).mp hpair
  rw [isStrictLocalMaxOn_iff_isStrictLocalMinOn_neg]
  refine isStrictLocalMinOn_eqCon_of_hessian
    (eqCon := fun _ : Unit ↦ fun y ↦ y ⬝ᵥ y - 1)
    (μ := fun _ ↦ -((m : ℝ) / 2) * lam)
    (gradL := fun y i ↦ -((m : ℝ) * S.vecContract y i) + (m : ℝ) * lam * y i)
    (hessL := fun i ↦ -((m : ℝ) • ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d ↦ ℝ) i).comp (S.vecContractFDeriv v))) +
      ((m : ℝ) * lam) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
    (fun y ↦ by simp [CubicTensor.mem_l2UnitSphere_iff, sub_eq_zero])
    (CubicTensor.mem_l2UnitSphere_iff.mpr hv1)
    (((CubicTensor.contDiff_homogForm S).neg.of_le le_top).contDiffAt)
    (fun _ ↦ by
      have hsum : ContDiff ℝ 2 (fun y : Fin d → ℝ ↦ (∑ j : Fin d, y j ^ 2) - 1) :=
        (ContDiff.sum fun j _ ↦ (contDiff_coord j).pow 2).sub contDiff_const
      simpa [dot_self_eq_sum_sq] using hsum.contDiffAt)
    (fun y ↦ ?_) (fun i ↦ by rw [hvec]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun i ↦ ?_) (fun p hp hp_ne ↦ ?_)
  · have hl := ((hS.hasFDerivAt_homogForm hm1 y).neg).sub
      (((hasFDerivAt_dot_self y).sub_const 1).const_mul (-((m : ℝ) / 2) * lam))
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine hl.congr_fderiv ?_; ext p
    simp only [_root_.sub_apply, _root_.neg_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, CubicTensor.homogFormFDeriv_apply, dotProduct, smul_eq_mul,
      Finset.mul_sum]
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · have hvc := (hasFDerivAt_coord i (S.vecContract v)).comp v (hS.hasFDerivAt_vecContract hm v)
    exact ((hvc.const_mul (m : ℝ)).neg).add ((hasFDerivAt_coord i v).const_mul ((m : ℝ) * lam))
  · have hp0 := hp ()
    rw [((hasFDerivAt_dot_self v).sub_const 1).fderiv] at hp0
    simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul] at hp0
    have hvp : v ⬝ᵥ p = 0 := by
      have hdot : 2 * (v ⬝ᵥ p) = 0 := by simpa [dotProduct] using hp0
      linarith
    have heval : (∑ i : Fin d, (-((m : ℝ) • ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d ↦ ℝ) i).comp (S.vecContractFDeriv v))) +
        ((m : ℝ) * lam) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) p * p i) =
        -(m : ℝ) * (p ⬝ᵥ (sphereHessian S lam v *ᵥ p)) := by
      rw [sphereHessian_def]
      simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        CubicTensor.vecContractFDeriv_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heval]; nlinarith [hneg p hvp hp_ne]

/-! ### Constrained second-order optimality and saddle criteria for the reformulated model -/

private lemma circleArc_mem_reformulatedFeasibleSet {n : ℕ} {u w : Fin n → ℝ}
    (hu : u ∈ reformulatedFeasibleSet n) (hw1 : w ⬝ᵥ w = 1) (hw_u : u ⬝ᵥ w = 0)
    (hw_one : onesVec n ⬝ᵥ w = 0) (t : ℝ) :
    circleArc u w t ∈ reformulatedFeasibleSet n := by
  obtain ⟨hu1, hu_one⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  have hw_one' : w ⬝ᵥ onesVec n = 0 := by rwa [dotProduct_comm]
  exact mem_reformulatedFeasibleSet_iff.mpr
    ⟨circleArc_dotProduct_self hu1 hw1 hw_u t,
      by simp [circleArc, add_dotProduct, smul_dotProduct, hu_one, hw_one']⟩

private lemma alpha_eq_of_isReformulatedKKT {m n : ℕ} (hm : 1 ≤ m) {u : Fin n → ℝ} {α β : ℝ}
    (hkkt : IsReformulatedKKT m u α β) : reformulatedObj m u = α := by
  obtain ⟨hu, hstat⟩ := (isReformulatedKKT_iff m u α β).mp hkkt
  obtain ⟨hu1, hu_one⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  have hsum : ∑ i : Fin n, u i * (u i ^ (m - 1) - α * u i - β) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hstat i, mul_zero]
  have hexp : (∑ i : Fin n, u i * (u i ^ (m - 1) - α * u i - β)) =
      reformulatedObj m u - α * (u ⬝ᵥ u) - β * (u ⬝ᵥ onesVec n) := by
    rw [reformulatedObj_apply]
    simp only [dotProduct, onesVec_apply, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp : u i * u i ^ (m - 1) = u i ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
    linear_combination hp
  rw [hexp, hu1, hu_one, mul_one, mul_zero, sub_zero] at hsum
  exact sub_eq_zero.mp hsum

private lemma reformulated_localMax_aux {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hmax : IsLocalMaxOn (fun y ↦ s * reformulatedObj m y) (reformulatedFeasibleSet n) u) :
    IsReformulatedKKT m u (reformulatedObj m u) ((1 / (n : ℝ)) * ∑ i : Fin n, u i ^ (m - 1)) ∧
      ∀ w : Fin n → ℝ, u ⬝ᵥ w = 0 → onesVec n ⬝ᵥ w = 0 →
        s * (w ⬝ᵥ (reformulatedHessian m (reformulatedObj m u) u *ᵥ w)) ≤ 0 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have hsub : m - 1 - 1 = m - 2 := by omega
  have hunit (w : Fin n → ℝ) (hw1 : w ⬝ᵥ w = 1) (hw_u : u ⬝ᵥ w = 0)
      (hw_one : onesVec n ⬝ᵥ w = 0) :
      (fun i ↦ u i ^ (m - 1)) ⬝ᵥ w = 0 ∧
        s * (w ⬝ᵥ (reformulatedHessian m (reformulatedObj m u) u *ᵥ w)) ≤ 0 := by
    let g : ℝ → ℝ := fun t ↦ s * reformulatedObj m (circleArc u w t)
    let g₁ : ℝ → ℝ := fun t ↦
      s * ((m : ℝ) * ∑ i : Fin n, (circleArc u w t i) ^ (m - 1) * circleArcDeriv u w t i)
    have hg_max : IsLocalMax g 0 := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
      have hmax' : ∀ᶠ y in 𝓝 (circleArc u w 0), y ∈ reformulatedFeasibleSet n →
          s * reformulatedObj m y ≤ s * reformulatedObj m u := by rwa [circleArc_zero]
      filter_upwards [(continuous_circleArc u w).continuousAt.preimage_mem_nhds hmax'] with t ht
      simpa [g, circleArc_zero] using
        ht (circleArc_mem_reformulatedFeasibleSet hu hw1 hw_u hw_one t)
    have hg_deriv (t : ℝ) : HasDerivAt g (g₁ t) t := by
      have hsum : HasDerivAt (fun r ↦ ∑ i : Fin n, (circleArc u w r i) ^ m)
          (∑ i : Fin n, (m : ℝ) * (circleArc u w t i) ^ (m - 1) * circleArcDeriv u w t i) t :=
        HasDerivAt.fun_sum fun i _ ↦
          ((hasDerivAt_circleArc_coord u w t i).pow m).congr_deriv (by ring)
      have hobj : g = fun r ↦ s * ∑ i : Fin n, (circleArc u w r i) ^ m :=
        funext fun r ↦ by dsimp only [g]; rw [reformulatedObj_apply]
      rw [hobj]
      exact (hsum.const_mul s).congr_deriv (by simp [g₁, Finset.mul_sum, mul_assoc])
    have hg₁0 : g₁ 0 = 0 := hg_max.hasDerivAt_eq_zero (hg_deriv 0)
    have hfirst : (fun i ↦ u i ^ (m - 1)) ⬝ᵥ w = 0 := by
      have h0 : (s * (m : ℝ)) * ((fun i ↦ u i ^ (m - 1)) ⬝ᵥ w) = 0 := by
        simpa [g₁, circleArc_zero, circleArcDeriv_zero, dotProduct, mul_assoc] using hg₁0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hs_ne hm_pos.ne')
    have hg₂ : HasDerivAt g₁
        ((m : ℝ) * (s * (w ⬝ᵥ (reformulatedHessian m (reformulatedObj m u) u *ᵥ w)))) 0 := by
      have hsum : HasDerivAt
          (fun t ↦ ∑ i : Fin n, (circleArc u w t i) ^ (m - 1) * circleArcDeriv u w t i)
          (∑ i : Fin n,
            (((m : ℝ) - 1) * u i ^ (m - 2) * w i * w i + u i ^ (m - 1) * (-u i))) 0 := by
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        have hpow : HasDerivAt (fun t ↦ (circleArc u w t i) ^ (m - 1))
            (((m : ℝ) - 1) * u i ^ (m - 2) * w i) 0 :=
          ((hasDerivAt_circleArc_coord u w 0 i).pow (m - 1)).congr_deriv
            (by simp [circleArc_zero, circleArcDeriv_zero, hcast, hsub, mul_assoc])
        exact (hpow.mul (hasDerivAt_circleArcDeriv_zero u w i)).congr_deriv
          (by simp [circleArc_zero, circleArcDeriv_zero])
      have hum : ∑ i : Fin n, u i ^ (m - 1) * u i = reformulatedObj m u := by
        rw [reformulatedObj_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_succ, Nat.sub_add_cancel hm1]
      have hquad : (∑ i : Fin n,
          (((m : ℝ) - 1) * u i ^ (m - 2) * w i * w i + u i ^ (m - 1) * (-u i))) =
          w ⬝ᵥ (reformulatedHessian m (reformulatedObj m u) u *ᵥ w) := by
        rw [reformulatedHessian_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, ← hum, hw1, mul_one]
        simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact ((hsum.const_mul (m : ℝ)).const_mul s).congr_deriv (by rw [hquad]; ring)
    have hle0 := second_deriv_nonpos_of_isLocalMax_zero hg_max hg_deriv hg₁0 hg₂
    exact ⟨hfirst, nonpos_of_mul_nonpos_right hle0 hm_pos⟩
  have horth_all (w : Fin n → ℝ) (hw_u : u ⬝ᵥ w = 0) (hw_one : onesVec n ⬝ᵥ w = 0) :
      (fun i ↦ u i ^ (m - 1)) ⬝ᵥ w = 0 ∧
        s * (w ⬝ᵥ (reformulatedHessian m (reformulatedObj m u) u *ᵥ w)) ≤ 0 := by
    by_cases hw : w = 0
    · subst hw; simp
    · obtain ⟨r, _, hw0_1, hw_eq⟩ := unit_smul_of_ne_zero hw
      obtain ⟨h1, h2⟩ := hunit (r⁻¹ • w) hw0_1
        (by simp [dotProduct_smul, hw_u]) (by simp [dotProduct_smul, hw_one])
      refine ⟨by rw [hw_eq, dotProduct_smul, h1, smul_zero], ?_⟩
      rw [hw_eq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [sq_nonneg r]
  refine ⟨?_, fun w huw how ↦ (horth_all w huw how).2⟩
  obtain ⟨hu1, hu_one⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let α : ℝ := reformulatedObj m u
  let β : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, u i ^ (m - 1)
  let r : Fin n → ℝ := fun i ↦ u i ^ (m - 1) - α * u i - β
  have hur : u ⬝ᵥ r = 0 := by
    have hexp : u ⬝ᵥ r = reformulatedObj m u - α * (u ⬝ᵥ u) - β * (u ⬝ᵥ onesVec n) := by
      rw [reformulatedObj_apply]
      simp only [r, dotProduct, onesVec_apply, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : u i * u i ^ (m - 1) = u i ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm1]
      linear_combination hp
    rw [hexp, hu1, hu_one]; simp [α]
  have honer : onesVec n ⬝ᵥ r = 0 := by
    have hu_one' : onesVec n ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
    have hexp : onesVec n ⬝ᵥ r =
        (∑ i : Fin n, u i ^ (m - 1)) - α * (onesVec n ⬝ᵥ u) - (n : ℝ) * β := by
      simp only [r, dotProduct, onesVec_apply, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hu_one', mul_zero, sub_zero]; simp only [β]; field_simp [hn_ne]; ring
  have hpr := (horth_all r hur honer).1
  have hrr : r ⬝ᵥ r = 0 := by
    have hexp : r ⬝ᵥ r =
        (fun i ↦ u i ^ (m - 1)) ⬝ᵥ r - α * (u ⬝ᵥ r) - β * (onesVec n ⬝ᵥ r) := by
      simp only [r, dotProduct, onesVec_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, hpr, hur, honer]; ring
  rw [isReformulatedKKT_iff]
  refine ⟨hu, fun i ↦ ?_⟩
  have hsq : ∑ j : Fin n, r j ^ 2 = 0 := by rwa [← dot_self_eq_sum_sq]
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (r j))).mp hsq i (Finset.mem_univ i))

/-- First- and second-order necessary optimality conditions for local maximizers of the
reformulated separable objective `reformulatedObj m` on `reformulatedFeasibleSet n`. -/
theorem isReformulatedKKT_and_hessian_nonpos_of_isLocalMaxOn {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n)
    (hmax : IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u) :
    IsReformulatedKKT m u (reformulatedObj m u) ((1 / (n : ℝ)) * ∑ i : Fin n, u i ^ (m - 1)) ∧
      ∀ w : Fin n → ℝ, u ⬝ᵥ w = 0 → onesVec n ⬝ᵥ w = 0 →
        w ⬝ᵥ (reformulatedHessian m (reformulatedObj m u) u *ᵥ w) ≤ 0 := by
  have hmax1 : IsLocalMaxOn (fun y ↦ (1 : ℝ) * reformulatedObj m y)
      (reformulatedFeasibleSet n) u := by
    rwa [show (fun y ↦ (1 : ℝ) * reformulatedObj m y) = reformulatedObj m from
      funext fun y ↦ one_mul _]
  obtain ⟨hkkt, hle⟩ := reformulated_localMax_aux hm hn hu (Or.inl rfl) hmax1
  exact ⟨hkkt, fun w huw how ↦ by linarith [hle w huw how]⟩

/-- First- and second-order necessary optimality conditions for local minimizers of the
reformulated separable objective `reformulatedObj m` on `reformulatedFeasibleSet n`. -/
theorem isReformulatedKKT_and_hessian_nonneg_of_isLocalMinOn {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n)
    (hmin : IsLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n) u) :
    IsReformulatedKKT m u (reformulatedObj m u) ((1 / (n : ℝ)) * ∑ i : Fin n, u i ^ (m - 1)) ∧
      ∀ w : Fin n → ℝ, u ⬝ᵥ w = 0 → onesVec n ⬝ᵥ w = 0 →
        0 ≤ w ⬝ᵥ (reformulatedHessian m (reformulatedObj m u) u *ᵥ w) := by
  have hmax : IsLocalMaxOn (fun y ↦ (-1 : ℝ) * reformulatedObj m y)
      (reformulatedFeasibleSet n) u := by
    rw [show (fun y ↦ (-1 : ℝ) * reformulatedObj m y) = fun y ↦ -reformulatedObj m y from
      funext fun y ↦ neg_one_mul _]
    exact hmin.neg
  obtain ⟨hkkt, hle⟩ := reformulated_localMax_aux hm hn hu (Or.inr rfl) hmax
  exact ⟨hkkt, fun w huw how ↦ by linarith [hle w huw how]⟩

private lemma isSymm_orthProjComplA {n : ℕ} (u : Fin n → ℝ) : (orthProjComplA u).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, orthProjComplA_def]
  by_cases hij : i = j <;> simp [hij, eq_comm, Matrix.vecMulVec_apply, mul_comm]

private lemma orthProjComplA_mulVec {n : ℕ} (u z : Fin n → ℝ) :
    orthProjComplA u *ᵥ z =
      z - (u ⬝ᵥ z) • u - ((1 / (n : ℝ)) * (onesVec n ⬝ᵥ z)) • onesVec n := by
  ext i
  rw [orthProjComplA_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  have hvec : (Matrix.vecMulVec u u *ᵥ z) i = (u ⬝ᵥ z) * u i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hall : (Matrix.allOnesMatrix (Fin n) (Fin n) *ᵥ z) i = onesVec n ⬝ᵥ z := by
    simp [Matrix.mulVec, dotProduct]
  simp [hvec, hall]

/-- The projected Hessian `reformulatedProjHessian m α u` is negative semidefinite on `ℝ^n` if
and only if `reformulatedHessian m α u` is nonpositive on the two-constraint tangent subspace
`{w | u ⬝ᵥ w = 0 ∧ onesVec n ⬝ᵥ w = 0}`. -/
theorem reformulatedProjHessian_nonpos_iff {m n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n) :
    (∀ z : Fin n → ℝ, z ⬝ᵥ (reformulatedProjHessian m α u *ᵥ z) ≤ 0) ↔
      (∀ w : Fin n → ℝ, u ⬝ᵥ w = 0 → onesVec n ⬝ᵥ w = 0 →
        w ⬝ᵥ (reformulatedHessian m α u *ᵥ w) ≤ 0) := by
  obtain ⟨hu1, hu_one⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  have hu_one' : onesVec n ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hquad (z : Fin n → ℝ) : z ⬝ᵥ (reformulatedProjHessian m α u *ᵥ z) =
      (orthProjComplA u *ᵥ z) ⬝ᵥ (reformulatedHessian m α u *ᵥ (orthProjComplA u *ᵥ z)) := by
    rw [reformulatedProjHessian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_orthProjComplA u).eq,
      Matrix.mulVec_mulVec]
  refine ⟨fun h w hwu hw_one ↦ ?_, fun h z ↦ ?_⟩
  · have hw := h w
    rwa [hquad, orthProjComplA_mulVec, hwu, hw_one, zero_smul, mul_zero, zero_smul, sub_zero,
      sub_zero] at hw
  · rw [hquad]
    apply h
    · rw [orthProjComplA_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, hu1, hu_one]; simp
    · rw [orthProjComplA_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, hu_one', dotProduct_onesVec_self]
      simp only [smul_eq_mul, mul_zero, sub_zero]; field_simp [hn_ne]; ring

private lemma strictLocalMinOn_reformulated_aux {m n : ℕ} (hm : 2 ≤ m)
    {u : Fin n → ℝ} {α β : ℝ} (s : ℝ) (hkkt : IsReformulatedKKT m u α β)
    (hpos : ∀ w : Fin n → ℝ, u ⬝ᵥ w = 0 → onesVec n ⬝ᵥ w = 0 → w ≠ 0 →
      0 < s * (w ⬝ᵥ (reformulatedHessian m α u *ᵥ w))) :
    Optimization.IsStrictLocalMinOn (fun y ↦ s * reformulatedObj m y)
      (reformulatedFeasibleSet n) u := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨hu, hstat⟩ := (isReformulatedKKT_iff m u α β).mp hkkt
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have hsub : m - 1 - 1 = m - 2 := by omega
  refine isStrictLocalMinOn_eqCon_of_hessian
    (eqCon := fun j : Fin 2 ↦ fun y ↦ if j = 0 then y ⬝ᵥ y - 1 else y ⬝ᵥ onesVec n)
    (μ := fun j ↦ if j = 0 then s * (((m : ℝ) / 2) * α) else s * ((m : ℝ) * β))
    (gradL := fun y i ↦ s * (m : ℝ) * (y i ^ (m - 1) - α * y i - β))
    (hessL := fun i ↦ (s * (m : ℝ) * (((m : ℝ) - 1) * u i ^ (m - 2) - α)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
    (fun y ↦ ?_) hu ?_ (fun j ↦ ?_) (fun y ↦ ?_) (fun i ↦ by simp [hstat]) (fun i ↦ ?_)
    (fun p hp hp_ne ↦ ?_)
  · rw [mem_reformulatedFeasibleSet_iff]
    refine ⟨fun ⟨hy1, hy2⟩ j ↦ by fin_cases j <;> simp [hy1, hy2], fun heq ↦ ?_⟩
    have h0 := heq 0; have h1 := heq 1
    simp only [↓reduceIte, Fin.one_eq_zero_iff] at h0 h1
    exact ⟨sub_eq_zero.mp h0, h1⟩
  · have hsum : ContDiff ℝ 2 (fun y : Fin n → ℝ ↦ s * ∑ i : Fin n, y i ^ m) :=
      contDiff_const.mul (ContDiff.sum fun i _ ↦ (contDiff_coord i).pow m)
    rw [show (fun y : Fin n → ℝ ↦ s * ∑ i : Fin n, y i ^ m) = fun y ↦ s * reformulatedObj m y from
      funext fun y ↦ by rw [reformulatedObj_apply]] at hsum
    exact hsum.contDiffAt
  · fin_cases j
    · have hsum : ContDiff ℝ 2 (fun y : Fin n → ℝ ↦ (∑ i : Fin n, y i ^ 2) - 1) :=
        (ContDiff.sum fun i _ ↦ (contDiff_coord i).pow 2).sub contDiff_const
      simpa [dot_self_eq_sum_sq] using hsum.contDiffAt
    · have hsum : ContDiff ℝ 2 (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i * 1) :=
        ContDiff.sum fun i _ ↦ (contDiff_coord i).mul contDiff_const
      simpa [dotProduct] using hsum.contDiffAt
  · have hpow := (HasFDerivAt.fun_sum (u := Finset.univ)
      fun i _ ↦ (hasFDerivAt_coord i y).pow m).const_mul s
    have heq0 := (hasFDerivAt_dot_self y).sub_const 1
    have heq1 : HasFDerivAt (fun z : Fin n → ℝ ↦ z ⬝ᵥ onesVec n)
        (∑ i : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) y := by
      have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hasFDerivAt_coord i y
      rwa [show (fun z : Fin n → ℝ ↦ ∑ i : Fin n, z i) = fun z ↦ z ⬝ᵥ onesVec n from
        funext fun z ↦ by simp [dotProduct]] at h1
    have hl := (hpow.sub (heq0.const_mul (s * (((m : ℝ) / 2) * α)))).sub
      (heq1.const_mul (s * ((m : ℝ) * β)))
    have hfn : (fun z : Fin n → ℝ ↦ s * reformulatedObj m z -
        ∑ j : Fin 2, (if j = 0 then s * (((m : ℝ) / 2) * α) else s * ((m : ℝ) * β)) *
          (if j = 0 then z ⬝ᵥ z - 1 else z ⬝ᵥ onesVec n)) =
        fun z ↦ s * (∑ i : Fin n, z i ^ m) - s * (((m : ℝ) / 2) * α) * (z ⬝ᵥ z - 1) -
          s * ((m : ℝ) * β) * (z ⬝ᵥ onesVec n) := by
      ext z; rw [Fin.sum_univ_two, reformulatedObj_apply]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; ring
    rw [hfn]
    refine hl.congr_fderiv ?_; ext p
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, nsmul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · have hp1 : HasFDerivAt (fun y : Fin n → ℝ ↦ s * (m : ℝ) * (y i ^ (m - 1) - α * y i - β))
        ((s * (m : ℝ)) • ((((m - 1) • u i ^ (m - 1 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i -
            α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i))) u :=
      ((((hasFDerivAt_coord i u).pow (m - 1)).sub
        ((hasFDerivAt_coord i u).const_mul α)).sub_const β).const_mul (s * (m : ℝ))
    refine hp1.congr_fderiv ?_; ext q
    simp only [_root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.proj_apply, nsmul_eq_mul,
      smul_eq_mul, hcast, hsub]
    ring
  · have hp0 := hp 0; have hp1 := hp 1
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hp0 hp1
    rw [((hasFDerivAt_dot_self u).sub_const 1).fderiv] at hp0
    simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul] at hp0
    have hup : u ⬝ᵥ p = 0 := by
      have hdot : 2 * (u ⬝ᵥ p) = 0 := by simpa [dotProduct] using hp0
      linarith
    have honep : onesVec n ⬝ᵥ p = 0 := by
      rw [show (fun y : Fin n → ℝ ↦ y ⬝ᵥ onesVec n) = fun y ↦ ∑ i : Fin n, y i from
        funext fun y ↦ by simp [dotProduct],
        (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hasFDerivAt_coord i u).fderiv] at hp1
      simpa [dotProduct] using hp1
    have heval : (∑ i : Fin n, ((s * (m : ℝ) * (((m : ℝ) - 1) * u i ^ (m - 2) - α)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) p * p i) =
        (m : ℝ) * (s * (p ⬝ᵥ (reformulatedHessian m α u *ᵥ p))) := by
      simp only [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        reformulatedHessian_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heval]; exact mul_pos hm_pos (hpos p hup honep hp_ne)

/-- Second-order sufficient condition for strict local maximization of `reformulatedObj m` on
`reformulatedFeasibleSet n`. -/
theorem isStrictLocalMaxOn_of_reformulatedHessian_neg {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β)
    (hneg : ∀ w : Fin n → ℝ, u ⬝ᵥ w = 0 → onesVec n ⬝ᵥ w = 0 → w ≠ 0 →
      w ⬝ᵥ (reformulatedHessian m α u *ᵥ w) < 0) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [isStrictLocalMaxOn_iff_isStrictLocalMinOn_neg,
    show (fun y ↦ -reformulatedObj m y) = fun y ↦ (-1 : ℝ) * reformulatedObj m y from
      funext fun y ↦ (neg_one_mul _).symm]
  exact strictLocalMinOn_reformulated_aux hm (-1) hkkt fun w huw how hwne ↦ by
    linarith [hneg w huw how hwne, hcard]

/-- Second-order sufficient condition for strict local minimization of `reformulatedObj m` on
`reformulatedFeasibleSet n`. -/
theorem isStrictLocalMinOn_of_reformulatedHessian_pos {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β)
    (hpos : ∀ w : Fin n → ℝ, u ⬝ᵥ w = 0 → onesVec n ⬝ᵥ w = 0 → w ≠ 0 →
      0 < w ⬝ᵥ (reformulatedHessian m α u *ᵥ w)) :
    Optimization.IsStrictLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [show reformulatedObj m = fun y ↦ (1 : ℝ) * reformulatedObj m y from
    funext fun y ↦ (one_mul _).symm]
  exact strictLocalMinOn_reformulated_aux hm 1 hkkt fun w huw how hwne ↦ by
    linarith [hpos w huw how hwne, hcard]

/-- If a stationary point `u` of the reformulated problem admits a tangent direction `w` along
which `reformulatedHessian m α u` has positive quadratic form, then `u` is not a local maximizer
of `reformulatedObj m` on `reformulatedFeasibleSet n`. -/
theorem not_isLocalMaxOn_of_exists_pos_reformulatedHessian {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β)
    {w : Fin n → ℝ} (hw_u : u ⬝ᵥ w = 0) (hw_one : onesVec n ⬝ᵥ w = 0)
    (hw : 0 < w ⬝ᵥ (reformulatedHessian m α u *ᵥ w)) :
    ¬ IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  intro hmax
  have hα : reformulatedObj m u = α := alpha_eq_of_isReformulatedKKT (by omega) hkkt
  obtain ⟨_, hnonpos⟩ := isReformulatedKKT_and_hessian_nonpos_of_isLocalMaxOn hm hn
    ((isReformulatedKKT_iff m u α β).mp hkkt).1 hmax
  have hle := hnonpos w hw_u hw_one
  rw [hα] at hle
  exact not_le_of_gt hw hle

/-- If `reformulatedHessian m α u` takes both strictly positive and strictly negative values on
the tangent subspace `{w | u ⬝ᵥ w = 0 ∧ onesVec n ⬝ᵥ w = 0}` at a KKT point `u`, then `u` is a
constrained saddle point of `reformulatedObj m` on `reformulatedFeasibleSet n`. -/
theorem isSaddlePointOn_of_reformulatedHessian_indefinite {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β)
    {wPos wNeg : Fin n → ℝ}
    (hwPos_u : u ⬝ᵥ wPos = 0) (hwPos_one : onesVec n ⬝ᵥ wPos = 0)
    (hwPos : 0 < wPos ⬝ᵥ (reformulatedHessian m α u *ᵥ wPos))
    (hwNeg_u : u ⬝ᵥ wNeg = 0) (hwNeg_one : onesVec n ⬝ᵥ wNeg = 0)
    (hwNeg : wNeg ⬝ᵥ (reformulatedHessian m α u *ᵥ wNeg) < 0) :
    IsSaddlePointOn (reformulatedObj m) (reformulatedFeasibleSet n) u := by
  have hu : u ∈ reformulatedFeasibleSet n := ((isReformulatedKKT_iff m u α β).mp hkkt).1
  have hα : reformulatedObj m u = α := alpha_eq_of_isReformulatedKKT (by omega) hkkt
  rw [isSaddlePointOn_iff]
  refine ⟨hu,
    not_isLocalMaxOn_of_exists_pos_reformulatedHessian hm hn hkkt hwPos_u hwPos_one hwPos,
    fun hmin ↦ ?_⟩
  obtain ⟨_, hnonneg⟩ := isReformulatedKKT_and_hessian_nonneg_of_isLocalMinOn hm hn hu hmin
  have hge := hnonneg wNeg hwNeg_u hwNeg_one
  rw [hα] at hge
  exact not_le_of_gt hwNeg hge

/-! ### Sharpness counterexample: nonpositive tangent sphere Hessian at a saddle point -/

/-- There exist a symmetric cubic tensor `S : CubicTensor 3 2 ℝ` and a unit vector
`v : Fin 2 → ℝ` such that `(1, v)` is a Z-eigenpair of `S` and `sphereHessian S 1 v` is
nonpositive on the tangent hyperplane `{w | v ⬝ᵥ w = 0}`, yet `v` is a constrained saddle point
of `S.homogForm` on `CubicTensor.l2UnitSphere 2`. -/
theorem exists_symmetric_zEigenpair_sphereHessian_nonpos_isSaddlePointOn :
    ∃ (S : CubicTensor 3 2 ℝ) (v : Fin 2 → ℝ),
      S.IsSymmetric ∧
      S.IsZEigenpair 1 v ∧
      (∀ w : Fin 2 → ℝ, v ⬝ᵥ w = 0 → w ⬝ᵥ (sphereHessian S 1 v *ᵥ w) ≤ 0) ∧
      IsSaddlePointOn S.homogForm (CubicTensor.l2UnitSphere 2) v := by
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let pPos : Fin 2 → ℝ := ![1, 1]
  let pNeg : Fin 2 → ℝ := ![1, -1]
  let S : CubicTensor 3 2 ℝ :=
    (1 / 2 : ℝ) • CubicTensor.rankOnePow 3 e0 + CubicTensor.rankOnePow 3 e1 +
      (1 / 4 : ℝ) • CubicTensor.rankOnePow 3 pPos + (1 / 4 : ℝ) • CubicTensor.rankOnePow 3 pNeg
  refine ⟨S, e0, ?_, ?_, ?_, ?_⟩
  · exact CubicTensor.isSymmetric_add
      (CubicTensor.isSymmetric_add
        (CubicTensor.isSymmetric_add
          (CubicTensor.isSymmetric_smul (1 / 2 : ℝ) (CubicTensor.isSymmetric_rankOnePow 3 e0))
          (CubicTensor.isSymmetric_rankOnePow 3 e1))
        (CubicTensor.isSymmetric_smul (1 / 4 : ℝ) (CubicTensor.isSymmetric_rankOnePow 3 pPos)))
      (CubicTensor.isSymmetric_smul (1 / 4 : ℝ) (CubicTensor.isSymmetric_rankOnePow 3 pNeg))
  · rw [CubicTensor.isZEigenpair_iff]
    refine ⟨by simp [e0, Fin.sum_univ_two, dotProduct], ?_⟩
    have hm0 : (0 : ℕ) < 3 := by decide
    simp only [S, CubicTensor.vecContract_add, CubicTensor.vecContract_smul_left,
      CubicTensor.vecContract_rankOnePow hm0]
    ext i; fin_cases i
    · simp [e0, e1, pPos, pNeg, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [e0, e1, pPos, pNeg, dotProduct, Fin.sum_univ_two]
  · intro w hvw
    have hw0 : w 0 = 0 := by simpa [e0, dotProduct, Fin.sum_univ_two] using hvw
    have hm2 : 2 ≤ (3 : ℕ) := by decide
    have hmat : S.matContract e0 =
        (1 / 2 : ℝ) • Matrix.vecMulVec e0 e0 + (1 / 4 : ℝ) • Matrix.vecMulVec pPos pPos +
          (1 / 4 : ℝ) • Matrix.vecMulVec pNeg pNeg := by
      simp only [S, CubicTensor.matContract_add, CubicTensor.matContract_smul_left,
        CubicTensor.matContract_rankOnePow hm2]
      have hd0 : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Fin.sum_univ_two]
      have hd1 : e1 ⬝ᵥ e0 = 0 := by simp [e1, e0, dotProduct, Fin.sum_univ_two]
      have hdp : pPos ⬝ᵥ e0 = 1 := by simp [pPos, e0, dotProduct, Fin.sum_univ_two]
      have hdm : pNeg ⬝ᵥ e0 = 1 := by simp [pNeg, e0, dotProduct, Fin.sum_univ_two]
      rw [hd0, hd1, hdp, hdm]; simp
    have hquad0 : w ⬝ᵥ (sphereHessian S 1 e0 *ᵥ w) = 0 := by
      rw [sphereHessian_def, hmat]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hw0, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
        e0, pPos, pNeg]
      norm_num
    linarith
  · have hv_mem : e0 ∈ CubicTensor.l2UnitSphere 2 := by
      rw [CubicTensor.mem_l2UnitSphere_iff]; simp [e0, dotProduct, Fin.sum_univ_two]
    have hhomog (x : Fin 2 → ℝ) :
        S.homogForm x = x 0 ^ 3 + (3 / 2 : ℝ) * x 0 * x 1 ^ 2 + x 1 ^ 3 := by
      simp [S, CubicTensor.homogForm_add, CubicTensor.homogForm_smul_left,
        CubicTensor.homogForm_rankOnePow, e0, e1, pPos, pNeg, dotProduct, Fin.sum_univ_two]
      ring
    have hhomog_e0 : S.homogForm e0 = 1 := by rw [hhomog]; simp [e0]
    let curve : ℝ → (Fin 2 → ℝ) := fun s ↦ ![Real.sqrt (1 - s ^ 2), s]
    have hcurve_cont : Continuous curve := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i <;> simp only [curve] <;> fun_prop
    have hcurve_zero : curve 0 = e0 := by ext i; fin_cases i <;> simp [curve, e0]
    rw [isSaddlePointOn_iff_forall_nhds]
    refine ⟨hv_mem, fun U hU ↦ ?_⟩
    have hU' : U ∈ 𝓝 (curve 0) := by rwa [hcurve_zero]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hcurve_cont.continuousAt.preimage_mem_nhds hU')
    let s : ℝ := min δ (1 / 2) / 2
    have hs_pos : 0 < s := half_pos (lt_min hδ_pos (by norm_num))
    have hs_δ : s < δ :=
      (div_lt_self (lt_min hδ_pos (by norm_num)) one_lt_two).trans_le (min_le_left _ _)
    have hs_half : s < 1 / 2 :=
      (div_lt_self (lt_min hδ_pos (by norm_num)) one_lt_two).trans_le (min_le_right _ _)
    have eval_sign (t : ℝ) (ht_δ : |t| < δ) (ht_abs : |t| < 1 / 2) :
        curve t ∈ U ∩ CubicTensor.l2UnitSphere 2 ∧
          2 * (1 + Real.sqrt (1 - t ^ 2)) ^ 2 * (S.homogForm (curve t) - 1) =
            t ^ 3 * (2 * (1 + Real.sqrt (1 - t ^ 2)) ^ 2 -
              t * (Real.sqrt (1 - t ^ 2) + 2)) ∧
          0 < 2 * (1 + Real.sqrt (1 - t ^ 2)) ^ 2 ∧
          0 < 2 * (1 + Real.sqrt (1 - t ^ 2)) ^ 2 - t * (Real.sqrt (1 - t ^ 2) + 2) := by
      have ht_sq : t ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp ht_abs]
      set c : ℝ := Real.sqrt (1 - t ^ 2)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
      have hcs : c ^ 2 + t ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith)]; ring
      have hc_le_one : c ≤ 1 := by nlinarith [sq_nonneg t]
      have hmemU : curve t ∈ U := hδ (by simpa [Real.dist_eq] using ht_δ)
      have hmemS : curve t ∈ CubicTensor.l2UnitSphere 2 := by
        rw [CubicTensor.mem_l2UnitSphere_iff]
        simpa [curve, dotProduct, Fin.sum_univ_two, sq, c] using hcs
      have hid : 2 * (1 + c) ^ 2 * (S.homogForm (curve t) - 1) =
          t ^ 3 * (2 * (1 + c) ^ 2 - t * (c + 2)) := by
        rw [hhomog]
        simp only [curve, Matrix.cons_val_zero, Matrix.cons_val_one]
        change 2 * (1 + c) ^ 2 * (c ^ 3 + (3 / 2 : ℝ) * c * t ^ 2 + t ^ 3 - 1) =
          t ^ 3 * (2 * (1 + c) ^ 2 - t * (c + 2))
        linear_combination (2 * c ^ 3 + 4 * c ^ 2 + 4 * c + 2 + (c + 2) * t ^ 2) * hcs
      have hfac2 : 0 < 2 * (1 + c) ^ 2 - t * (c + 2) := by
        have h1 := (abs_lt.mp ht_abs).2
        have htc : t * (c + 2) ≤ (1 / 2 : ℝ) * 3 := by nlinarith
        have hc1 : 2 < 2 * (1 + c) ^ 2 := by nlinarith [sq_nonneg c]
        linarith
      exact ⟨⟨hmemU, hmemS⟩, hid, by positivity, hfac2⟩
    constructor
    · obtain ⟨hmem, hid, hfac1, hfac2⟩ := eval_sign s
        (by rwa [abs_of_pos hs_pos]) (by rwa [abs_of_pos hs_pos])
      refine ⟨curve s, hmem, ?_⟩
      rw [hhomog_e0]
      have hrhs := mul_pos (pow_pos hs_pos 3) hfac2
      nlinarith
    · obtain ⟨hmem, hid, hfac1, hfac2⟩ := eval_sign (-s)
        (by rwa [abs_neg, abs_of_pos hs_pos]) (by rwa [abs_neg, abs_of_pos hs_pos])
      refine ⟨curve (-s), hmem, ?_⟩
      rw [hhomog_e0]
      have hs3_neg : (-s) ^ 3 < 0 := by nlinarith [sq_pos_of_pos hs_pos]
      have hrhs := mul_neg_of_neg_of_pos hs3_neg hfac2
      nlinarith

end Papers.arxiv_2303_00274
