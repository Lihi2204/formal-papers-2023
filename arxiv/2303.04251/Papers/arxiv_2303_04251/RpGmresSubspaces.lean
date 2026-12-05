module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04251.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# RP-GMRES Trial/Test Subspaces, Arnoldi–Krylov Bases, and Quasi-Minimization

Formalization of Sections 1 and 3 (`alg:PGMRES`, `def:Arnoldi-Krylov`, `def:primal-dual`,
`eq:petrov-galerkin`, `eq:leastsq-alt`) and the classical Gram–Schmidt Arnoldi extension step
(`alg:FBSMR`, lines 1083–1085) of Xiangmin Jiao, *Optimal Solutions of Well-Posed Linear Systems
via Low-Precision Right-Preconditioned GMRES with Forward and Backward Stabilization*
(`arXiv:2303.04251v1`), over `RCLike` fields (`ℝ` and `ℂ`) under standard Lean axioms:

1. **`alg:PGMRES`**: left/right `pgmresEffectiveOp` equivalence, residual updates, and minimal
   residual optimality of `rpgmresQmStep` over `dualKrylovSubspace`.
2. **`def:Arnoldi-Krylov` & CGS extension**: projector properties of `orthProjectorAway`, column
   unitarity of `basisMatrixOfSeq`, `arnoldiKrylovSubspace k q = krylovSubspace A v k`,
   dimension `k`, a `Fin 2` witness, and CGS orthogonality/Pythagoras and step extension.
3. **`def:primal-dual`**: `dualKrylovSubspace A M v k = krylovSubspace (M⁻¹ * A) (M⁻¹ v) k`.
4. **`eq:petrov-galerkin` & `eq:leastsq-alt`**: `IsPetrovGalerkinSol` implies `IsQuasiMinimizer`,
   normal equations, and `weightedSeminorm` $\sqrt{k}$ and unitary-column bounds.

## Formalization notes

See `README.md#formalization-notes` for `def:Arnoldi-Krylov` and `def:primal-dual`.
-/

public section

namespace Papers.arxiv_2303_04251

open Matrix
open scoped InnerProductSpace

section PrivateHelpers

private lemma toEuclideanLin_mul {m p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  simp

private lemma inv_toEuclideanLin_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 (Fin n)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  refine ⟨?_, ?_⟩ <;> apply WithLp.ofLp_injective 2
  · simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet]

private lemma isUnit_inv {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

private lemma inner_toEuclideanLin_eq_conjTranspose {m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (B : Matrix (Fin m) (Fin k) 𝕜) (x : EuclideanSpace 𝕜 (Fin m))
    (u : EuclideanSpace 𝕜 (Fin k)) :
    ⟪x, B.toEuclideanLin u⟫_𝕜 = ⟪Bᴴ.toEuclideanLin x, u⟫_𝕜 := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, RCLike.inner_apply, ← RCLike.star_def, star_sum, star_mul,
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end PrivateHelpers

/-! ### Section 1: Two-sided Preconditioned GMRES (`alg:PGMRES`) -/

section Pgmres

/-- Right-preconditioned GMRES (`Ml = 1`, `Mr = M`) has effective operator `A * M⁻¹`. -/
theorem pgmresEffectiveOp_one_left {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) : pgmresEffectiveOp 1 A M = A * M⁻¹ := by
  simp [pgmresEffectiveOp_apply]

/-- Left-preconditioned GMRES (`Ml = M`, `Mr = 1`) has effective operator `M⁻¹ * A`. -/
theorem pgmresEffectiveOp_one_right {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M A : Matrix (Fin n) (Fin n) 𝕜) : pgmresEffectiveOp M A 1 = M⁻¹ * A := by
  simp [pgmresEffectiveOp_apply]

/-- For nonsingular `M`, left- and right-preconditioned effective operators are similar via
`M`. -/
theorem conj_pgmresEffectiveOp_one_left_eq_one_right {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} (hM : IsUnit M) :
    M⁻¹ * pgmresEffectiveOp 1 A M * M = pgmresEffectiveOp M A 1 := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  rw [pgmresEffectiveOp_one_left, pgmresEffectiveOp_one_right, Matrix.mul_assoc M⁻¹ (A * M⁻¹) M,
    Matrix.mul_assoc A M⁻¹ M, Matrix.nonsing_inv_mul M hdet, Matrix.mul_one]

/-- Residual update identity `b - A (xHat + Z y) = (b - A xHat) - (A * Z) y`. -/
theorem pgmresResidualUpdate_eq_sub {n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b xHat : EuclideanSpace 𝕜 (Fin n))
    (Z : Matrix (Fin n) (Fin k) 𝕜) (y : EuclideanSpace 𝕜 (Fin k)) :
    pgmresResidualUpdate A b xHat Z y = A.linearResidual b xHat - (A * Z).toEuclideanLin y := by
  rw [pgmresResidualUpdate_apply, Matrix.linearResidual_def, Matrix.linearResidual_def,
    map_add, toEuclideanLin_mul]; abel

/-- Residual update identity `A.linearResidual b (x + dx) = A.linearResidual b x - A dx`. -/
theorem linearResidual_add_eq_sub {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b x dx : EuclideanSpace 𝕜 (Fin n)) :
    A.linearResidual b (x + dx) = A.linearResidual b x - A.toEuclideanLin dx := by
  rw [Matrix.linearResidual_def, Matrix.linearResidual_def, map_add]; abel

/-- Initial FBSMR residual from `x₀ = M⁻¹ b`: `b - A (M⁻¹ b) = (1 - A M⁻¹) b`. -/
theorem linearResidual_fbsmrInitialGuess {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n)) :
    A.linearResidual b (fbsmrInitialGuess M b) = (1 - A * M⁻¹).toEuclideanLin b := by
  rw [fbsmrInitialGuess_apply, Matrix.linearResidual_def, map_sub, LinearMap.sub_apply,
    toEuclideanLin_one, toEuclideanLin_mul]

/-- The `0`-step RP-GMRES quasi-minimization update vanishes. -/
theorem rpgmresQmStep_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (r : EuclideanSpace 𝕜 (Fin n)) :
    rpgmresQmStep A M 0 r = 0 := by
  simp [rpgmresQmStep_apply]

/-- For nonsingular `A` and `M`, `rpgmresQmStep A M k r` lies in `dualKrylovSubspace A M r k`. -/
theorem rpgmresQmStep_mem_dualKrylovSubspace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hM : IsUnit M)
    (r : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    rpgmresQmStep A M k r ∈ dualKrylovSubspace A M r k := by
  have hAM : IsUnit (A * M⁻¹) := hA.mul (isUnit_inv hM)
  have hmem := Matrix.gmresIterate_sub_mem_krylovSubspace hAM r 0 k
  simp only [map_zero, sub_zero] at hmem
  rw [rpgmresQmStep_apply, dualKrylovSubspace_def, primalArnoldiKrylovSubspace_def]
  exact Submodule.mem_map_of_mem hmem

/-- Exact-arithmetic residual optimality of `rpgmresQmStep A M k r` over `dualKrylovSubspace`. -/
theorem norm_sub_rpgmresQmStep_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hM : IsUnit M)
    (r : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) {v : EuclideanSpace 𝕜 (Fin n)}
    (hv : v ∈ dualKrylovSubspace A M r k) :
    ‖r - A.toEuclideanLin (rpgmresQmStep A M k r)‖ ≤ ‖r - A.toEuclideanLin v‖ := by
  have hAM : IsUnit (A * M⁻¹) := hA.mul (isUnit_inv hM)
  rw [dualKrylovSubspace_def, primalArnoldiKrylovSubspace_def, Submodule.mem_map] at hv
  rcases hv with ⟨u, hu, rfl⟩
  have hleast := Matrix.isLeast_norm_sub_gmresIterate hAM r 0 k
  simp only [map_zero, sub_zero] at hleast
  have hmin := hleast.2 ⟨u, by simpa using hu, rfl⟩
  rw [rpgmresQmStep_apply, ← toEuclideanLin_mul, ← toEuclideanLin_mul]
  simpa using hmin

/-- `IsLeast` minimal-residual optimality of `rpgmresQmStep A M k r` over `dualKrylovSubspace`. -/
theorem isLeast_norm_sub_rpgmresQmStep {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hM : IsUnit M)
    (r : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    IsLeast {t : ℝ | ∃ v ∈ dualKrylovSubspace A M r k, t = ‖r - A.toEuclideanLin v‖}
      ‖r - A.toEuclideanLin (rpgmresQmStep A M k r)‖ :=
  ⟨⟨rpgmresQmStep A M k r, rpgmresQmStep_mem_dualKrylovSubspace hA hM r k, rfl⟩,
    fun _ ⟨_, hv, heq⟩ ↦ heq ▸ norm_sub_rpgmresQmStep_le hA hM r k hv⟩

end Pgmres

/-! ### Section 2: Arnoldi–Krylov Subspaces and Orthogonal Projectors (`def:Arnoldi-Krylov`) -/

section ArnoldiKrylov

/-- The complementary projector `orthProjectorAway Q = 1 - Q * Qᴴ` is Hermitian. -/
theorem isHermitian_orthProjectorAway {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin n) (Fin m) 𝕜) : (orthProjectorAway Q).IsHermitian := by
  rw [Matrix.IsHermitian, orthProjectorAway_def, conjTranspose_sub, conjTranspose_one,
    conjTranspose_mul, conjTranspose_conjTranspose]

/-- When `Q` has unitary columns, `Qᴴ * orthProjectorAway Q = 0`. -/
theorem conjTranspose_mul_orthProjectorAway {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Q : Matrix (Fin n) (Fin m) 𝕜} (hQ : Q.IsUnitaryCols) :
    Qᴴ * orthProjectorAway Q = 0 := by
  rw [orthProjectorAway_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.isUnitaryCols_iff.mp hQ, Matrix.one_mul, sub_self]

/-- When `Q` has unitary columns, `orthProjectorAway Q * Q = 0`. -/
theorem orthProjectorAway_mul {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Q : Matrix (Fin n) (Fin m) 𝕜} (hQ : Q.IsUnitaryCols) :
    orthProjectorAway Q * Q = 0 := by
  rw [orthProjectorAway_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.isUnitaryCols_iff.mp hQ, Matrix.mul_one, sub_self]

/-- When `Q` has unitary columns, `orthProjectorAway Q` is idempotent. -/
theorem orthProjectorAway_mul_self {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Q : Matrix (Fin n) (Fin m) 𝕜} (hQ : Q.IsUnitaryCols) :
    orthProjectorAway Q * orthProjectorAway Q = orthProjectorAway Q := by
  conv_lhs => rw [orthProjectorAway_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← orthProjectorAway_def, orthProjectorAway_mul hQ, Matrix.zero_mul, sub_zero]

private lemma basisMatrixOfSeq_toEuclideanLin {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (q : ℕ → EuclideanSpace 𝕜 (Fin n)) (z : EuclideanSpace 𝕜 (Fin m)) :
    (basisMatrixOfSeq m q).toEuclideanLin z = ∑ c : Fin m, z.ofLp c • q c.1 := by
  apply WithLp.ofLp_injective 2; ext r
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, basisMatrixOfSeq_apply]
  have hsum : (∑ c : Fin m, z.ofLp c • q c.1).ofLp r =
      ∑ c : Fin m, z.ofLp c * (q c.1).ofLp r := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  rw [hsum]; exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

/-- `arnoldiKrylovSubspace k q` equals `LinearMap.range (basisMatrixOfSeq k q).toEuclideanLin`. -/
theorem arnoldiKrylovSubspace_eq_range_basisMatrixOfSeq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) (q : ℕ → EuclideanSpace 𝕜 (Fin n)) :
    arnoldiKrylovSubspace k q = LinearMap.range (basisMatrixOfSeq k q).toEuclideanLin := by
  rw [arnoldiKrylovSubspace_def]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact ⟨EuclideanSpace.single i 1, by simp [basisMatrixOfSeq_toEuclideanLin]⟩
  · rintro _ ⟨z, rfl⟩; rw [basisMatrixOfSeq_toEuclideanLin]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

private lemma arnoldi_unitary_and_sub {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {v : EuclideanSpace 𝕜 (Fin n)} {k : ℕ}
    {q : ℕ → EuclideanSpace 𝕜 (Fin n)} (hq : IsArnoldiGeneratingSeq A v k q) :
    ∀ m ≤ k, (basisMatrixOfSeq m q).IsUnitaryCols ∧
      arnoldiKrylovSubspace m q ≤ Module.End.krylovSubspace A.toEuclideanLin v m := by
  rw [isArnoldiGeneratingSeq_iff] at hq
  rcases hq with ⟨hq0, hnorm, hproj⟩
  intro m hm
  induction m with
  | zero =>
    refine ⟨Matrix.isUnitaryCols_iff.mpr (Subsingleton.elim _ _), ?_⟩
    rw [arnoldiKrylovSubspace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact i.elim0
  | succ m ih =>
    obtain ⟨ih_unit, ih_sub⟩ := ih (Nat.le_of_succ_le hm)
    have hsub : arnoldiKrylovSubspace (m + 1) q ≤
        Module.End.krylovSubspace A.toEuclideanLin v (m + 1) := by
      rw [arnoldiKrylovSubspace_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with him | him
      · exact Module.End.krylovSubspace_mono A.toEuclideanLin v (Nat.le_succ m)
          (ih_sub (by
            rw [arnoldiKrylovSubspace_def]
            exact Submodule.subset_span ⟨⟨i.1, him⟩, rfl⟩))
      · rw [him]
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · rw [hq0 (by omega)]
          exact Submodule.smul_mem _ _ (Module.End.mem_krylovSubspace_self le_rfl)
        · obtain ⟨w, hw_mem, hw_eq⟩ := hproj m hm_pos hm
          rw [← hw_eq, orthProjectorAway_def, map_sub, LinearMap.sub_apply, toEuclideanLin_one,
            toEuclideanLin_mul]
          refine Submodule.sub_mem _ hw_mem
            (Module.End.krylovSubspace_mono A.toEuclideanLin v (Nat.le_succ m) (ih_sub ?_))
          rw [arnoldiKrylovSubspace_eq_range_basisMatrixOfSeq]
          exact LinearMap.mem_range_self _ _
    have h_inner_eq (x y : EuclideanSpace 𝕜 (Fin n)) :
        ∑ r : Fin n, star (x.ofLp r) * y.ofLp r = ⟪x, y⟫_𝕜 := by
      simp [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, mul_comm]
    have horth_last : ∀ t (ht : t < m), ⟪q t, q m⟫_𝕜 = 0 := fun t ht ↦ by
      obtain ⟨w, -, hw_eq⟩ := hproj m (by omega) hm
      have hzero : (basisMatrixOfSeq m q)ᴴ.toEuclideanLin (q m) = 0 := by
        rw [← hw_eq, ← toEuclideanLin_mul, conjTranspose_mul_orthProjectorAway ih_unit,
          map_zero, LinearMap.zero_apply]
      have hc := congr_fun (congr_arg WithLp.ofLp hzero) ⟨t, ht⟩
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        basisMatrixOfSeq_apply, WithLp.ofLp_zero, Pi.zero_apply] at hc
      rwa [← h_inner_eq]
    refine ⟨?_, hsub⟩
    rw [Matrix.isUnitaryCols_iff]; ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, basisMatrixOfSeq_apply]
    rw [h_inner_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hi | hi <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with hj | hj
    · have hij := congr_fun (congr_fun (Matrix.isUnitaryCols_iff.mp ih_unit) ⟨i.1, hi⟩)
        ⟨j.1, hj⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisMatrixOfSeq_apply,
        Matrix.one_apply] at hij
      rw [h_inner_eq] at hij
      simpa [Fin.ext_iff] using hij
    · have hne : i ≠ j := by simp [Fin.ext_iff]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), hj]
      exact horth_last i.1 hi
    · have hne : i ≠ j := by simp [Fin.ext_iff]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), hi, ← inner_conj_symm (𝕜 := 𝕜),
        horth_last j.1 hj, map_zero]
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), hi, inner_self_eq_norm_sq_to_K,
        hnorm m hm]
      simp

/-- Any `IsArnoldiGeneratingSeq A v k q` produces a matrix `basisMatrixOfSeq k q` with
unitary columns. -/
theorem isUnitaryCols_basisMatrixOfSeq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {v : EuclideanSpace 𝕜 (Fin n)} {k : ℕ}
    {q : ℕ → EuclideanSpace 𝕜 (Fin n)} (hq : IsArnoldiGeneratingSeq A v k q) :
    (basisMatrixOfSeq k q).IsUnitaryCols :=
  (arnoldi_unitary_and_sub hq k le_rfl).1

/-- For `1 ≤ k`, `IsArnoldiGeneratingSeq A v k q` forces `v ≠ 0`. -/
theorem ne_zero_of_isArnoldiGeneratingSeq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {v : EuclideanSpace 𝕜 (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    {q : ℕ → EuclideanSpace 𝕜 (Fin n)} (hq : IsArnoldiGeneratingSeq A v k q) : v ≠ 0 := by
  rw [isArnoldiGeneratingSeq_iff] at hq
  rintro rfl
  have h0 : q 0 = 0 := by simpa using hq.1 hk
  have hn := hq.2.1 0 hk
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- `arnoldiKrylovSubspace k q` is contained in
`Module.End.krylovSubspace A.toEuclideanLin v k`. -/
theorem arnoldiKrylovSubspace_le_krylovSubspace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {v : EuclideanSpace 𝕜 (Fin n)} {k : ℕ}
    {q : ℕ → EuclideanSpace 𝕜 (Fin n)} (hq : IsArnoldiGeneratingSeq A v k q) :
    arnoldiKrylovSubspace k q ≤ Module.End.krylovSubspace A.toEuclideanLin v k :=
  (arnoldi_unitary_and_sub hq k le_rfl).2

/-- The Arnoldi–Krylov subspace of any `IsArnoldiGeneratingSeq` has dimension `k`. -/
theorem finrank_arnoldiKrylovSubspace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {v : EuclideanSpace 𝕜 (Fin n)} {k : ℕ}
    {q : ℕ → EuclideanSpace 𝕜 (Fin n)} (hq : IsArnoldiGeneratingSeq A v k q) :
    Module.finrank 𝕜 (arnoldiKrylovSubspace k q) = k := by
  have hunit := isUnitaryCols_basisMatrixOfSeq hq
  have hinj : Function.Injective (basisMatrixOfSeq k q).toEuclideanLin := fun x y hxy ↦ by
    have hmul := congrArg (basisMatrixOfSeq k q)ᴴ.toEuclideanLin hxy
    rwa [← toEuclideanLin_mul, ← toEuclideanLin_mul, Matrix.isUnitaryCols_iff.mp hunit,
      toEuclideanLin_one, toEuclideanLin_one] at hmul
  rw [arnoldiKrylovSubspace_eq_range_basisMatrixOfSeq, LinearMap.finrank_range_of_inj hinj,
    finrank_euclideanSpace_fin]

/-- **Repaired Arnoldi–Krylov subspace equality (`def:Arnoldi-Krylov`)**:
`arnoldiKrylovSubspace k q = Module.End.krylovSubspace A.toEuclideanLin v k`. -/
theorem arnoldiKrylovSubspace_eq_krylovSubspace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {v : EuclideanSpace 𝕜 (Fin n)} {k : ℕ}
    {q : ℕ → EuclideanSpace 𝕜 (Fin n)} (hq : IsArnoldiGeneratingSeq A v k q) :
    arnoldiKrylovSubspace k q = Module.End.krylovSubspace A.toEuclideanLin v k := by
  refine Submodule.eq_of_le_of_finrank_le (arnoldiKrylovSubspace_le_krylovSubspace hq) ?_
  rw [finrank_arnoldiKrylovSubspace hq]
  let f : (Fin k → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    Fintype.linearCombination 𝕜 fun j : Fin k ↦ (A.toEuclideanLin ^ (j : ℕ)) v
  have hrange : LinearMap.range f = Module.End.krylovSubspace A.toEuclideanLin v k := by
    rw [Fintype.range_linearCombination, Module.End.krylovSubspace_def]; congr 1; ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.isLt, hj⟩, fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩⟩
  rw [← hrange]
  exact (LinearMap.finrank_range_le f).trans_eq (by simp)

/-- Non-vacuity witness for `IsArnoldiGeneratingSeq` on `Fin 2`. -/
theorem exists_isArnoldiGeneratingSeq_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (v : EuclideanSpace 𝕜 (Fin 2))
      (q : ℕ → EuclideanSpace 𝕜 (Fin 2)), IsArnoldiGeneratingSeq A v 2 q := by
  let e0 : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 1]
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![1, 0]]
  let q : ℕ → EuclideanSpace 𝕜 (Fin 2) := fun i ↦ if i = 0 then e0 else e1
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
  have he1_norm : ‖e1‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e1]
  refine ⟨A, e0, q, isArnoldiGeneratingSeq_iff.mpr
    ⟨fun _ ↦ by simp [q, he0_norm], fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi1 | rfl
    · have hi0 : i = 0 := by omega
      simp [q, hi0, he0_norm]
    · simp [q, he1_norm]
  · obtain rfl : i = 1 := by omega
    refine ⟨A.toEuclideanLin e0, (by
      simpa using Module.End.pow_apply_mem_krylovSubspace
        A.toEuclideanLin e0 (j := 1) (k := 2) (by omega)), ?_⟩
    apply WithLp.ofLp_injective 2; ext r; fin_cases r <;>
      simp [orthProjectorAway_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.conjTranspose_apply, basisMatrixOfSeq_apply, A, q, e0, e1,
        Fin.sum_univ_two]

private lemma norm_toEuclideanLin_eq_of_isUnitaryCols {n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {W : Matrix (Fin n) (Fin k) 𝕜} (hW : W.IsUnitaryCols) (u : EuclideanSpace 𝕜 (Fin k)) :
    ‖W.toEuclideanLin u‖ = ‖u‖ := by
  have hsq : ‖W.toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, RCLike.ofReal_pow,
      ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      inner_toEuclideanLin_eq_conjTranspose, ← toEuclideanLin_mul,
      Matrix.isUnitaryCols_iff.mp hW, toEuclideanLin_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Classical Gram–Schmidt subtraction `w - Q (Qᴴ w)` applies the complementary projector
`orthProjectorAway Q`. -/
theorem cgsProj_eq_orthProjectorAway {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin n) (Fin m) 𝕜) (w : EuclideanSpace 𝕜 (Fin n)) :
    w - Q.toEuclideanLin (Qᴴ.toEuclideanLin w) = (orthProjectorAway Q).toEuclideanLin w := by
  rw [orthProjectorAway_def, map_sub, LinearMap.sub_apply, toEuclideanLin_one, toEuclideanLin_mul]

/-- When `Q` has unitary columns, the CGS projection step (`alg:FBSMR` lines 1083–1084)
produces an orthogonal residual `w' = w - Q h` satisfying `Qᴴ w' = 0` and the Pythagorean
identity `‖w‖ ^ 2 = ‖h‖ ^ 2 + ‖w'‖ ^ 2`. -/
theorem cgsProj_orth_and_pythagoras {n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Q : Matrix (Fin n) (Fin m) 𝕜} (hQ : Q.IsUnitaryCols) (w : EuclideanSpace 𝕜 (Fin n)) :
    let h := Qᴴ.toEuclideanLin w
    let w' := w - Q.toEuclideanLin h
    Qᴴ.toEuclideanLin w' = 0 ∧ ‖w‖ ^ 2 = ‖h‖ ^ 2 + ‖w'‖ ^ 2 := by
  intro h w'
  have horth : Qᴴ.toEuclideanLin w' = 0 := by
    rw [show w' = w - Q.toEuclideanLin h from rfl, map_sub, ← toEuclideanLin_mul,
      ← toEuclideanLin_mul, Matrix.isUnitaryCols_iff.mp hQ, Matrix.one_mul,
      show Qᴴ.toEuclideanLin w = h from rfl, sub_self]
  refine ⟨horth, ?_⟩
  have hinner : ⟪Q.toEuclideanLin h, w'⟫_𝕜 = 0 := by
    rw [← inner_conj_symm (𝕜 := 𝕜), inner_toEuclideanLin_eq_conjTranspose, horth,
      inner_zero_left, map_zero]
  conv_lhs => rw [show w = Q.toEuclideanLin h + w' by simp only [w']; abel]
  rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner,
    norm_toEuclideanLin_eq_of_isUnitaryCols hQ h]

/-- One step of classical Gram–Schmidt Arnoldi (`alg:FBSMR` lines 1083–1085) extends a
`k`-step Arnoldi generating sequence for `(A * M⁻¹, v)` to `k + 1` steps with unitary columns
and yields the Arnoldi decomposition relation `w = Q_k h + ‖w'‖ q' k`. -/
theorem isArnoldiGeneratingSeq_extend_cgs {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} {v : EuclideanSpace 𝕜 (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    {q : ℕ → EuclideanSpace 𝕜 (Fin n)} (hq : IsArnoldiGeneratingSeq (A * M⁻¹) v k q) :
    let w := A.toEuclideanLin (M⁻¹.toEuclideanLin (q (k - 1)))
    let h := (basisMatrixOfSeq k q)ᴴ.toEuclideanLin w
    let w' := w - (basisMatrixOfSeq k q).toEuclideanLin h
    w' ≠ 0 →
      let q' : ℕ → EuclideanSpace 𝕜 (Fin n) := fun i ↦
        if i = k then ((‖w'‖⁻¹ : ℝ) : 𝕜) • w' else q i
      IsArnoldiGeneratingSeq (A * M⁻¹) v (k + 1) q' ∧
        (basisMatrixOfSeq (k + 1) q').IsUnitaryCols ∧
        w = (basisMatrixOfSeq k q).toEuclideanLin h + (‖w'‖ : 𝕜) • q' k := by
  intro w h w' hw' q'
  have hq_iff := isArnoldiGeneratingSeq_iff.mp hq
  have hbasis_eq : ∀ m ≤ k, basisMatrixOfSeq m q' = basisMatrixOfSeq m q := fun m hm ↦ by
    ext r c
    simp only [basisMatrixOfSeq_apply, q']
    rw [ite_eq_right_iff.mpr fun h_eq ↦
      False.elim ((Nat.ne_of_lt (lt_of_lt_of_le c.isLt hm)) h_eq)]
  have hq'_gen : IsArnoldiGeneratingSeq (A * M⁻¹) v (k + 1) q' := by
    rw [isArnoldiGeneratingSeq_iff]
    refine ⟨fun _ ↦ ?_, fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · simp only [q', ite_eq_right_iff.mpr fun h0 ↦ False.elim ((Nat.ne_of_lt hk) h0)]
      exact hq_iff.1 hk
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
      · simp only [q', ite_eq_right_iff.mpr fun h_eq ↦ False.elim (hik.ne h_eq)]
        exact hq_iff.2.1 i hik
      · rw [hik]
        simp only [q', ↓reduceIte, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw')
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hik | hik
      · simp only [q', ite_eq_right_iff.mpr fun h_eq ↦ False.elim (hik.ne h_eq)]
        rw [hbasis_eq i hik.le]
        exact hq_iff.2.2 i hi1 hik
      · rw [hik, hbasis_eq k le_rfl]
        have hw_mem : w ∈ Module.End.krylovSubspace (A * M⁻¹).toEuclideanLin v (k + 1) := by
          have hqk1 : q (k - 1) ∈ arnoldiKrylovSubspace k q := by
            rw [arnoldiKrylovSubspace_def]
            exact Submodule.subset_span ⟨⟨k - 1, Nat.sub_lt hk one_pos⟩, rfl⟩
          have hkry := arnoldiKrylovSubspace_le_krylovSubspace hq hqk1
          have hw_eq : w = (A * M⁻¹).toEuclideanLin (q (k - 1)) := by
            simp only [w, toEuclideanLin_mul]
          rw [hw_eq]
          have hmap : (A * M⁻¹).toEuclideanLin (q (k - 1)) ∈
              (Module.End.krylovSubspace (A * M⁻¹).toEuclideanLin v k).map
                (A * M⁻¹).toEuclideanLin :=
            Submodule.mem_map_of_mem hkry
          have hle : (Module.End.krylovSubspace (A * M⁻¹).toEuclideanLin v k).map
              (A * M⁻¹).toEuclideanLin ≤
              Module.End.krylovSubspace (A * M⁻¹).toEuclideanLin v (k + 1) := by
            rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
            rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
            change ((A * M⁻¹).toEuclideanLin * (A * M⁻¹).toEuclideanLin ^ j) v ∈ _
            rw [← pow_succ']
            exact Module.End.pow_apply_mem_krylovSubspace _ _ (Nat.add_lt_add_right hj 1)
          exact hle hmap
        have hqk' : q' k = (orthProjectorAway (basisMatrixOfSeq k q)).toEuclideanLin
            (((‖w'‖⁻¹ : ℝ) : 𝕜) • w) := by
          simp only [q', ↓reduceIte, map_smul]
          congr 1
          exact cgsProj_eq_orthProjectorAway (basisMatrixOfSeq k q) w
        rw [hqk']
        exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ hw_mem)
  refine ⟨hq'_gen, isUnitaryCols_basisMatrixOfSeq hq'_gen, ?_⟩
  have hscale : (‖w'‖ : 𝕜) • q' k = w' := by
    simp only [q', ↓reduceIte, smul_smul, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw'), RCLike.ofReal_one, one_smul]
  rw [hscale]
  simp only [w']
  abel

end ArnoldiKrylov

/-! ### Section 3: Primal–Dual Krylov Intertwining (`def:primal-dual`) -/

section PrimalDual

private lemma inv_mul_toEuclideanLin_pow_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) (j : ℕ) :
    ((M⁻¹ * A).toEuclideanLin ^ j) (M⁻¹.toEuclideanLin v) =
      M⁻¹.toEuclideanLin (((A * M⁻¹).toEuclideanLin ^ j) v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]
    have hinter : (M⁻¹ * A).toEuclideanLin (M⁻¹.toEuclideanLin v) =
        M⁻¹.toEuclideanLin ((A * M⁻¹).toEuclideanLin v) := by
      rw [← toEuclideanLin_mul, ← toEuclideanLin_mul, Matrix.mul_assoc]
    rw [hinter]; exact ih ((A * M⁻¹).toEuclideanLin v)

/-- **Dual Krylov identity (`def:primal-dual`, Eq. (17))**:
`dualKrylovSubspace A M v k = Module.End.krylovSubspace (M⁻¹ * A).toEuclideanLin (M⁻¹ v) k`. -/
theorem dualKrylovSubspace_eq_krylovSubspace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    dualKrylovSubspace A M v k =
      Module.End.krylovSubspace (M⁻¹ * A).toEuclideanLin (M⁻¹.toEuclideanLin v) k := by
  rw [dualKrylovSubspace_def, primalArnoldiKrylovSubspace_def, Module.End.krylovSubspace_def,
    Module.End.krylovSubspace_def, Submodule.map_span]
  congr 1; ext w; simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hw⟩ ↦ ⟨j, hj, (inv_mul_toEuclideanLin_pow_apply A M v j).trans hw⟩,
    fun ⟨j, hj, hw⟩ ↦ ⟨((A * M⁻¹).toEuclideanLin ^ j) v, ⟨j, hj, rfl⟩,
      (inv_mul_toEuclideanLin_pow_apply A M v j).symm.trans hw⟩⟩

/-- When `IsUnit M`,
`w ∈ dualKrylovSubspace A M v k ↔ M w ∈ primalArnoldiKrylovSubspace A M v k`. -/
theorem mem_dualKrylovSubspace_iff_mem_primal {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} (hM : IsUnit M) (v w : EuclideanSpace 𝕜 (Fin n))
    (k : ℕ) :
    w ∈ dualKrylovSubspace A M v k ↔
      M.toEuclideanLin w ∈ primalArnoldiKrylovSubspace A M v k := by
  rw [dualKrylovSubspace_def, Submodule.mem_map]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rw [← h, (inv_toEuclideanLin_apply hM u).2]; exact hu,
    fun h ↦ ⟨M.toEuclideanLin w, h, (inv_toEuclideanLin_apply hM w).1⟩⟩

/-- If `q` generates `k` Arnoldi steps for `(A * M⁻¹, v)`, then `{M⁻¹ q₀, ..., M⁻¹ q_{k-1}}`
spans `dualKrylovSubspace A M v k`. -/
theorem dualKrylovSubspace_eq_span_of_isArnoldiGeneratingSeq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} {v : EuclideanSpace 𝕜 (Fin n)} {k : ℕ}
    {q : ℕ → EuclideanSpace 𝕜 (Fin n)} (hq : IsArnoldiGeneratingSeq (A * M⁻¹) v k q) :
    dualKrylovSubspace A M v k =
      Submodule.span 𝕜 (Set.range fun i : Fin k ↦ M⁻¹.toEuclideanLin (q i.1)) := by
  rw [dualKrylovSubspace_def, primalArnoldiKrylovSubspace_def,
    ← arnoldiKrylovSubspace_eq_krylovSubspace hq, arnoldiKrylovSubspace_def, Submodule.map_span]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨q i.1, ⟨i, rfl⟩, hx⟩⟩

end PrimalDual

/-! ### Section 4: Petrov–Galerkin Quasi-Minimization & Weighted Seminorms -/

section PetrovGalerkinAndQuasiMin

/-- Any Petrov–Galerkin solution `Qᴴ A Z y = Qᴴ r` gives zero weighted residual. -/
theorem weightedSeminorm_residual_eq_zero_of_isPetrovGalerkinSol {n m k : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {A : Matrix (Fin n) (Fin n) 𝕜} {Q : Matrix (Fin n) (Fin m) 𝕜}
    {Z : Matrix (Fin n) (Fin k) 𝕜} {r : EuclideanSpace 𝕜 (Fin n)}
    {y : EuclideanSpace 𝕜 (Fin k)} (hpg : IsPetrovGalerkinSol A Q Z r y) :
    weightedSeminorm Q (r - (A * Z).toEuclideanLin y) = 0 := by
  rw [isPetrovGalerkinSol_iff] at hpg
  rw [weightedSeminorm_apply, map_sub, ← toEuclideanLin_mul, ← Matrix.mul_assoc, hpg, sub_self,
    norm_zero]

/-- Normal-equation characterization of `IsQuasiMinimizer`. -/
theorem isQuasiMinimizer_iff_normal_eq {n m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {W : Matrix (Fin n) (Fin m) 𝕜}
    {Z : Matrix (Fin n) (Fin k) 𝕜} {r : EuclideanSpace 𝕜 (Fin n)}
    {y : EuclideanSpace 𝕜 (Fin k)} :
    IsQuasiMinimizer A W Z r y ↔
      ((Wᴴ * A * Z)ᴴ * (Wᴴ * A * Z)).toEuclideanLin y =
        (Wᴴ * A * Z)ᴴ.toEuclideanLin (Wᴴ.toEuclideanLin r) := by
  let B : Matrix (Fin m) (Fin k) 𝕜 := Wᴴ * A * Z
  let rW : EuclideanSpace 𝕜 (Fin m) := Wᴴ.toEuclideanLin r
  let res : EuclideanSpace 𝕜 (Fin m) := rW - B.toEuclideanLin y
  have hrew (y' : EuclideanSpace 𝕜 (Fin k)) :
      weightedSeminorm W (r - (A * Z).toEuclideanLin y') = ‖rW - B.toEuclideanLin y'‖ := by
    rw [weightedSeminorm_apply, map_sub, ← toEuclideanLin_mul, ← Matrix.mul_assoc]
  have hnorm : Bᴴ.toEuclideanLin res = 0 ↔ (Bᴴ * B).toEuclideanLin y = Bᴴ.toEuclideanLin rW := by
    rw [show res = rW - B.toEuclideanLin y from rfl, map_sub, ← toEuclideanLin_mul Bᴴ B y,
      sub_eq_zero, eq_comm]
  rw [isQuasiMinimizer_iff, ← hnorm]; constructor
  · intro hmin
    let z : EuclideanSpace 𝕜 (Fin k) := Bᴴ.toEuclideanLin res
    let denom : ℝ := ‖B.toEuclideanLin z‖ ^ 2 + 1
    let t : ℝ := ‖z‖ ^ 2 / denom
    have hd : 0 < denom := by positivity
    have hle := hmin (y + (t : 𝕜) • z)
    rw [hrew, hrew] at hle
    change ‖res‖ ≤ ‖rW - B.toEuclideanLin (y + (t : 𝕜) • z)‖ at hle
    have hexp : rW - B.toEuclideanLin (y + (t : 𝕜) • z) =
        res - (t : 𝕜) • B.toEuclideanLin z := by rw [map_add, map_smul]; simp only [res]; abel
    rw [hexp] at hle
    have hsq := sq_le_sq' (by linarith [norm_nonneg res]) hle
    rw [norm_sub_sq (𝕜 := 𝕜) res ((t : 𝕜) • B.toEuclideanLin z), inner_smul_right,
      inner_toEuclideanLin_eq_conjTranspose, show Bᴴ.toEuclideanLin res = z from rfl,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re,
      norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity : 0 ≤ t), mul_pow] at hsq
    have hquad : 2 * t * ‖z‖ ^ 2 ≤ t ^ 2 * ‖B.toEuclideanLin z‖ ^ 2 := by linarith
    have htd : t * denom = ‖z‖ ^ 2 := by simp [t, denom]; field_simp [hd.ne']
    have hle0 : t * ‖z‖ ^ 2 ≤ 0 := by
      have hle_denom : ‖B.toEuclideanLin z‖ ^ 2 ≤ denom := le_add_of_nonneg_right zero_le_one
      have hstep := hquad.trans (mul_le_mul_of_nonneg_left hle_denom (sq_nonneg t))
      rw [show t ^ 2 * denom = t * (t * denom) by ring, htd] at hstep; linarith
    have hz4 : ‖z‖ ^ 4 ≤ 0 := by
      have h1 : ‖z‖ ^ 4 / denom ≤ 0 := by
        rwa [show t * ‖z‖ ^ 2 = ‖z‖ ^ 4 / denom by simp [t]; ring] at hle0
      have h2 := mul_le_mul_of_nonneg_right h1 hd.le
      rwa [div_mul_cancel₀ _ hd.ne', zero_mul] at h2
    exact norm_eq_zero.mp (by
      by_contra h
      exact absurd (pow_pos (lt_of_le_of_ne (norm_nonneg z) (Ne.symm h)) 4) (not_lt.mpr hz4))
  · intro hres0 y'; rw [hrew, hrew]
    have horth : ⟪res, B.toEuclideanLin (y - y')⟫_𝕜 = 0 := by
      rw [inner_toEuclideanLin_eq_conjTranspose, hres0, inner_zero_left]
    rw [show rW - B.toEuclideanLin y' = res + B.toEuclideanLin (y - y') by
      rw [map_sub]; simp only [res]; abel]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- Every Petrov–Galerkin solution is a quasi-minimizer (`eq:petrov-galerkin` implies
`eq:leastsq-alt`). -/
theorem IsPetrovGalerkinSol.isQuasiMinimizer {n m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {W : Matrix (Fin n) (Fin m) 𝕜}
    {Z : Matrix (Fin n) (Fin k) 𝕜} {r : EuclideanSpace 𝕜 (Fin n)}
    {y : EuclideanSpace 𝕜 (Fin k)} (hpg : IsPetrovGalerkinSol A W Z r y) :
    IsQuasiMinimizer A W Z r y :=
  isQuasiMinimizer_iff_normal_eq.mpr (by rw [toEuclideanLin_mul, isPetrovGalerkinSol_iff.mp hpg])

/-- **Weighted seminorm $\sqrt{k}$ bound**: if `W` has unit columns,
`weightedSeminorm W v ≤ Real.sqrt k * ‖v‖`. -/
theorem weightedSeminorm_le_sqrt_mul_norm_of_norm_col_eq_one {n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {W : Matrix (Fin n) (Fin k) 𝕜}
    (hW : ∀ j : Fin k, ‖WithLp.toLp 2 (W.col j)‖ = 1) (v : EuclideanSpace 𝕜 (Fin n)) :
    weightedSeminorm W v ≤ Real.sqrt k * ‖v‖ := by
  rw [weightedSeminorm_apply, ← Real.sqrt_sq (norm_nonneg _)]
  have hsq : ‖Wᴴ.toEuclideanLin v‖ ^ 2 ≤ (k : ℝ) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin k, ‖(Wᴴ.toEuclideanLin v).ofLp j‖ ^ 2
        ≤ ∑ _j : Fin k, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hcoord : (Wᴴ.toEuclideanLin v).ofLp j = ⟪WithLp.toLp 2 (W.col j), v⟫_𝕜 := by
            simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              Matrix.conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def,
              Matrix.col_apply, WithLp.ofLp_toLp]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          rw [hcoord]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [hW j] using norm_inner_le_norm (WithLp.toLp 2 (W.col j)) v) 2
      _ = (k : ℝ) * ‖v‖ ^ 2 := by simp
  calc Real.sqrt (‖Wᴴ.toEuclideanLin v‖ ^ 2)
      ≤ Real.sqrt ((k : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt k * ‖v‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (norm_nonneg v)]

/-- If `W` has unitary columns (`Wᴴ * W = 1`), then `weightedSeminorm W v ≤ ‖v‖`. -/
theorem weightedSeminorm_le_norm_of_isUnitaryCols {n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {W : Matrix (Fin n) (Fin k) 𝕜} (hW : W.IsUnitaryCols) (v : EuclideanSpace 𝕜 (Fin n)) :
    weightedSeminorm W v ≤ ‖v‖ := by
  rw [weightedSeminorm_apply]
  have hpyth := (cgsProj_orth_and_pythagoras hW v).2
  rw [← Real.sqrt_sq (norm_nonneg (Wᴴ.toEuclideanLin v)), ← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- If `W` has unitary columns, `weightedSeminorm W v = ‖v‖` on
`LinearMap.range W.toEuclideanLin`. -/
theorem weightedSeminorm_eq_norm_of_mem_range_of_isUnitaryCols {n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {W : Matrix (Fin n) (Fin k) 𝕜} (hW : W.IsUnitaryCols) {v : EuclideanSpace 𝕜 (Fin n)}
    (hv : v ∈ LinearMap.range W.toEuclideanLin) :
    weightedSeminorm W v = ‖v‖ := by
  rcases hv with ⟨u, rfl⟩
  rw [weightedSeminorm_apply, ← toEuclideanLin_mul, Matrix.isUnitaryCols_iff.mp hW,
    toEuclideanLin_one, norm_toEuclideanLin_eq_of_isUnitaryCols hW u]

end PetrovGalerkinAndQuasiMin

end Papers.arxiv_2303_04251
