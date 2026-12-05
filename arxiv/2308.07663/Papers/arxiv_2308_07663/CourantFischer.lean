module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v1), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07663.WeightedInner
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Courant–Fischer Min–Max Principle, Ky Fan Principle, and Eckart–Young–Mirsky Theorem

This module formalizes the general matrix singular-value theory used in Section 3.2, Section 5,
Section 6, and Appendix D of `arXiv:2308.07663v1` (*Coherent set identification via direct low rank
maximum likelihood estimation* by Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, and Péter
Koltai) under standard Lean axioms:

1. **Matrix singular values and `Matrix.rank` bridge**: `matrixSingularValues` via
   `Matrix.toEuclideanLin`, rank characterization $\sigma_k(M) = 0 \iff \mathrm{rank}(M) \le k$,
   and equivalence between `Matrix.rank` and the Euclidean range dimension.
2. **Courant–Fischer min–max principle and Ky Fan variational principles (Appendix D)**:
   explicit attainment on the dominant right-singular subspace
   $W_k^\star = \mathrm{span}(V_{\bullet 0}, \dots, V_{\bullet k})$, subspace min–max
   characterization $\sigma_k(M) = \sup_{\dim W = k + 1} \inf_{x \in W, \|x\|_2 = 1} \|M x\|_2$,
   right-singular-basis attainment of $\sum_{k < r} \sigma_k(M)$, squared-norm trace bound
   $\sum_{k < r} \|M e_k\|_2^2 \le \sum_{k < r} \sigma_k(M)^2$, and bilinear Ky Fan maximum
   principle $\max_{(f_k), (e_k)} \sum_{k < r} \langle f_k, M e_k \rangle_2 =
   \sum_{k < r} \sigma_k(M)$.
3. **Frobenius norm via singular values and Eckart–Young–Mirsky best rank-$r$ approximation
   (Section 3.2)**:
   Frobenius identity $\|M\|_F^2 = \sum_i \sigma_i(M)^2$, explicit $r$-truncated SVD
   $\widetilde{P}_{\mathrm{red}} = \sum_{k < r} \sigma_k(M) \tilde{f}_k \tilde{e}_k^\top$, rank
   identity $\mathrm{rank}(\mathrm{truncatedSVD}\,r\,M) = \min(r, \mathrm{rank}\,M)$, and
   Eckart–Young–Mirsky optimality in both Frobenius and spectral norms.

## Main declarations

- `Papers.arxiv_2308_07663.matrixSingularValues`,
  `Papers.arxiv_2308_07663.finrank_range_toEuclideanLin_eq_rank`,
  `Papers.arxiv_2308_07663.matrixSingularValues_eq_zero_iff_rank_le`
- `Papers.arxiv_2308_07663.dominantRightSingularSubspace`,
  `Papers.arxiv_2308_07663.matrixSingularValues_eq_iSup_iInf_norm`,
  `Papers.arxiv_2308_07663.sum_norm_toEuclideanLin_rightSingularBasis_eq`,
  `Papers.arxiv_2308_07663.sum_sq_norm_toEuclideanLin_orthonormal_le`,
  `Papers.arxiv_2308_07663.sum_inner_toEuclideanLin_orthonormal_le`,
  `Papers.arxiv_2308_07663.exists_orthonormal_sum_inner_toEuclideanLin_eq`
- `Papers.arxiv_2308_07663.frobenius_norm_sq_eq_sum_sq_matrixSingularValues`,
  `Papers.arxiv_2308_07663.frobenius_norm_sq_eq_sum_range_sq_matrixSingularValues_of_rank_le`
- `Papers.arxiv_2308_07663.truncatedSVD`, `Papers.arxiv_2308_07663.rank_truncatedSVD`,
  `Papers.arxiv_2308_07663.eckart_young_frobenius`,
  `Papers.arxiv_2308_07663.eckart_young_spectral`

## Source correspondence

- `\label{equ:leading_r_singular_modes}`, `\label{prob:Frobenius}` (`bibliography.tex`,
  lines 476–498): `truncatedSVD`, `rank_truncatedSVD`, `rank_truncatedSVD_eq_of_le`,
  `frobenius_norm_sub_truncatedSVD_sq`, `opNorm_sub_truncatedSVD`, `eckart_young_frobenius`,
  `eckart_young_spectral`.
- `\label{thm:Courant_Fischer_singular_values_version}`,
  `\label{equ:min_max_thm_singular_values_our_version}`
  (`bibliography.tex`, lines 2131–2189): `dominantRightSingularSubspace`,
  `finrank_dominantRightSingularSubspace`,
  `matrixSingularValues_le_norm_on_dominantRightSingularSubspace`,
  `exists_unit_norm_toEuclideanLin_le_matrixSingularValues`,
  `exists_submodule_forall_unit_matrixSingularValues_le_norm`,
  `matrixSingularValues_eq_iSup_iInf_norm`, `sum_norm_toEuclideanLin_rightSingularBasis_eq`,
  `sum_sq_norm_toEuclideanLin_orthonormal_le`, `sum_inner_toEuclideanLin_orthonormal_le`,
  `exists_orthonormal_sum_inner_toEuclideanLin_eq`.

## Formalization Notes

- See `Papers.arxiv_2308_07663.CoherenceSVD` for the positive-count-matrix counterexample to the
  unsquared single-family sum in `\label{equ:min_max_thm_singular_values_our_version}`; this module
  proves the right-singular-vector attainment, squared-norm trace bound, and bilinear Ky Fan
  maximum principle.
-/

public section

namespace Papers.arxiv_2308_07663

open Function Matrix Real BigOperators NNReal
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-! ### 1. Matrix singular values and `Matrix.rank` bridge -/

/-- Nonincreasingly ordered singular values $\sigma_i(M)$ of a real matrix
$M \in \mathbb{R}^{m \times n}$ viewed as a linear map between Euclidean spaces. -/
noncomputable def matrixSingularValues (M : Matrix m n ℝ) : ℕ →₀ ℝ :=
  (Matrix.toEuclideanLin M).singularValues

theorem matrixSingularValues_def (M : Matrix m n ℝ) :
    matrixSingularValues M = (Matrix.toEuclideanLin M).singularValues := by
  unfold matrixSingularValues; rfl

theorem matrixSingularValues_nonneg (M : Matrix m n ℝ) (k : ℕ) :
    0 ≤ matrixSingularValues M k :=
  (Matrix.toEuclideanLin M).singularValues_nonneg k

theorem matrixSingularValues_antitone (M : Matrix m n ℝ) :
    Antitone (matrixSingularValues M) :=
  (Matrix.toEuclideanLin M).singularValues_antitone

omit [Fintype m] in
/-- The Euclidean range dimension of `Matrix.toEuclideanLin M` equals `M.rank`. -/
theorem finrank_range_toEuclideanLin_eq_rank (M : Matrix m n ℝ) :
    Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin M)) = M.rank := by
  rw [Matrix.rank]
  have hcomp : Matrix.toEuclideanLin M =
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ
        (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap := by
    ext x i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct]
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

/-- Singular value $\sigma_k(M)$ vanishes if and only if $M.\mathrm{rank} \le k$. -/
theorem matrixSingularValues_eq_zero_iff_rank_le (M : Matrix m n ℝ) {k : ℕ} :
    matrixSingularValues M k = 0 ↔ M.rank ≤ k := by
  rw [matrixSingularValues_def,
    (Matrix.toEuclideanLin M).singularValues_eq_zero_iff_le_finrank_range,
    finrank_range_toEuclideanLin_eq_rank]

/-! ### 2. Courant–Fischer min–max principle and Ky Fan variational principles -/

/-- The $(k + 1)$-dimensional dominant right-singular subspace
$W_k^\star = \mathrm{span}(V_{\bullet 0}, \dots, V_{\bullet k}) \le \mathbb{R}^n$. -/
noncomputable def dominantRightSingularSubspace (M : Matrix m n ℝ) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ n) :=
  (Matrix.toEuclideanLin M).rightSingularBasis.spanIndices
    ↑({j : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) | (j : ℕ) < k + 1} : Finset _)

theorem dominantRightSingularSubspace_def (M : Matrix m n ℝ) (k : ℕ) :
    dominantRightSingularSubspace M k =
      (Matrix.toEuclideanLin M).rightSingularBasis.spanIndices
        ↑({j : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) | (j : ℕ) < k + 1} : Finset _) := by
  unfold dominantRightSingularSubspace; rfl

/-- For $k < |n|$, `dominantRightSingularSubspace M k` has dimension $k + 1$. -/
theorem finrank_dominantRightSingularSubspace (M : Matrix m n ℝ) {k : ℕ}
    (hk : k < Fintype.card n) :
    Module.finrank ℝ (dominantRightSingularSubspace M k) = k + 1 := by
  rw [dominantRightSingularSubspace_def, OrthonormalBasis.finrank_spanIndices,
    Fin.card_filter_val_lt, finrank_euclideanSpace, min_eq_right (Nat.succ_le_of_lt hk)]

/-- Every vector $x$ in `dominantRightSingularSubspace M k` satisfies
$\sigma_k(M) \|x\|_2 \le \|M x\|_2$, with equality at the $k$-th right singular vector. -/
theorem matrixSingularValues_le_norm_on_dominantRightSingularSubspace (M : Matrix m n ℝ)
    {k : ℕ} (hk : k < Fintype.card n) :
    (∀ x ∈ dominantRightSingularSubspace M k, ‖x‖ = 1 →
      matrixSingularValues M k ≤ ‖(Matrix.toEuclideanLin M) x‖) ∧
    let v := (Matrix.toEuclideanLin M).rightSingularBasis
      ⟨k, by rwa [finrank_euclideanSpace]⟩
    v ∈ dominantRightSingularSubspace M k ∧ ‖v‖ = 1 ∧
      ‖(Matrix.toEuclideanLin M) v‖ = matrixSingularValues M k := by
  set T := Matrix.toEuclideanLin M
  refine ⟨fun x hx hx1 ↦ ?_, ?_⟩
  · rw [dominantRightSingularSubspace_def] at hx
    have hx' : x ∈ T.rightSingularBasis.spanIndices {j | (j : ℕ) ≤ k} :=
      T.rightSingularBasis.spanIndices_mono
        (fun j hj ↦ by simpa [Nat.lt_succ_iff] using hj) hx
    have h := T.singularValues_mul_norm_le_norm_apply hx'
    rwa [hx1, mul_one, ← matrixSingularValues_def] at h
  · dsimp only
    set idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
      ⟨k, by rwa [finrank_euclideanSpace]⟩
    refine ⟨?_, T.rightSingularBasis.orthonormal.1 idx, ?_⟩
    · rw [dominantRightSingularSubspace_def]
      exact T.rightSingularBasis.mem_spanIndices_of_mem (by simp [idx])
    · rw [T.norm_apply_rightSingularBasis idx, matrixSingularValues_def]

/-- Courant–Fischer upper bound: on any $(k + 1)$-dimensional subspace $W \le \mathbb{R}^n$
($k < |n|$), there exists a unit vector $x \in W$ with $\|M x\|_2 \le \sigma_k(M)$. -/
theorem exists_unit_norm_toEuclideanLin_le_matrixSingularValues
    (M : Matrix m n ℝ) {k : ℕ} (hk : k < Fintype.card n)
    (W : Submodule ℝ (EuclideanSpace ℝ n)) (hW : Module.finrank ℝ W = k + 1) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ ‖(Matrix.toEuclideanLin M) x‖ ≤ matrixSingularValues M k := by
  set T := Matrix.toEuclideanLin M
  have hT := T.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  obtain ⟨x, hxW, hx1, hxle⟩ :=
    hT.exists_unit_vector_re_inner_le_eigenvalue hn ⟨k, hk⟩ W hW
  refine ⟨x, hxW, hx1, ?_⟩
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    RCLike.re_to_real, ← T.sq_singularValues_of_lt hn hk] at hxle
  rw [matrixSingularValues_def]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (T.singularValues_nonneg k) two_ne_zero).mp hxle

/-- Courant–Fischer lower bound and attainment via `dominantRightSingularSubspace M k`. -/
theorem exists_submodule_forall_unit_matrixSingularValues_le_norm
    (M : Matrix m n ℝ) {k : ℕ} (hk : k < Fintype.card n) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ n),
      Module.finrank ℝ W = k + 1 ∧
        (∀ x ∈ W, ‖x‖ = 1 → matrixSingularValues M k ≤ ‖(Matrix.toEuclideanLin M) x‖) ∧
        ∃ x ∈ W, ‖x‖ = 1 ∧ ‖(Matrix.toEuclideanLin M) x‖ = matrixSingularValues M k := by
  obtain ⟨hlow, hvW, hv1, hvnorm⟩ :=
    matrixSingularValues_le_norm_on_dominantRightSingularSubspace M hk
  exact ⟨dominantRightSingularSubspace M k, finrank_dominantRightSingularSubspace M hk, hlow,
    _, hvW, hv1, hvnorm⟩

/-- Courant–Fischer min–max theorem for matrix singular values: for $k < |n|$,
$\sigma_k(M) = \sup_{\dim W = k + 1} \inf_{x \in W, \|x\|_2 = 1} \|M x\|_2$. -/
theorem matrixSingularValues_eq_iSup_iInf_norm
    (M : Matrix m n ℝ) {k : ℕ} (hk : k < Fintype.card n) :
    matrixSingularValues M k =
      ⨆ W : {W : Submodule ℝ (EuclideanSpace ℝ n) // Module.finrank ℝ W = k + 1},
        ⨅ x : {x : EuclideanSpace ℝ n //
            x ∈ (W : Submodule ℝ (EuclideanSpace ℝ n)) ∧ ‖x‖ = 1},
          ‖(Matrix.toEuclideanLin M) (x : EuclideanSpace ℝ n)‖ := by
  set T := Matrix.toEuclideanLin M
  have hbddB : ∀ W : {W : Submodule ℝ (EuclideanSpace ℝ n) // Module.finrank ℝ W = k + 1},
      BddBelow (Set.range fun x : {x : EuclideanSpace ℝ n //
          x ∈ (W : Submodule ℝ (EuclideanSpace ℝ n)) ∧ ‖x‖ = 1} ↦
        ‖T (x : EuclideanSpace ℝ n)‖) := fun _ ↦
    ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
  have hupper : ∀ W : {W : Submodule ℝ (EuclideanSpace ℝ n) // Module.finrank ℝ W = k + 1},
      (⨅ x : {x : EuclideanSpace ℝ n //
          x ∈ (W : Submodule ℝ (EuclideanSpace ℝ n)) ∧ ‖x‖ = 1},
        ‖T (x : EuclideanSpace ℝ n)‖) ≤ matrixSingularValues M k := fun W ↦ by
    obtain ⟨x, hxW, hx1, hxle⟩ :=
      exists_unit_norm_toEuclideanLin_le_matrixSingularValues M hk W.1 W.2
    exact (ciInf_le (hbddB W) ⟨x, hxW, hx1⟩).trans hxle
  obtain ⟨W₀, hW₀dim, hW₀low, x₀, hx₀W, hx₀1, -⟩ :=
    exists_submodule_forall_unit_matrixSingularValues_le_norm M hk
  have : Nonempty {W : Submodule ℝ (EuclideanSpace ℝ n) // Module.finrank ℝ W = k + 1} :=
    ⟨⟨W₀, hW₀dim⟩⟩
  refine le_antisymm ?_ (ciSup_le hupper)
  have hlow : matrixSingularValues M k ≤
      ⨅ x : {x : EuclideanSpace ℝ n //
          x ∈ ((⟨W₀, hW₀dim⟩ :
            {W : Submodule ℝ (EuclideanSpace ℝ n) // Module.finrank ℝ W = k + 1}) :
              Submodule ℝ (EuclideanSpace ℝ n)) ∧ ‖x‖ = 1},
        ‖T (x : EuclideanSpace ℝ n)‖ := by
    have : Nonempty {x : EuclideanSpace ℝ n // x ∈ W₀ ∧ ‖x‖ = 1} := ⟨⟨x₀, hx₀W, hx₀1⟩⟩
    exact le_ciInf fun x ↦ hW₀low _ x.2.1 x.2.2
  have hbddA : BddAbove (Set.range
      fun W : {W : Submodule ℝ (EuclideanSpace ℝ n) // Module.finrank ℝ W = k + 1} ↦
        ⨅ x : {x : EuclideanSpace ℝ n //
            x ∈ (W : Submodule ℝ (EuclideanSpace ℝ n)) ∧ ‖x‖ = 1},
          ‖T (x : EuclideanSpace ℝ n)‖) :=
    ⟨matrixSingularValues M k, by rintro _ ⟨W, rfl⟩; exact hupper W⟩
  exact hlow.trans (le_ciSup hbddA ⟨W₀, hW₀dim⟩)

/-- Summing $\|M v_k\|_2$ over the first $r$ vectors of the right singular basis of $M$
($r \le |n|$) recovers $\sum_{k < r} \sigma_k(M)$. -/
theorem sum_norm_toEuclideanLin_rightSingularBasis_eq
    (M : Matrix m n ℝ) {r : ℕ} (hr : r ≤ Fintype.card n) :
    ∑ k : Fin r,
      ‖(Matrix.toEuclideanLin M)
        ((Matrix.toEuclideanLin M).rightSingularBasis
          (Fin.castLE (by rw [finrank_euclideanSpace]; exact hr) k))‖ =
      ∑ k ∈ Finset.range r, matrixSingularValues M k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [matrixSingularValues_def]

/-- Squared-norm orthonormal sum bound: for any orthonormal family
$e : \mathrm{Fin}\,r \to \mathbb{R}^n$, $\sum_{k < r} \|M e_k\|_2^2 \le
\sum_{k < r} \sigma_k(M)^2$. -/
theorem sum_sq_norm_toEuclideanLin_orthonormal_le
    (M : Matrix m n ℝ) {r : ℕ} {e : Fin r → EuclideanSpace ℝ n} (he : Orthonormal ℝ e) :
    ∑ k : Fin r, ‖(Matrix.toEuclideanLin M) (e k)‖ ^ 2 ≤
      ∑ k ∈ Finset.range r, (matrixSingularValues M k) ^ 2 := by
  set T := Matrix.toEuclideanLin M
  have hT := T.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  have hsum : ∑ k : Fin r, ‖T (e k)‖ ^ 2 =
      ∑ k : Fin r, RCLike.re ⟪(LinearMap.adjoint T ∘ₗ T) (e k), e k⟫_ℝ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
      RCLike.re_to_real]
  rw [hsum]
  refine (hT.sum_re_inner_apply_self_le_sum_eigenvalues hn he).trans ?_
  rw [Fintype.card_fin]
  have heig : ∀ j : Fin (Fintype.card n),
      hT.eigenvalues hn j = (matrixSingularValues M j) ^ 2 := fun j ↦ by
    rw [matrixSingularValues_def]
    exact (T.sq_singularValues_of_lt hn j.isLt).symm
  simp_rw [heig]
  rw [Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j < r then (matrixSingularValues M j) ^ 2 else 0),
    ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
  intro j hj
  rw [Finset.mem_filter, Finset.mem_range] at hj
  exact Finset.mem_range.mpr hj.2

/-- Ky Fan's maximum principle (upper bound): for orthonormal families
$f : \mathrm{Fin}\,r \to \mathbb{R}^m$ and $e : \mathrm{Fin}\,r \to \mathbb{R}^n$,
$\sum_{k < r} \langle f_k, M e_k \rangle_2 \le \sum_{k < r} \sigma_k(M)$. -/
theorem sum_inner_toEuclideanLin_orthonormal_le
    (M : Matrix m n ℝ) {r : ℕ} {f : Fin r → EuclideanSpace ℝ m}
    {e : Fin r → EuclideanSpace ℝ n} (hf : Orthonormal ℝ f) (he : Orthonormal ℝ e) :
    ∑ k : Fin r, ⟪f k, (Matrix.toEuclideanLin M) (e k)⟫_ℝ ≤
      ∑ k ∈ Finset.range r, matrixSingularValues M k := by
  simpa [LinearMap.kyFanSum_def, matrixSingularValues_def] using
    (Matrix.toEuclideanLin M).sum_re_inner_apply_le_kyFanSum f e hf he

/-- Ky Fan's maximum principle (attainment): for $r \le |m|$ and $r \le |n|$, there exist
orthonormal families $f$ and $e$ attaining
$\sum_{k < r} \langle f_k, M e_k \rangle_2 = \sum_{k < r} \sigma_k(M)$. -/
theorem exists_orthonormal_sum_inner_toEuclideanLin_eq
    (M : Matrix m n ℝ) {r : ℕ} (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n) :
    ∃ (f : Fin r → EuclideanSpace ℝ m) (e : Fin r → EuclideanSpace ℝ n),
      Orthonormal ℝ f ∧ Orthonormal ℝ e ∧
        ∑ k : Fin r, ⟪f k, (Matrix.toEuclideanLin M) (e k)⟫_ℝ =
          ∑ k ∈ Finset.range r, matrixSingularValues M k := by
  have hm : r ≤ Module.finrank ℝ (EuclideanSpace ℝ m) := by rwa [finrank_euclideanSpace]
  have hn : r ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := by rwa [finrank_euclideanSpace]
  simpa [LinearMap.kyFanSum_def, matrixSingularValues_def] using
    (Matrix.toEuclideanLin M).exists_orthonormal_sum_inner_eq_kyFanSum hn hm

/-! ### 3. Frobenius norm via singular values and Eckart–Young–Mirsky theorem -/

/-- The canonical Frobenius matrix norm `‖M‖` equals the Frobenius seminorm of
`Matrix.toEuclideanLin M`. -/
theorem frobenius_norm_eq_frobenius_toEuclideanLin (M : Matrix m n ℝ) :
    ‖M‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin M) := by
  have hmat : (Matrix.toEuclideanLin M).toMatrix
      (EuclideanSpace.basisFun n ℝ).toBasis (EuclideanSpace.basisFun m ℝ).toBasis = M := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have h := LinearMap.frobenius_norm_toMatrix (Matrix.toEuclideanLin M)
    (EuclideanSpace.basisFun n ℝ) (EuclideanSpace.basisFun m ℝ)
  rwa [hmat] at h

/-- The squared Frobenius norm of $M \in \mathbb{R}^{m \times n}$ equals the sum of its squared
singular values: $\|M\|_F^2 = \sum_{i < |n|} \sigma_i(M)^2$. -/
theorem frobenius_norm_sq_eq_sum_sq_matrixSingularValues (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i ∈ Finset.range (Fintype.card n), (matrixSingularValues M i) ^ 2 := by
  rw [frobenius_norm_eq_frobenius_toEuclideanLin,
    LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
    Fin.sum_univ_eq_sum_range (fun i ↦ (Matrix.toEuclideanLin M).singularValues i ^ 2),
    finrank_euclideanSpace, matrixSingularValues_def]

/-- The squared Frobenius norm of $M$ equals the finitely supported sum of all squared singular
values of $M$. -/
theorem frobenius_norm_sq_eq_finsuppSum_sq_matrixSingularValues (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = (matrixSingularValues M).sum fun _ s ↦ s ^ 2 := by
  rw [frobenius_norm_eq_frobenius_toEuclideanLin,
    LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
    (Matrix.toEuclideanLin M).sum_fin_singularValues (· ^ 2) (by simp),
    matrixSingularValues_def]

/-- If $\mathrm{rank}(M) \le r$, then $\|M\|_F^2 = \sum_{i < r} \sigma_i(M)^2$. -/
theorem frobenius_norm_sq_eq_sum_range_sq_matrixSingularValues_of_rank_le
    (M : Matrix m n ℝ) {r : ℕ} (hr : M.rank ≤ r) :
    ‖M‖ ^ 2 = ∑ i ∈ Finset.range r, (matrixSingularValues M i) ^ 2 := by
  rw [← finrank_range_toEuclideanLin_eq_rank] at hr
  rw [frobenius_norm_sq_eq_finsuppSum_sq_matrixSingularValues,
    Finsupp.sum_of_support_subset (s := Finset.range r) _
      (by rw [matrixSingularValues_def, (Matrix.toEuclideanLin M).support_singularValues];
          exact Finset.range_subset_range.mpr hr) _ (fun _ _ ↦ by simp)]

/-- Explicit $r$-truncated singular value decomposition
$\widetilde{P}_{\mathrm{red}} = \sum_{k < r} \sigma_k(M) \tilde{f}_k \tilde{e}_k^\top$ of
$M \in \mathbb{R}^{m \times n}$. -/
noncomputable def truncatedSVD (r : ℕ) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  ∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
    if (k : ℕ) < r then
      matrixSingularValues M k •
        Matrix.vecMulVec ((Matrix.toEuclideanLin M).leftSingularVector k).ofLp
          ((Matrix.toEuclideanLin M).rightSingularBasis k).ofLp
    else 0

theorem truncatedSVD_def (r : ℕ) (M : Matrix m n ℝ) :
    truncatedSVD r M =
      ∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
        if (k : ℕ) < r then
          matrixSingularValues M k •
            Matrix.vecMulVec ((Matrix.toEuclideanLin M).leftSingularVector k).ofLp
              ((Matrix.toEuclideanLin M).rightSingularBasis k).ofLp
        else 0 := by
  unfold truncatedSVD; rfl

omit [Fintype m] in
private theorem toEuclideanLin_vecMulVec_apply (u : EuclideanSpace ℝ m)
    (v w : EuclideanSpace ℝ n) :
    (Matrix.toEuclideanLin (Matrix.vecMulVec u.ofLp v.ofLp)) w = ⟪v, w⟫_ℝ • u := by
  ext i
  change ((Matrix.vecMulVec u.ofLp v.ofLp).mulVec w.ofLp) i = (⟪v, w⟫_ℝ • u).ofLp i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `truncatedSVD r M` on the $j$-th right singular basis vector of $M$: it preserves
$M v_j$ for $j < r$ and annihilates $v_j$ for $r \le j$. -/
theorem toEuclideanLin_truncatedSVD_rightSingularBasis (r : ℕ) (M : Matrix m n ℝ)
    (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ n))) :
    (Matrix.toEuclideanLin (truncatedSVD r M)) ((Matrix.toEuclideanLin M).rightSingularBasis j) =
      if (j : ℕ) < r then
        (Matrix.toEuclideanLin M) ((Matrix.toEuclideanLin M).rightSingularBasis j)
      else 0 := by
  set T := Matrix.toEuclideanLin M
  rw [truncatedSVD_def, map_sum, LinearMap.sum_apply]
  have hterm : ∀ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
      (Matrix.toEuclideanLin
        (if (k : ℕ) < r then
          matrixSingularValues M k •
            Matrix.vecMulVec (T.leftSingularVector k).ofLp (T.rightSingularBasis k).ofLp
        else 0)) (T.rightSingularBasis j) =
        if k = j then
          (if (j : ℕ) < r then T (T.rightSingularBasis j) else 0)
        else 0 := fun k ↦ by
    by_cases hkr : (k : ℕ) < r
    · simp only [hkr, ↓reduceIte, map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec_apply,
        orthonormal_iff_ite.mp T.rightSingularBasis.orthonormal k j]
      by_cases hkj : k = j
      · subst hkj
        simp only [hkr, ↓reduceIte, one_smul, matrixSingularValues_def, T.apply_rightSingularBasis]
        rfl
      · simp [hkj]
    · by_cases hkj : k = j
      · subst hkj; simp [hkr]
      · simp [hkr, hkj]
  change (∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)), (Matrix.toEuclideanLin
      (if (k : ℕ) < r then
        matrixSingularValues M k •
          Matrix.vecMulVec (T.leftSingularVector k).ofLp (T.rightSingularBasis k).ofLp
      else 0)) (T.rightSingularBasis j)) =
    if (j : ℕ) < r then T (T.rightSingularBasis j) else 0
  simp_rw [hterm]
  simp

/-- Linear-operator factorization of `truncatedSVD r M` as $M$ precomposed with orthogonal
projection onto the span of the first $r$ right singular vectors. -/
theorem toEuclideanLin_truncatedSVD_eq_comp_starProjection (r : ℕ) (M : Matrix m n ℝ) :
    Matrix.toEuclideanLin (truncatedSVD r M) =
      (Matrix.toEuclideanLin M) ∘ₗ
        ((Matrix.toEuclideanLin M).rightSingularBasis.spanIndices
          ↑({k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) | (k : ℕ) < r} :
            Finset _)).starProjection.toLinearMap := by
  set T := Matrix.toEuclideanLin M
  set V := T.rightSingularBasis.spanIndices
    ↑({k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) | (k : ℕ) < r} : Finset _)
  refine T.rightSingularBasis.toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  change (Matrix.toEuclideanLin (truncatedSVD r M))
      ((Matrix.toEuclideanLin M).rightSingularBasis j) =
    T (V.starProjection (T.rightSingularBasis j))
  rw [toEuclideanLin_truncatedSVD_rightSingularBasis]
  by_cases hj : (j : ℕ) < r
  · have hmem : T.rightSingularBasis j ∈ V :=
      T.rightSingularBasis.mem_spanIndices_of_mem (by simp [hj])
    simp only [hj, ↓reduceIte, Submodule.starProjection_eq_self_iff.mpr hmem]
    rfl
  · have horth : T.rightSingularBasis j ∈ Vᗮ := by
      rw [T.rightSingularBasis.orthogonal_spanIndices]
      exact T.rightSingularBasis.mem_spanIndices_of_mem (by simp [hj])
    have hproj : V.starProjection (T.rightSingularBasis j) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff V).2 horth
    simp only [hj, ↓reduceIte, hproj, map_zero]

/-- Singular values of `truncatedSVD r M`: $\sigma_k(\mathrm{truncatedSVD}\,r\,M)$ equals
$\sigma_k(M)$ for $k < r$ and $0$ for $r \le k$. -/
theorem matrixSingularValues_truncatedSVD (r : ℕ) (M : Matrix m n ℝ) (k : ℕ) :
    matrixSingularValues (truncatedSVD r M) k =
      if k < r then matrixSingularValues M k else 0 := by
  set T := Matrix.toEuclideanLin M
  set T_r := Matrix.toEuclideanLin (truncatedSVD r M)
  rcases lt_or_ge k (Module.finrank ℝ (EuclideanSpace ℝ n)) with hkn | hkn
  · have heig : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
        (LinearMap.adjoint T_r ∘ₗ T_r) (T.rightSingularBasis j) =
          (if (j : ℕ) < r then (T.singularValues j) ^ 2 else 0) • T.rightSingularBasis j :=
      fun j ↦ by
        refine ext_inner_right ℝ fun y ↦ ?_
        have hbasis : ∀ l : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
            ⟪(LinearMap.adjoint T_r ∘ₗ T_r) (T.rightSingularBasis j), T.rightSingularBasis l⟫_ℝ =
              ⟪(if (j : ℕ) < r then (T.singularValues j) ^ 2 else 0) • T.rightSingularBasis j,
                T.rightSingularBasis l⟫_ℝ := fun l ↦ by
          rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
          change ⟪(Matrix.toEuclideanLin (truncatedSVD r M))
              ((Matrix.toEuclideanLin M).rightSingularBasis j),
            (Matrix.toEuclideanLin (truncatedSVD r M))
              ((Matrix.toEuclideanLin M).rightSingularBasis l)⟫_ℝ = _
          rw [toEuclideanLin_truncatedSVD_rightSingularBasis,
            toEuclideanLin_truncatedSVD_rightSingularBasis, inner_smul_left, RCLike.conj_to_real]
          by_cases hj : (j : ℕ) < r
          · by_cases hl : (l : ℕ) < r
            · simp only [hj, hl, ↓reduceIte]
              simpa using T.inner_apply_rightSingularBasis j (T.rightSingularBasis l)
            · have hjl : j ≠ l := fun h ↦ hl (h ▸ hj)
              simp [hj, hl, T.rightSingularBasis.orthonormal.2 hjl]
          · simp [hj]
        rw [← T.rightSingularBasis.sum_repr y, inner_sum, inner_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [inner_smul_right, inner_smul_right, hbasis l]
    have hant : Antitone fun j : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) ↦
        if (j : ℕ) < r then (T.singularValues j) ^ 2 else 0 := fun j₁ j₂ hle ↦ by
      change (if (j₂ : ℕ) < r then (T.singularValues j₂) ^ 2 else 0) ≤
        if (j₁ : ℕ) < r then (T.singularValues j₁) ^ 2 else 0
      by_cases hj2 : (j₂ : ℕ) < r
      · have hj1 : (j₁ : ℕ) < r := lt_of_le_of_lt hle hj2
        simp only [hj2, hj1, ↓reduceIte]
        exact T.sq_singularValues_antitone hle
      · simp only [hj2, ↓reduceIte]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    have hsq := T_r.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      T.rightSingularBasis hant heig ⟨k, hkn⟩
    change T_r.singularValues k = if k < r then T.singularValues k else 0
    by_cases hkr : k < r
    · simp only [hkr, ↓reduceIte] at hsq ⊢
      exact (sq_eq_sq₀ (T_r.singularValues_nonneg k) (T.singularValues_nonneg k)).mp hsq
    · simp only [hkr, ↓reduceIte] at hsq ⊢
      exact sq_eq_zero_iff.mp hsq
  · rw [matrixSingularValues_def, matrixSingularValues_def, T_r.singularValues_of_finrank_le hkn,
      T.singularValues_of_finrank_le hkn, ite_self]

/-- The rank of `truncatedSVD r M` equals $\min(r, \mathrm{rank}\,M)$. -/
theorem rank_truncatedSVD (r : ℕ) (M : Matrix m n ℝ) :
    (truncatedSVD r M).rank = min r M.rank := by
  rcases le_or_gt r M.rank with hle | hgt
  · rw [min_eq_left hle]
    have hle' : (truncatedSVD r M).rank ≤ r := by
      rw [← matrixSingularValues_eq_zero_iff_rank_le, matrixSingularValues_truncatedSVD]
      simp
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · omega
    · have hnot : ¬ ((truncatedSVD r M).rank ≤ r - 1) := by
        rw [← matrixSingularValues_eq_zero_iff_rank_le, matrixSingularValues_truncatedSVD]
        have hlt : r - 1 < r := Nat.sub_lt hrpos Nat.one_pos
        simp only [hlt, ↓reduceIte, matrixSingularValues_eq_zero_iff_rank_le]
        omega
      omega
  · rw [min_eq_right (le_of_lt hgt)]
    have hle' : (truncatedSVD r M).rank ≤ M.rank := by
      rw [← matrixSingularValues_eq_zero_iff_rank_le, matrixSingularValues_truncatedSVD,
        (matrixSingularValues_eq_zero_iff_rank_le M).mpr le_rfl, ite_self]
    rcases Nat.eq_zero_or_pos M.rank with h0 | hmpos
    · omega
    · have hnot : ¬ ((truncatedSVD r M).rank ≤ M.rank - 1) := by
        rw [← matrixSingularValues_eq_zero_iff_rank_le, matrixSingularValues_truncatedSVD]
        have hlt : M.rank - 1 < r := lt_of_le_of_lt (Nat.sub_le _ _) hgt
        simp only [hlt, ↓reduceIte, matrixSingularValues_eq_zero_iff_rank_le]
        omega
      omega

/-- The rank of `truncatedSVD r M` is at most $r$. -/
theorem rank_truncatedSVD_le (r : ℕ) (M : Matrix m n ℝ) : (truncatedSVD r M).rank ≤ r := by
  rw [rank_truncatedSVD]; exact min_le_left _ _

/-- When $r \le \mathrm{rank}\,M$, `truncatedSVD r M` has exact rank $r$. -/
theorem rank_truncatedSVD_eq_of_le (M : Matrix m n ℝ) {r : ℕ} (hr : r ≤ M.rank) :
    (truncatedSVD r M).rank = r := by
  rw [rank_truncatedSVD, min_eq_left hr]

/-- Exact squared Frobenius approximation error of `truncatedSVD r M`:
$\|M - \mathrm{truncatedSVD}\,r\,M\|_F^2 = \sum_{j = r}^{|n| - 1} \sigma_j(M)^2$. -/
theorem frobenius_norm_sub_truncatedSVD_sq (r : ℕ) (M : Matrix m n ℝ) :
    ‖M - truncatedSVD r M‖ ^ 2 =
      ∑ j ∈ Finset.Ico r (Fintype.card n), (matrixSingularValues M j) ^ 2 := by
  set T := Matrix.toEuclideanLin M
  set T_r := Matrix.toEuclideanLin (truncatedSVD r M)
  rw [frobenius_norm_eq_frobenius_toEuclideanLin, map_sub,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply T.rightSingularBasis]
  have hterm : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
      ‖(T - T_r) (T.rightSingularBasis j)‖ ^ 2 =
        if (j : ℕ) < r then 0 else (matrixSingularValues M j) ^ 2 := fun j ↦ by
    rw [LinearMap.sub_apply]
    change ‖T (T.rightSingularBasis j) -
        (Matrix.toEuclideanLin (truncatedSVD r M))
          ((Matrix.toEuclideanLin M).rightSingularBasis j)‖ ^ 2 = _
    rw [toEuclideanLin_truncatedSVD_rightSingularBasis]
    by_cases hj : (j : ℕ) < r
    · simp only [hj, ↓reduceIte]
      change ‖T (T.rightSingularBasis j) - T (T.rightSingularBasis j)‖ ^ 2 = 0
      simp
    · simp only [hj, ↓reduceIte, sub_zero, T.norm_apply_rightSingularBasis,
        matrixSingularValues_def]
      rfl
  change (∑ j, ‖(T - T_r) (T.rightSingularBasis j)‖ ^ 2) = _
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j < r then 0 else (matrixSingularValues M j) ^ 2),
    finrank_euclideanSpace]
  rcases le_or_gt r (Fintype.card n) with hrn | hrn
  · rw [← Finset.sum_range_add_sum_Ico _ hrn]
    have hzero : ∑ j ∈ Finset.range r,
        (if j < r then (0 : ℝ) else (matrixSingularValues M j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_range.mp hj]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hge : ¬ j < r := not_lt.mpr (Finset.mem_Ico.mp hj).1
    simp [hge]
  · rw [Finset.Ico_eq_empty (not_lt.mpr (le_of_lt hrn)), Finset.sum_empty]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_range.mp hj).trans hrn]

/-- Additive Weyl singular-value inequality for rank-$r$ perturbations: if $\mathrm{rank}\,B \le r$,
then $\sigma_{k + r}(M) \le \sigma_k(M - B)$ for every $k \in \mathbb{N}$. -/
theorem matrixSingularValues_add_le_sub_of_rank_le (M : Matrix m n ℝ) {B : Matrix m n ℝ}
    {r : ℕ} (hB : B.rank ≤ r) (k : ℕ) :
    matrixSingularValues M (k + r) ≤ matrixSingularValues (M - B) k := by
  let Tc := (Matrix.toEuclideanLin M).toContinuousLinearMap
  let Sc := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hSrank : Sc.rank ≤ r := by
    change Module.rank ℝ (LinearMap.range (Matrix.toEuclideanLin B)) ≤ r
    rw [← Module.finrank_eq_rank, finrank_range_toEuclideanLin_eq_rank]
    exact_mod_cast hB
  have hadd : Tc = (Tc - Sc) + Sc := (sub_add_cancel Tc Sc).symm
  have hle := ContinuousLinearMap.singularValue_add_index_le (Tc - Sc) Sc k r
  rw [← hadd, ContinuousLinearMap.singularValue_eq_zero_of_rank_le hSrank, add_zero] at hle
  have hleR : ((Tc.singularValue (k + r) : ℝ≥0) : ℝ) ≤ ((Tc - Sc).singularValue k : ℝ) := by
    exact_mod_cast hle
  rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    show ((Tc : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = Matrix.toEuclideanLin M from rfl,
    show ((Tc - Sc : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = Matrix.toEuclideanLin (M - B) by
      rw [map_sub]; rfl] at hleR
  rwa [← matrixSingularValues_def, ← matrixSingularValues_def] at hleR

/-- Spectral-norm lower bound over all matrices $B$ of rank at most $r$:
$\sigma_r(M) \le \|M - B\|_2$. -/
theorem matrixSingularValues_le_opNorm_sub_of_rank_le (M : Matrix m n ℝ) {B : Matrix m n ℝ}
    {r : ℕ} (hB : B.rank ≤ r) :
    matrixSingularValues M r ≤ ‖(Matrix.toEuclideanLin (M - B)).toContinuousLinearMap‖ := by
  have h := matrixSingularValues_add_le_sub_of_rank_le M hB 0
  rw [zero_add, matrixSingularValues_def (M - B),
    ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] at h
  exact h

/-- Exact spectral-norm approximation error of `truncatedSVD r M`:
$\|M - \mathrm{truncatedSVD}\,r\,M\|_2 = \sigma_r(M)$. -/
theorem opNorm_sub_truncatedSVD (r : ℕ) (M : Matrix m n ℝ) :
    ‖(Matrix.toEuclideanLin (M - truncatedSVD r M)).toContinuousLinearMap‖ =
      matrixSingularValues M r := by
  refine le_antisymm ?_ (matrixSingularValues_le_opNorm_sub_of_rank_le M (rank_truncatedSVD_le r M))
  set A := Matrix.toEuclideanLin M
  set Tc := A.toContinuousLinearMap
  set V := A.rightSingularBasis.spanIndices
    ↑({k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) | (k : ℕ) < r} : Finset _)
  have hsub : (Matrix.toEuclideanLin (M - truncatedSVD r M)).toContinuousLinearMap =
      Tc - Tc ∘L V.starProjection := by
    ext x i
    rw [sub_apply, ContinuousLinearMap.comp_apply]
    change ((Matrix.toEuclideanLin (M - truncatedSVD r M)) x).ofLp i =
      (A x - A (V.starProjection x)).ofLp i
    rw [map_sub, toEuclideanLin_truncatedSVD_eq_comp_starProjection]
    rfl
  rw [hsub]
  refine (NNReal.coe_le_coe.mpr (Tc.nnnorm_sub_comp_starProjection_le V)).trans ?_
  rw [coe_nnNorm, matrixSingularValues_def]
  exact Tc.norm_comp_orthogonal_spanIndices_le_of_adjoint_comp_self_eigenbasis
    A.rightSingularBasis
    (A.sq_singularValues_antitone.comp_monotone (Fin.valOrderEmb _).monotone)
    A.adjoint_comp_self_rightSingularBasis r

/-- Eckart–Young–Mirsky theorem in the spectral norm: `truncatedSVD r M` minimizes
$\|M - B\|_2$ among all matrices $B \in \mathbb{R}^{m \times n}$ of rank at most $r$. -/
theorem eckart_young_spectral (M : Matrix m n ℝ) {B : Matrix m n ℝ} {r : ℕ} (hB : B.rank ≤ r) :
    ‖(Matrix.toEuclideanLin (M - truncatedSVD r M)).toContinuousLinearMap‖ ≤
      ‖(Matrix.toEuclideanLin (M - B)).toContinuousLinearMap‖ := by
  rw [opNorm_sub_truncatedSVD]
  exact matrixSingularValues_le_opNorm_sub_of_rank_le M hB

/-- Eckart–Young–Mirsky theorem in the Frobenius norm: `truncatedSVD r M` minimizes
$\|M - B\|_F$ among all matrices $B \in \mathbb{R}^{m \times n}$ of rank at most $r$. -/
theorem eckart_young_frobenius (M : Matrix m n ℝ) {B : Matrix m n ℝ} {r : ℕ} (hB : B.rank ≤ r) :
    ‖M - truncatedSVD r M‖ ≤ ‖M - B‖ := by
  have hsq : ‖M - truncatedSVD r M‖ ^ 2 ≤ ‖M - B‖ ^ 2 := by
    rw [frobenius_norm_sub_truncatedSVD_sq, frobenius_norm_sq_eq_sum_sq_matrixSingularValues]
    rcases le_or_gt r (Fintype.card n) with hrn | hrn
    · have hreindex : ∑ j ∈ Finset.Ico r (Fintype.card n), (matrixSingularValues M j) ^ 2 =
          ∑ k ∈ Finset.range (Fintype.card n - r), (matrixSingularValues M (k + r)) ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
      rw [hreindex]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.sub_le _ _)) (fun _ _ _ ↦ sq_nonneg _))
      exact pow_le_pow_left₀ (matrixSingularValues_nonneg M (k + r))
        (matrixSingularValues_add_le_sub_of_rank_le M hB k) 2
    · rw [Finset.Ico_eq_empty (not_lt.mpr (le_of_lt hrn)), Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

end Papers.arxiv_2308_07663
