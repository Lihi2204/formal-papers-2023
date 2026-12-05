module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papachristou, M. Amin Rahimian,
   "Differentially Private Distributed Estimation and Learning", arXiv:2306.15865 (v1),
   https://arxiv.org/abs/2306.15865v1, DOI: https://doi.org/10.1080/24725854.2024.2337068.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15865.Defs

/-!
# Spectral Contraction, Centralized MVUE Optimality, and Non-Private Convergence

This module formalizes the orthogonal decomposition along the consensus line, spectral contraction
of symmetric doubly stochastic mixing matrices on the orthogonal complement of $\mathbf{1}$,
least-squares optimality of the centralized MVUE, and non-private Cost of Decentralization and
convergence-time bounds from Marios Papachristou and M. Amin Rahimian, *Differentially Private
Distributed Estimation and Learning* (`arXiv:2306.15865v1`, Sections `\label{sec:MVUE}` and
`\label{app:rizk}`).

## Main declarations

- `Papers.arxiv_2306_15865.toEuclid_ofLp`: canonical `WithLp.ofLp` simplification for
  `toEuclid`.
- `Papers.arxiv_2306_15865.unitConsensusVec`, `Papers.arxiv_2306_15865.perpConsensus`,
  `Papers.arxiv_2306_15865.norm_sq_eq_inner_unitConsensusVec_sq_add_norm_perpConsensus_sq`:
  unit consensus vector $\frac{1}{\sqrt{n}} \mathbf{1}$ and orthogonal projection.
- `Papers.arxiv_2306_15865.norm_mulVec_le_one`,
  `Papers.arxiv_2306_15865.norm_pow_mulVec_le_one`,
  `Papers.arxiv_2306_15865.norm_mulVec_le_spectralBeta_of_orthogonal`,
  `Papers.arxiv_2306_15865.norm_pow_mulVec_le_spectralBeta`: spectral contraction of symmetric
  doubly stochastic matrices on the orthogonal complement of $\mathbf{1}$.
- `Papers.arxiv_2306_15865.centralizedMVUE_isMinOn`,
  `Papers.arxiv_2306_15865.centralizedMVUE_unique_minimizer`: least-squares optimality of
  `centralizedMVUE`.
- `Papers.arxiv_2306_15865.nonPrivateMVUE_sub_consensus_norm_le`,
  `Papers.arxiv_2306_15865.nonPrivateMVUE_sub_consensus_norm_le_mul`,
  `Papers.arxiv_2306_15865.nonPrivateMVUE_convergence_time`,
  `Papers.arxiv_2306_15865.nonPrivateMVUE_convergence_time_of_lt_one`: Cost of Decentralization
  and $\rho$-accuracy convergence time bounds for non-private distributed MVUE.

## Source correspondence

From `linear_updates.tex` (`arXiv:2306.15865v1`):

- Section `\label{sec:MVUE}` (lines 387--433) and Subsection
  `\label{proof:theorem:cop_min_var_unbiased_estimation_signal}` (lines 688--736).
- Appendix `\label{app:rizk}` (unnumbered least-squares display at line 863, lines 860--864).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_15865

open Matrix
open scoped InnerProductSpace

/-! ### 1. Consensus Projection and Euclidean Bridge Helpers -/

/-- Round-trip simplification `toEuclid x.ofLp = x` for `EuclideanSpace ℝ (Fin n)`. -/
@[simp] theorem toEuclid_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    toEuclid x.ofLp = x := by
  rw [toEuclid_def]

/-- The unit consensus vector $\frac{1}{\sqrt{n}} \mathbf{1} \in \mathbb{R}^n$. -/
noncomputable def unitConsensusVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (1 / Real.sqrt (n : ℝ)) • consensusVec n 1

lemma unitConsensusVec_def (n : ℕ) :
    unitConsensusVec n = (1 / Real.sqrt (n : ℝ)) • consensusVec n 1 := by rfl

@[simp] lemma unitConsensusVec_apply (n : ℕ) (i : Fin n) :
    unitConsensusVec n i = 1 / Real.sqrt (n : ℝ) := by
  simp [unitConsensusVec_def]

/-- Norm of `unitConsensusVec n` is $1$ for $n \ge 1$. -/
theorem norm_unitConsensusVec (n : ℕ) [NeZero n] : ‖unitConsensusVec n‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [unitConsensusVec_def, norm_smul, norm_consensusVec, Real.norm_of_nonneg (by positivity),
    abs_one, mul_one, one_div_mul_cancel (Real.sqrt_pos.mpr hn_pos).ne']

/-- Inner product with `unitConsensusVec n` equals $\frac{1}{\sqrt{n}} \sum_{i=1}^n x_i$. -/
theorem inner_unitConsensusVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪unitConsensusVec n, x⟫_ℝ = (1 / Real.sqrt (n : ℝ)) * ∑ i : Fin n, x i := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [unitConsensusVec_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- A doubly stochastic matrix fixes `(unitConsensusVec n).ofLp`. -/
theorem mulVec_unitConsensusVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) :
    A *ᵥ (unitConsensusVec n).ofLp = (unitConsensusVec n).ofLp := by
  ext i
  rw [unitConsensusVec_def, WithLp.ofLp_smul, ofLp_consensusVec, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  simpa [Matrix.mulVec, dotProduct] using sum_row_of_mem_doublyStochastic hDS i

/-- Orthogonal projection of `x` onto the orthogonal complement of `unitConsensusVec n`. -/
noncomputable def perpConsensus {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - ⟪unitConsensusVec n, x⟫_ℝ • unitConsensusVec n

lemma perpConsensus_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    perpConsensus x = x - ⟪unitConsensusVec n, x⟫_ℝ • unitConsensusVec n := by rfl

@[simp] lemma perpConsensus_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    perpConsensus x i = x i - ⟪unitConsensusVec n, x⟫_ℝ * unitConsensusVec n i := by
  simp [perpConsensus_def]

/-- `perpConsensus x` is orthogonal to `unitConsensusVec n` when $n \ge 1$. -/
theorem inner_unitConsensusVec_perpConsensus {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪unitConsensusVec n, perpConsensus x⟫_ℝ = 0 := by
  rw [perpConsensus_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_unitConsensusVec, one_pow, mul_one, sub_self]

/-- Pythagorean decomposition $\|x\|_2^2 = \langle u_0, x \rangle^2 +
\|\mathrm{perp}(x)\|_2^2$. -/
theorem norm_sq_eq_inner_unitConsensusVec_sq_add_norm_perpConsensus_sq {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ⟪unitConsensusVec n, x⟫_ℝ ^ 2 + ‖perpConsensus x‖ ^ 2 := by
  have horth : ⟪⟪unitConsensusVec n, x⟫_ℝ • unitConsensusVec n, perpConsensus x⟫_ℝ = 0 := by
    rw [inner_smul_left, conj_trivial, inner_unitConsensusVec_perpConsensus, mul_zero]
  have hsum : ⟪unitConsensusVec n, x⟫_ℝ • unitConsensusVec n + perpConsensus x = x := by
    simp [perpConsensus_def]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simp only [← sq] at hpyth
  rw [hsum, norm_smul, norm_unitConsensusVec, mul_one, Real.norm_eq_abs, sq_abs] at hpyth
  exact hpyth

/-- Norm of the consensus-orthogonal component is bounded by `‖x‖`. -/
theorem norm_perpConsensus_le {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ‖perpConsensus x‖ ≤ ‖x‖ := by
  have hsq : ‖perpConsensus x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sq_eq_inner_unitConsensusVec_sq_add_norm_perpConsensus_sq x,
      sq_nonneg ⟪unitConsensusVec n, x⟫_ℝ]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) hsq

/-- Projection onto `unitConsensusVec n` of `toEuclid (statVec ξ s)` equals
`consensusVec n (centralizedMVUE ξ s)`. -/
theorem inner_unitConsensusVec_smul_statVec {S : Type*} {n : ℕ} [NeZero n]
    (ξ : S → ℝ) (s : Fin n → S) :
    ⟪unitConsensusVec n, toEuclid (statVec ξ s)⟫_ℝ • unitConsensusVec n =
      consensusVec n (centralizedMVUE ξ s) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, inner_unitConsensusVec, unitConsensusVec_apply,
    toEuclid_apply, statVec_apply, consensusVec_apply, centralizedMVUE_def]
  have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
  field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  rw [hsq, mul_comm]

/-! ### 2. Spectral Contraction on the Orthogonal Complement of `1` -/

/-- Symmetry of `A *ᵥ ·` under the Euclidean inner product when `A.IsSymm`. -/
theorem inner_toEuclid_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, toEuclid (A *ᵥ v.ofLp)⟫_ℝ = ⟪toEuclid (A *ᵥ u.ofLp), v⟫_ℝ := by
  simp only [PiLp.inner_apply, toEuclid_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    conj_trivial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A i j = A j i := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA j) i
  rw [hij]; ring

private lemma norm_sq_eq_sum_inner_eigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 =
      ∑ j : Fin n, ⟪(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis j, v⟫_ℝ ^ 2 := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hnorm : ‖hH.eigenvectorBasis.repr v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  rw [← hnorm, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [OrthonormalBasis.repr_apply_apply]

/-- A symmetric doubly stochastic matrix is non-expansive on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_mulVec_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → ℝ) :
    ‖toEuclid (A *ᵥ x)‖ ≤ ‖toEuclid x‖ := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hA
  set v := toEuclid x
  have hv : v.ofLp = x := ofLp_toEuclid x
  have hcoeff : ∀ j : Fin n,
      ⟪hH.eigenvectorBasis j, toEuclid (A *ᵥ v.ofLp)⟫_ℝ =
        hH.eigenvalues j * ⟪hH.eigenvectorBasis j, v⟫_ℝ := by
    intro j
    rw [inner_toEuclid_mulVec_symm hA, hH.mulVec_eigenvectorBasis j,
      toEuclid_smul, toEuclid_ofLp, inner_smul_left, conj_trivial]
  have hsq : ‖toEuclid (A *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum_inner_eigenvectorBasis hA, norm_sq_eq_sum_inner_eigenvectorBasis hA]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hcoeff j, mul_pow]
    have hle1 : hH.eigenvalues j ^ 2 ≤ 1 := by
      have habs := abs_eigenvalues_le_one_of_mem_doublyStochastic hA hDS j
      nlinarith [abs_nonneg (hH.eigenvalues j), sq_abs (hH.eigenvalues j)]
    exact mul_le_of_le_one_left (sq_nonneg _) hle1
  rw [← hv]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) hsq

/-- Powers of a symmetric doubly stochastic matrix are non-expansive on `EuclideanSpace`. -/
theorem norm_pow_mulVec_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (t : ℕ) (x : Fin n → ℝ) :
    ‖toEuclid ((A ^ t) *ᵥ x)‖ ≤ ‖toEuclid x‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (norm_mulVec_le_one hA hDS _).trans ih

/-- Spectral contraction on the orthogonal complement of `unitConsensusVec n`: if $A$ is
symmetric and doubly stochastic and $\langle u_0, w \rangle = 0$, then
$\|A w\|_2 \le \beta^\star(A) \|w\|_2$. -/
theorem norm_mulVec_le_spectralBeta_of_orthogonal {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ⟪unitConsensusVec n, w⟫_ℝ = 0) :
    ‖toEuclid (A *ᵥ w.ofLp)‖ ≤ spectralBeta A hA * ‖w‖ := by
  by_cases hn2 : 2 ≤ n
  · set hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let k₁ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨1, by omega⟩
    let k₀ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨0, by omega⟩
    have hle1 : hH.eigenvalues₀ k₁ ≤ 1 :=
      (le_abs_self _).trans (abs_eigenvalues₀_le_one_of_mem_doublyStochastic hA hDS k₁)
    rcases hle1.eq_or_lt with hk₁_eq | hk₁_lt
    · have hβ_ge : 1 ≤ spectralBeta A hA := by
        rw [spectralBeta_def]
        simp only [hn2, ↓reduceDIte]
        exact hk₁_eq.symm.le.trans (le_max_left _ _)
      have h1 : ‖toEuclid (A *ᵥ w.ofLp)‖ ≤ 1 * ‖w‖ := by
        simpa [one_mul, toEuclid_ofLp] using norm_mulVec_le_one hA hDS w.ofLp
      exact h1.trans (mul_le_mul_of_nonneg_right hβ_ge (norm_nonneg w))
    · let σ : Fin (Fintype.card (Fin n)) ≃ Fin n :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      have heig_rel : ∀ j : Fin n, hH.eigenvalues j = hH.eigenvalues₀ (σ.symm j) := by
        intro j; simp [Matrix.IsHermitian.eigenvalues, σ]
      have hu_eig : ∀ j : Fin n,
          (hH.eigenvalues j - 1) * ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ = 0 := by
        intro j
        have h1 : ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ =
            hH.eigenvalues j * ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ := by
          calc
            ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ
                = ⟪hH.eigenvectorBasis j, toEuclid (A *ᵥ (unitConsensusVec n).ofLp)⟫_ℝ := by
                  rw [mulVec_unitConsensusVec hDS, toEuclid_ofLp]
            _ = ⟪toEuclid (A *ᵥ (hH.eigenvectorBasis j).ofLp), unitConsensusVec n⟫_ℝ :=
                  inner_toEuclid_mulVec_symm hA _ _
            _ = hH.eigenvalues j * ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ := by
                  rw [hH.mulVec_eigenvectorBasis j, toEuclid_smul, toEuclid_ofLp,
                    inner_smul_left, conj_trivial]
        linarith
      have hu_off : ∀ j : Fin n, j ≠ σ k₀ →
          ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ = 0 := by
        intro j hj
        have hk_ge : 1 ≤ (σ.symm j).val := by
          by_contra hlt
          have h0 : (σ.symm j).val = 0 := by omega
          have heq : σ.symm j = k₀ := Fin.ext (by simpa [k₀] using h0)
          exact hj (by simpa [heq] using (σ.apply_symm_apply j).symm)
        have hlt1 : hH.eigenvalues j < 1 := by
          rw [heig_rel j]
          have hle : hH.eigenvalues₀ (σ.symm j) ≤ hH.eigenvalues₀ k₁ :=
            hH.eigenvalues₀_antitone (by simpa [k₁, Fin.le_iff_val_le_val] using hk_ge)
          exact hle.trans_lt hk₁_lt
        exact (mul_eq_zero.mp (hu_eig j)).resolve_left (sub_ne_zero.mpr hlt1.ne)
      have hu_expand :
          unitConsensusVec n =
            ⟪hH.eigenvectorBasis (σ k₀), unitConsensusVec n⟫_ℝ • hH.eigenvectorBasis (σ k₀) := by
        conv_lhs => rw [← hH.eigenvectorBasis.sum_repr' (unitConsensusVec n)]
        exact Finset.sum_eq_single (σ k₀) (fun j _ hj ↦ by rw [hu_off j hj, zero_smul])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
      have hc_ne : ⟪hH.eigenvectorBasis (σ k₀), unitConsensusVec n⟫_ℝ ≠ 0 := by
        intro h0
        have hu0 : unitConsensusVec n = 0 := by rw [hu_expand, h0, zero_smul]
        have hn1 := norm_unitConsensusVec n
        rw [hu0, norm_zero] at hn1
        norm_num at hn1
      have hw_zero : ⟪hH.eigenvectorBasis (σ k₀), w⟫_ℝ = 0 := by
        have h0 : ⟪hH.eigenvectorBasis (σ k₀), unitConsensusVec n⟫_ℝ *
            ⟪hH.eigenvectorBasis (σ k₀), w⟫_ℝ = 0 := by
          calc
            ⟪hH.eigenvectorBasis (σ k₀), unitConsensusVec n⟫_ℝ *
                ⟪hH.eigenvectorBasis (σ k₀), w⟫_ℝ
                = ⟪⟪hH.eigenvectorBasis (σ k₀), unitConsensusVec n⟫_ℝ •
                    hH.eigenvectorBasis (σ k₀), w⟫_ℝ := by
                  rw [inner_smul_left, conj_trivial]
            _ = ⟪unitConsensusVec n, w⟫_ℝ := by rw [← hu_expand]
            _ = 0 := hw
        exact (mul_eq_zero.mp h0).resolve_left hc_ne
      have hcoeff : ∀ j : Fin n,
          ⟪hH.eigenvectorBasis j, toEuclid (A *ᵥ w.ofLp)⟫_ℝ =
            hH.eigenvalues j * ⟪hH.eigenvectorBasis j, w⟫_ℝ := by
        intro j
        rw [inner_toEuclid_mulVec_symm hA, hH.mulVec_eigenvectorBasis j,
          toEuclid_smul, toEuclid_ofLp, inner_smul_left, conj_trivial]
      have hsq : ‖toEuclid (A *ᵥ w.ofLp)‖ ^ 2 ≤ (spectralBeta A hA * ‖w‖) ^ 2 := by
        rw [norm_sq_eq_sum_inner_eigenvectorBasis hA, mul_pow,
          norm_sq_eq_sum_inner_eigenvectorBasis hA w, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hcoeff j, mul_pow]
        by_cases hj : j = σ k₀
        · subst hj; simp [hw_zero]
        · have hk_ge : 1 ≤ (σ.symm j).val := by
            by_contra hlt
            have h0 : (σ.symm j).val = 0 := by omega
            have heq : σ.symm j = k₀ := Fin.ext (by simpa [k₀] using h0)
            exact hj (by simpa [heq] using (σ.apply_symm_apply j).symm)
          have hβ : |hH.eigenvalues j| ≤ spectralBeta A hA := by
            rw [heig_rel j]
            exact abs_eigenvalues₀_le_spectralBeta hA (σ.symm j) hk_ge
          have hsq_le : hH.eigenvalues j ^ 2 ≤ spectralBeta A hA ^ 2 := by
            rw [← sq_abs (hH.eigenvalues j)]
            exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
          exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (spectralBeta_nonneg A hA) (norm_nonneg w)) hsq
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    have hw_zero : w = 0 := by
      have h0 : ⟪unitConsensusVec n, w⟫_ℝ = (1 / Real.sqrt (n : ℝ)) * w (0 : Fin n) := by
        rw [inner_unitConsensusVec]
        congr 1
        refine Finset.sum_eq_single (0 : Fin n) (fun j _ hj ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        exfalso; apply hj; ext; have := j.isLt; omega
      rw [h0] at hw
      have hsqrt : (1 / Real.sqrt (n : ℝ)) ≠ 0 := by positivity
      have hw0 : w (0 : Fin n) = 0 := (mul_eq_zero.mp hw).resolve_left hsqrt
      ext i
      have hi : i = (0 : Fin n) := Fin.ext (by have := i.isLt; omega)
      simp [hi, hw0]
    simp [hw_zero]

/-- Iterated spectral contraction on the orthogonal complement of `unitConsensusVec n`:
$\|A^t w\|_2 \le (\beta^\star(A))^t \|w\|_2$ for all $t \in \mathbb{N}$. -/
theorem norm_pow_mulVec_le_spectralBeta {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ⟪unitConsensusVec n, w⟫_ℝ = 0) (t : ℕ) :
    ‖toEuclid ((A ^ t) *ᵥ w.ofLp)‖ ≤ spectralBeta A hA ^ t * ‖w‖ := by
  have hind : ∀ k : ℕ, ⟪unitConsensusVec n, toEuclid ((A ^ k) *ᵥ w.ofLp)⟫_ℝ = 0 ∧
      ‖toEuclid ((A ^ k) *ᵥ w.ofLp)‖ ≤ spectralBeta A hA ^ k * ‖w‖ := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      let v : EuclideanSpace ℝ (Fin n) := toEuclid ((A ^ k) *ᵥ w.ofLp)
      have hv : v.ofLp = (A ^ k) *ᵥ w.ofLp := ofLp_toEuclid _
      have hpow : (A ^ (k + 1)) *ᵥ w.ofLp = A *ᵥ v.ofLp := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, hv]
      have horth : ⟪unitConsensusVec n, toEuclid ((A ^ (k + 1)) *ᵥ w.ofLp)⟫_ℝ = 0 := by
        rw [hpow, inner_toEuclid_mulVec_symm hA, mulVec_unitConsensusVec hDS, toEuclid_ofLp]
        exact ih.1
      have hnorm :
          ‖toEuclid ((A ^ (k + 1)) *ᵥ w.ofLp)‖ ≤ spectralBeta A hA ^ (k + 1) * ‖w‖ := by
        rw [hpow, pow_succ', mul_assoc]
        exact (norm_mulVec_le_spectralBeta_of_orthogonal hA hDS ih.1).trans
          (mul_le_mul_of_nonneg_left ih.2 (spectralBeta_nonneg A hA))
      exact ⟨horth, hnorm⟩
  exact (hind t).2

/-! ### 3. Centralized MVUE Least-Squares Optimality (`app:rizk`, line 863) -/

private lemma centralizedMVUE_leastSquares_identity {S : Type*} {n : ℕ} [NeZero n]
    (ξ : S → ℝ) (s : Fin n → S) (m : ℝ) :
    (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (m - ξ (s i)) ^ 2 =
      (2 : ℝ)⁻¹ * (m - centralizedMVUE ξ s) ^ 2 +
        (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (centralizedMVUE ξ s - ξ (s i)) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set m₀ := centralizedMVUE ξ s
  have hsum0 : ∑ i : Fin n, (m₀ - ξ (s i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsum : ∑ i : Fin n, ξ (s i) = (n : ℝ) * m₀ := by
      simpa [statVec_apply] using sum_statVec_eq_mul_centralizedMVUE ξ s
    linarith
  have hsq : ∑ i : Fin n, (m - ξ (s i)) ^ 2 =
      (n : ℝ) * (m - m₀) ^ 2 + ∑ i : Fin n, (m₀ - ξ (s i)) ^ 2 := by
    have hpt : ∀ i : Fin n,
        (m - ξ (s i)) ^ 2 =
          (m - m₀) ^ 2 + 2 * (m - m₀) * (m₀ - ξ (s i)) + (m₀ - ξ (s i)) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsq, mul_add]
  field_simp [hn]

/-- `centralizedMVUE ξ s` minimizes the least-squares objective
$m \mapsto \frac{1}{2n} \sum_{i=1}^n (m - \xi(s_i))^2$ over $\mathbb{R}$. -/
theorem centralizedMVUE_isMinOn {S : Type*} {n : ℕ} [NeZero n] (ξ : S → ℝ) (s : Fin n → S) :
    IsMinOn (fun m : ℝ ↦ (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (m - ξ (s i)) ^ 2) Set.univ
      (centralizedMVUE ξ s) := by
  rw [isMinOn_iff]
  intro m _
  rw [centralizedMVUE_leastSquares_identity ξ s m]
  linarith [sq_nonneg (m - centralizedMVUE ξ s)]

/-- `centralizedMVUE ξ s` is the unique global minimizer of
$m \mapsto \frac{1}{2n} \sum_{i=1}^n (m - \xi(s_i))^2$ over $\mathbb{R}$. -/
theorem centralizedMVUE_unique_minimizer {S : Type*} {n : ℕ} [NeZero n] (ξ : S → ℝ)
    (s : Fin n → S) {m : ℝ}
    (hm : IsMinOn (fun x : ℝ ↦ (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (x - ξ (s i)) ^ 2) Set.univ m) :
    m = centralizedMVUE ξ s := by
  rw [isMinOn_iff] at hm
  have hle := hm (centralizedMVUE ξ s) (Set.mem_univ _)
  rw [centralizedMVUE_leastSquares_identity ξ s m] at hle
  have hsq : (m - centralizedMVUE ξ s) ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-! ### 4. Cost of Decentralization and Convergence Time for Non-Private MVUE -/

private lemma pow_mulVec_const {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (t : ℕ) (c : ℝ) :
    (A ^ t) *ᵥ (fun _ : Fin n ↦ c) = fun _ : Fin n ↦ c := by
  have hpow : A ^ t ∈ doublyStochastic ℝ (Fin n) := (doublyStochastic ℝ (Fin n)).pow_mem hDS t
  ext i
  have hrow := sum_row_of_mem_doublyStochastic hpow i
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow, one_mul]

private lemma nonPrivateMVUE_sub_consensus_eq {S : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ)
    (s : Fin n → S) (t : ℕ) :
    toEuclid (nonPrivateMVUE A ξ s t) - consensusVec n (centralizedMVUE ξ s) =
      toEuclid ((A ^ t) *ᵥ (perpConsensus (toEuclid (statVec ξ s))).ofLp) := by
  rw [nonPrivateMVUE_eq_pow_mulVec, consensusVec_eq_toEuclid, ← toEuclid_sub,
    ← pow_mulVec_const hDS t (centralizedMVUE ξ s), ← Matrix.mulVec_sub]
  congr 2
  ext i
  have hproj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
    (inner_unitConsensusVec_smul_statVec ξ s)
  simp only [consensusVec_apply, PiLp.smul_apply, smul_eq_mul] at hproj
  change statVec ξ s i - centralizedMVUE ξ s = (perpConsensus (toEuclid (statVec ξ s))) i
  rw [perpConsensus_apply, toEuclid_apply, hproj]

/-- Sharp Cost of Decentralization bound for non-private distributed MVUE:
$\|\mu_t - \mathbf{1}\hat{m}_\theta\|_2 \le \sqrt{n} (\beta^\star)^t M_n$. -/
theorem nonPrivateMVUE_sub_consensus_norm_le {S : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (ξ : S → ℝ) (s : Fin n → S) (t : ℕ) :
    ‖toEuclid (nonPrivateMVUE A ξ s t) - consensusVec n (centralizedMVUE ξ s)‖ ≤
      Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat ξ s := by
  rw [nonPrivateMVUE_sub_consensus_eq hDS ξ s t]
  have hβ := norm_pow_mulVec_le_spectralBeta hA hDS
    (inner_unitConsensusVec_perpConsensus (toEuclid (statVec ξ s))) t
  have hperp : ‖perpConsensus (toEuclid (statVec ξ s))‖ ≤
      Real.sqrt (n : ℝ) * maxAbsStat ξ s := by
    refine (norm_perpConsensus_le _).trans ?_
    rw [norm_toEuclid]
    have hsum : ∑ i : Fin n, (statVec ξ s i) ^ 2 ≤ (n : ℝ) * maxAbsStat ξ s ^ 2 := by
      calc
        ∑ i : Fin n, (statVec ξ s i) ^ 2
            ≤ ∑ _i : Fin n, maxAbsStat ξ s ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [statVec_apply, ← sq_abs (ξ (s i))]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_stat_le_maxAbsStat ξ s i) 2
        _ = (n : ℝ) * maxAbsStat ξ s ^ 2 := by simp
    calc
      Real.sqrt (∑ i : Fin n, (statVec ξ s i) ^ 2)
          ≤ Real.sqrt ((n : ℝ) * maxAbsStat ξ s ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (n : ℝ) * maxAbsStat ξ s := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (maxAbsStat_nonneg ξ s)]
  calc
    ‖toEuclid ((A ^ t) *ᵥ (perpConsensus (toEuclid (statVec ξ s))).ofLp)‖
        ≤ spectralBeta A hA ^ t * ‖perpConsensus (toEuclid (statVec ξ s))‖ := hβ
    _ ≤ spectralBeta A hA ^ t * (Real.sqrt (n : ℝ) * maxAbsStat ξ s) :=
        mul_le_mul_of_nonneg_left hperp (pow_nonneg (spectralBeta_nonneg A hA) t)
    _ = Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat ξ s := by ring

/-- Paper-matching CoD bound (Rahimian--Jadbabaie 2016, Theorem 3):
$\|\mu_t - \mathbf{1}\hat{m}_\theta\|_2 \le \sqrt{n(n-1)} (\beta^\star)^t M_n$. -/
theorem nonPrivateMVUE_sub_consensus_norm_le_mul {S : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (ξ : S → ℝ) (s : Fin n → S) (t : ℕ) :
    ‖toEuclid (nonPrivateMVUE A ξ s t) - consensusVec n (centralizedMVUE ξ s)‖ ≤
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat ξ s := by
  by_cases hn2 : 2 ≤ n
  · have hn_le : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      nlinarith
    have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) :=
      Real.sqrt_le_sqrt hn_le
    have hmul : 0 ≤ spectralBeta A hA ^ t * maxAbsStat ξ s :=
      mul_nonneg (pow_nonneg (spectralBeta_nonneg A hA) t) (maxAbsStat_nonneg ξ s)
    calc
      ‖toEuclid (nonPrivateMVUE A ξ s t) - consensusVec n (centralizedMVUE ξ s)‖
          ≤ Real.sqrt (n : ℝ) * (spectralBeta A hA ^ t * maxAbsStat ξ s) := by
            linarith [nonPrivateMVUE_sub_consensus_norm_le hA hDS ξ s t]
      _ ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * (spectralBeta A hA ^ t * maxAbsStat ξ s) :=
            mul_le_mul_of_nonneg_right hsqrt hmul
      _ = Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat ξ s := by ring
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1
    have h0 : perpConsensus (toEuclid (statVec ξ s)) = 0 := by
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [perpConsensus_def, inner_unitConsensusVec, statVec_apply]
    rw [nonPrivateMVUE_sub_consensus_eq hDS ξ s t, h0]
    simp

/-- Non-private MVUE convergence time (Section 3.1, line 387): when $0 < \beta^\star(A) < 1$, for
every $\rho > 0$ and round
$t \ge \lceil \ln(\sqrt{n(n-1)} M_n / \rho) / \ln(1 / \beta^\star(A)) \rceil$,
$\|\mu_t - \mathbf{1}\hat{m}_\theta\|_2 \le \rho$. -/
theorem nonPrivateMVUE_convergence_time {S : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (ξ : S → ℝ) (s : Fin n → S) {ρ : ℝ} (hρ : 0 < ρ)
    (hβ_pos : 0 < spectralBeta A hA) (hβ_lt : spectralBeta A hA < 1) {t : ℕ}
    (ht : Nat.ceil (Real.log (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * maxAbsStat ξ s / ρ) /
      Real.log (1 / spectralBeta A hA)) ≤ t) :
    ‖toEuclid (nonPrivateMVUE A ξ s t) - consensusVec n (centralizedMVUE ξ s)‖ ≤ ρ := by
  set C : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * maxAbsStat ξ s
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (maxAbsStat_nonneg ξ s)
  have hcod := nonPrivateMVUE_sub_consensus_norm_le_mul hA hDS ξ s t
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · have hle :
        ‖toEuclid (nonPrivateMVUE A ξ s t) - consensusVec n (centralizedMVUE ξ s)‖ ≤ 0 := by
      calc
        ‖toEuclid (nonPrivateMVUE A ξ s t) - consensusVec n (centralizedMVUE ξ s)‖
            ≤ C * spectralBeta A hA ^ t :=
              hcod.trans_eq (by dsimp [C]; ring)
        _ = 0 := by rw [← hC0, zero_mul]
    exact hle.trans hρ.le
  · have hinv_gt : 1 < 1 / spectralBeta A hA := (one_lt_div hβ_pos).mpr hβ_lt
    have hlog_pos : 0 < Real.log (1 / spectralBeta A hA) := Real.log_pos hinv_gt
    have ht_real : Real.log (C / ρ) / Real.log (1 / spectralBeta A hA) ≤ (t : ℝ) :=
      (Nat.ceil_le.mp ht)
    have hlog_le : Real.log (C / ρ) ≤ Real.log ((1 / spectralBeta A hA) ^ t) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog_pos).mp ht_real
    have hpow_pos : 0 < (1 / spectralBeta A hA) ^ t := pow_pos (by positivity) t
    have hratio_le : C / ρ ≤ (1 / spectralBeta A hA) ^ t :=
      (Real.log_le_log_iff (div_pos hC_pos hρ) hpow_pos).mp hlog_le
    have hβt_pos : 0 < spectralBeta A hA ^ t := pow_pos hβ_pos t
    have hmul_le : C * spectralBeta A hA ^ t ≤ ρ := by
      have h1 : C / ρ ≤ (spectralBeta A hA ^ t)⁻¹ := by
        simpa [one_div, inv_pow] using hratio_le
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hρ hβt_pos).le
      have h3 : C / ρ * (ρ * spectralBeta A hA ^ t) = C * spectralBeta A hA ^ t := by
        field_simp [hρ.ne']
      have h4 : (spectralBeta A hA ^ t)⁻¹ * (ρ * spectralBeta A hA ^ t) = ρ := by
        field_simp [hβt_pos.ne']
      linarith
    exact hcod.trans (le_trans (by dsimp [C]; exact le_of_eq (by ring)) hmul_le)

/-- Exact convergence in $t \ge 1$ rounds whenever $\beta^\star(A) = 0$. -/
theorem nonPrivateMVUE_convergence_time_of_zero {S : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (ξ : S → ℝ) (s : Fin n → S) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hβ_zero : spectralBeta A hA = 0) {t : ℕ} (ht : 1 ≤ t) :
    ‖toEuclid (nonPrivateMVUE A ξ s t) - consensusVec n (centralizedMVUE ξ s)‖ ≤ ρ := by
  have hcod := nonPrivateMVUE_sub_consensus_norm_le_mul hA hDS ξ s t
  rw [hβ_zero, zero_pow (by omega), mul_zero, zero_mul] at hcod
  exact hcod.trans hρ

/-- Unified non-private MVUE convergence time for all $0 \le \beta^\star(A) < 1$: for $\rho > 0$
and $t \ge \max\{1, \lceil \ln(\sqrt{n(n-1)} M_n / \rho) / \ln(1 / \beta^\star(A)) \rceil\}$,
$\|\mu_t - \mathbf{1}\hat{m}_\theta\|_2 \le \rho$. -/
theorem nonPrivateMVUE_convergence_time_of_lt_one {S : Type*} {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (ξ : S → ℝ) (s : Fin n → S) {ρ : ℝ} (hρ : 0 < ρ) (hβ_lt : spectralBeta A hA < 1) {t : ℕ}
    (ht : max 1 (Nat.ceil (Real.log (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * maxAbsStat ξ s / ρ) /
      Real.log (1 / spectralBeta A hA))) ≤ t) :
    ‖toEuclid (nonPrivateMVUE A ξ s t) - consensusVec n (centralizedMVUE ξ s)‖ ≤ ρ := by
  rcases (spectralBeta_nonneg A hA).eq_or_lt with hβ0 | hβ_pos
  · exact nonPrivateMVUE_convergence_time_of_zero hA hDS ξ s hρ.le hβ0.symm
      ((le_max_left _ _).trans ht)
  · exact nonPrivateMVUE_convergence_time hA hDS ξ s hρ hβ_pos hβ_lt
      ((le_max_right _ _).trans ht)

end Papers.arxiv_2306_15865
