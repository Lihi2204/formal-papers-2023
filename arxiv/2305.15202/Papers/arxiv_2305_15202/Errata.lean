module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Wei Jiang, Themistoklis
   Charalambous, Ling Shi, "A Privacy-Preserving Finite-Time Push-Sum based Gradient Method for
   Distributed Optimization over Digraphs", arXiv:2305.15202, https://arxiv.org/abs/2305.15202.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15202.Convergence
public import Papers.arxiv_2305_15202.Defs
public import Papers.arxiv_2305_15202.PrFTPS
public import Papers.arxiv_2305_15202.PushSum

import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Source Discrepancy Counterexamples (`arXiv:2305.15202`)

Provides machine-checked counterexamples on genuine canonical carriers demonstrating the
mathematical statement discrepancies documented in `Papers/arxiv_2305_15202/README.md`
(`## Formalization Notes`) for Xiaomeng Chen, Wei Jiang, Themistoklis Charalambous, and Ling Shi,
*"A Privacy-Preserving Finite-Time Push-Sum based Gradient Method for Distributed Optimization
over Digraphs"* (`arXiv:2305.15202`):

1. **Kronecker Perron eigenvector non-uniqueness (`Lemma 1`)**:
   `erratum_lemma1_kronecker_nonunique`, exhibiting two distinct normalized nonnegative left
   `1`-eigenvectors of `A = Abar ⊗ I_2` (`n = 2, p = 2`) under all standing assumptions.
2. **Kronecker deflated spectral radius (`Lemma 2`)**:
   `erratum_lemma2_kronecker_spectral_radius` and
   `erratum_lemma2_kronecker_np_norm_spectral_radius`, showing that both
   `A - (1 / n) • (1_{np} uᵀ)` and `A - (1 / (n p)) • (1_{np} uᵀ)` have eigenvalue `1`
   (`¬ IsSchurStable`) for `n = 2, p = 2`.
3. **Premature Hankel rank loss on non-generic trajectories (`Algorithm 1` & `Theorem 1(1)`)**:
   `erratum_alg1_hankel_early_rank_loss`, showing that on the `2`-cycle with uniform initial
   substates, `prftpsDegree ≥ 1` (`2(D_j + 1) + 1 ≥ 5`) while the `1 × 1` Hankel matrix already
   vanishes (`det = 0`, premature stopping count `3`).
4. **Honest-but-curious privacy failure (`Theorem 2(1)`, `Appendix B`)**:
   `erratum_theorem2_zero_alpha_init` (vanishing `x_{j,1}^α(0) = 0`) and
   `erratum_theorem2_target_in_curious` (target `j ∈ N` while `N_j^+ ∪ N_j^- ⊈ N`), showing
   `honestCuriousUncertainty` collapses to a singleton (`Metric.ediam = 0`).
5. **External eavesdropper privacy failure (`Theorem 2(2)`, `Appendix B`)**:
   `erratum_theorem2_eavesdropper_orientation` (directed edge orientation mismatch `(0, 1) ∉ E_R`
   when `0 → 1` is eavesdropped) and `erratum_theorem2_eavesdropper_zero_alpha_init` (vanishing
   `x_{0,1}^α(0) = 0`), showing `eavesdropperUncertainty` collapses to a singleton
   (`Metric.ediam = 0`).

## Main declarations

* `erratum_lemma1_kronecker_nonunique`
* `erratum_lemma2_kronecker_spectral_radius`, `erratum_lemma2_kronecker_np_norm_spectral_radius`
* `erratum_alg1_hankel_early_rank_loss`
* `erratum_theorem2_zero_alpha_init`, `erratum_theorem2_target_in_curious`
* `cycleThreeDigraph`, `erratum_theorem2_eavesdropper_orientation`,
  `erratum_theorem2_eavesdropper_zero_alpha_init`

## Source correspondence

Corresponds to `pr_arxiv.tex` (`arXiv:2305.15202`):
* `Section III.C`:
  `erratum_lemma1_kronecker_nonunique`, `erratum_lemma2_kronecker_spectral_radius`,
  `erratum_lemma2_kronecker_np_norm_spectral_radius`.
* `Section III.A` (`Algorithm 1`) & `Section III.C`:
  `erratum_alg1_hankel_early_rank_loss`.
* `Section III.D` & `Appendix B` (`\label{pt2}`, Eqs. `(13)`–`(14)`):
  `erratum_theorem2_zero_alpha_init`, `erratum_theorem2_target_in_curious`,
  `erratum_theorem2_eavesdropper_orientation`, `erratum_theorem2_eavesdropper_zero_alpha_init`.

## Formalization notes

Every declaration in this module proves a counterexample to the literal unguarded statement in
`pr_arxiv.tex`; see `Papers/arxiv_2305_15202/README.md` (`## Formalization Notes`) for full prose
analysis and repairs.
-/

public section

open PaperLib Polynomial Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2305_15202

/-! ### 1. Kronecker Perron & Deflation Counterexamples (`Lemma 1` & `Lemma 2`) -/

section KroneckerErrata

/-- Directed `2`-cycle (`0 ↔ 1`) used in the Kronecker and Hankel counterexamples. -/
def twoCycleDigraph : Digraph (Fin 2) where
  Adj u v := u ≠ v

private lemma twoCycleDigraph_isLoopless : twoCycleDigraph.IsLoopless := by
  intro u h
  exact h rfl

private lemma twoCycleDigraph_isStronglyConnected : twoCycleDigraph.IsStronglyConnected := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [twoCycleDigraph])
  · exact Relation.ReflTransGen.single (by simp [twoCycleDigraph])
  · exact Relation.ReflTransGen.refl

/-- Uniform `1/2` doubly-stochastic mixing matrix on `twoCycleDigraph`. -/
noncomputable def twoCycleMixMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)

private lemma twoCycleMixMatrix_rowStochastic :
    twoCycleMixMatrix ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [twoCycleMixMatrix]
  · fin_cases i <;> norm_num [twoCycleMixMatrix, Fin.sum_univ_two]

private lemma twoCycleMixMatrix_isPrimitive : twoCycleMixMatrix.IsPrimitive := by
  have hdiag : IsDigraphRowStochastic twoCycleDigraph twoCycleMixMatrix :=
    isDigraphRowStochastic_iff.mpr ⟨twoCycleMixMatrix_rowStochastic, fun i j _ ↦ by
      fin_cases i <;> fin_cases j <;> simp [twoCycleDigraph]⟩
  exact hdiag.isPrimitive twoCycleDigraph_isStronglyConnected
    (fun i ↦ by fin_cases i <;> norm_num [twoCycleMixMatrix])
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [twoCycleMixMatrix])

/-- **Counterexample to `Lemma 1` (`\label{lem1}`, L415–L417)**: for `n = 2, p = 2` on the
strongly connected loopless `2`-cycle with primitive doubly-stochastic mixing matrix `Abar`,
the Kronecker product `A = Abar ⊗ I_2` admits two distinct nonnegative left `1`-eigenvectors
`u₁ ≠ u₂` normalized by `u ⬝ᵥ 1 = 4 = n p`. -/
theorem erratum_lemma1_kronecker_nonunique :
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.kroneckerMap (· * ·) twoCycleMixMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let u₁ : Fin 2 × Fin 2 → ℝ := fun q ↦ if q.2 = 0 then 2 else 0
    let u₂ : Fin 2 × Fin 2 → ℝ := fun q ↦ if q.2 = 1 then 2 else 0
    twoCycleDigraph.IsLoopless ∧
      twoCycleDigraph.IsStronglyConnected ∧
      twoCycleMixMatrix ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      twoCycleMixMatrix.IsPrimitive ∧
      u₁ ≠ u₂ ∧
      (∀ q, 0 ≤ u₁ q) ∧ (∀ q, 0 ≤ u₂ q) ∧
      u₁ ᵥ* A = u₁ ∧ u₂ ᵥ* A = u₂ ∧
      u₁ ⬝ᵥ (fun _ ↦ 1) = 4 ∧ u₂ ⬝ᵥ (fun _ ↦ 1) = 4 := by
  intro A u₁ u₂
  refine ⟨twoCycleDigraph_isLoopless, twoCycleDigraph_isStronglyConnected,
    twoCycleMixMatrix_rowStochastic, twoCycleMixMatrix_isPrimitive, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h (0, 0)
    simp [u₁, u₂] at h0
  · intro q
    rcases q with ⟨i, j⟩
    fin_cases j <;> norm_num [u₁]
  · intro q
    rcases q with ⟨i, j⟩
    fin_cases j <;> norm_num [u₂]
  · ext q
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [A, u₁, twoCycleMixMatrix, Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  · ext q
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [A, u₂, twoCycleMixMatrix, Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  · simp [u₁, dotProduct, Fintype.sum_prod_type]
    norm_num
  · simp [u₂, dotProduct, Fintype.sum_prod_type]
    norm_num

private lemma not_isSchurStable_of_fixed_vec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hv : v ≠ 0) (hMv : M *ᵥ v = (1 : ℝ) • v) :
    ¬ M.IsSchurStable := by
  intro hschur
  have hmem : (1 : ℂ) ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul]
    intro hunit
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    let vc : n → ℂ := fun q ↦ ((v q : ℝ) : ℂ)
    have hvc_ne : vc ≠ 0 := by
      intro h0
      apply hv
      ext q
      exact Complex.ofReal_eq_zero.mp (congrFun h0 q)
    have hvc_ker : ((1 : Matrix n n ℂ) - M.map Complex.ofRealHom) *ᵥ vc = 0 := by
      ext q
      have hq := congrFun hMv q
      simp only [one_smul] at hq
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have hmap : (M.map Complex.ofRealHom *ᵥ vc) q = ((M *ᵥ v) q : ℂ) := by
        simp [Matrix.mulVec, dotProduct, vc]
      rw [hmap, hq]
      simp [vc]
    exact hvc_ne (hinj (hvc_ker.trans (Matrix.mulVec_zero _).symm))
  have hnorm :=
    (Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hschur) (1 : ℂ) hmem
  norm_num at hnorm

/-- **Counterexample to `Lemma 2` (`\label{lemma4}`, L419–L420)**: for `n = 2, p = 2` on the
same system with `u = 1_4` (`u ᵥ* A = u`, `u ⬝ᵥ 1 = 4`), the deflated matrix
`M_kron = A - (1 / 2) • (1_4 uᵀ)` fixes `v = [1, -1, 1, -1]ᵀ ≠ 0`, so `1` is an eigenvalue of
`M_kron` and `¬ M_kron.IsSchurStable`. -/
theorem erratum_lemma2_kronecker_spectral_radius :
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.kroneckerMap (· * ·) twoCycleMixMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let u : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let M_kron : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      A - (1 / 2 : ℝ) • Matrix.of fun (_ q : Fin 2 × Fin 2) ↦ u q
    let v : Fin 2 × Fin 2 → ℝ := fun q ↦ if q.2 = 0 then 1 else -1
    u ᵥ* A = u ∧ u ⬝ᵥ (fun _ ↦ 1) = 4 ∧ v ≠ 0 ∧ M_kron *ᵥ v = (1 : ℝ) • v ∧
      ¬ M_kron.IsSchurStable := by
  intro A u M_kron v
  have huA : u ᵥ* A = u := by
    ext q
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [A, u, twoCycleMixMatrix, Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  have hu_sum : u ⬝ᵥ (fun _ ↦ 1) = 4 := by
    simp [u, dotProduct]
  have hv_ne : v ≠ 0 := by
    intro h0
    have h := congrFun h0 (0, 0)
    simp [v] at h
  have hMv : M_kron *ᵥ v = (1 : ℝ) • v := by
    ext q
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [M_kron, A, u, v, twoCycleMixMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  exact ⟨huA, hu_sum, hv_ne, hMv, not_isSchurStable_of_fixed_vec hv_ne hMv⟩

/-- **Counterexample to `Lemma 2` under `1 / (n p)` normalization**: for
`n = 2, p = 2` on the same system with `u = 1_4` (`u ᵥ* A = u`, `u ⬝ᵥ 1 = 4`), even when
deflating by `(1 / 4) • (1_4 uᵀ)` (`1 / (n p)`), `M_kron_np = A - (1 / 4) • (1_4 uᵀ)` still fixes
`v = [1, -1, 1, -1]ᵀ ≠ 0`, so `1` is an eigenvalue of `M_kron_np` and
`¬ M_kron_np.IsSchurStable`. -/
theorem erratum_lemma2_kronecker_np_norm_spectral_radius :
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.kroneckerMap (· * ·) twoCycleMixMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let u : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let M_kron_np : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      A - (1 / 4 : ℝ) • Matrix.of fun (_ q : Fin 2 × Fin 2) ↦ u q
    let v : Fin 2 × Fin 2 → ℝ := fun q ↦ if q.2 = 0 then 1 else -1
    u ᵥ* A = u ∧ u ⬝ᵥ (fun _ ↦ 1) = 4 ∧ v ≠ 0 ∧ M_kron_np *ᵥ v = (1 : ℝ) • v ∧
      ¬ M_kron_np.IsSchurStable := by
  intro A u M_kron_np v
  have huA : u ᵥ* A = u := by
    ext q
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [A, u, twoCycleMixMatrix, Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  have hu_sum : u ⬝ᵥ (fun _ ↦ 1) = 4 := by
    simp [u, dotProduct]
  have hv_ne : v ≠ 0 := by
    intro h0
    have h := congrFun h0 (0, 0)
    simp [v] at h
  have hMv : M_kron_np *ᵥ v = (1 : ℝ) • v := by
    ext q
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [M_kron_np, A, u, v, twoCycleMixMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  exact ⟨huA, hu_sum, hv_ne, hMv, not_isSchurStable_of_fixed_vec hv_ne hMv⟩

end KroneckerErrata

/-! ### 2. Early Hankel Rank Loss Counterexample (`Algorithm 1` & `Theorem 1(1)`) -/

section HankelErratum

/-- **Counterexample to `Algorithm 1` first-defective-Hankel stopping rule (`pr_arxiv.tex`
L315–L316, L427)**: on the strongly connected loopless `2`-cycle `twoCycleDigraph` with admissible
step-`0` weights `p₀ _ _ = 1 / 6`, `aβα₀ _ = 2 / 3` and positive initial decomposition
`x₀ _ = 5 / 2`, `xα₀ _ = 3`, `xβ₀ _ = 2`, the true reduced polynomial degree at node `0` satisfies
`1 ≤ prftpsDegree twoCycleDigraph 0` (`stopThreshold ≥ 5`), yet `(xα(k), xβ(k)) = (3, 2)` for all
`k ≥ 1`, so the `1 × 1` Hankel matrix `prftpsHankel ... 0 1` vanishes (`¬ IsUnit`), causing
premature termination at `m = 1` with threshold `3 < 5`. -/
theorem erratum_alg1_hankel_early_rank_loss :
    let p₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 6 : ℝ)
    let aβα₀ : Fin 2 → ℝ := fun _ ↦ (2 / 3 : ℝ)
    let x₀ : Fin 2 → ℝ := fun _ ↦ (5 / 2 : ℝ)
    let xα₀ : Fin 2 → ℝ := fun _ ↦ (3 : ℝ)
    let xβ₀ : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)
    IsZeroStepWeight twoCycleDigraph p₀ aβα₀ ∧
      IsDecompInit x₀ xα₀ xβ₀ ∧
      1 ≤ prftpsDegree twoCycleDigraph 0 ∧
      5 ≤ stopThreshold twoCycleDigraph 0 ∧
      ¬ IsUnit (prftpsHankel twoCycleDigraph p₀ aβα₀ xα₀ xβ₀ 0 1) := by
  intro p₀ aβα₀ x₀ xα₀ xβ₀
  classical
  have hadj2 : ∀ u v : Fin 2, twoCycleDigraph.Adj u v ↔ u ≠ v := fun _ _ ↦ Iff.rfl
  have hw : IsZeroStepWeight twoCycleDigraph p₀ aβα₀ := by
    refine isZeroStepWeight_iff.mpr ⟨fun i r hadj hne ↦ ?_, fun i ↦ ?_⟩
    · exact False.elim (hadj ((hadj2 i r).mpr hne))
    · simp only [p₀, aβα₀, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
  have hinit : IsDecompInit x₀ xα₀ xβ₀ := by
    refine isDecompInit_iff.mpr fun i ↦ ?_
    norm_num [x₀, xα₀, xβ₀]
  have hdeg_pos : 1 ≤ prftpsDegree twoCycleDigraph 0 := by
    by_contra h0
    have hd0 : prftpsDegree twoCycleDigraph 0 = 0 := by omega
    have hpoly_deg : (prftpsPairReducedPoly twoCycleDigraph 0).natDegree = 0 := by
      rwa [← prftpsDegree_def]
    have hmonic : (prftpsPairReducedPoly twoCycleDigraph 0).Monic := by
      rw [prftpsPairReducedPoly_def]
      refine Matrix.monic_pairReducedPoly ?_
      rw [← prftpsPairMinpoly_def]
      exact isRoot_one_prftpsPairMinpoly twoCycleDigraph_isLoopless
        twoCycleDigraph_isStronglyConnected 0
    have hpoly_one : prftpsPairReducedPoly twoCycleDigraph 0 = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hmonic hpoly_deg
    have hann := prftpsPairReducedPoly_eq_pairMinpoly_sub
      twoCycleDigraph_isLoopless twoCycleDigraph_isStronglyConnected 0
    rw [hpoly_one] at hann
    have hvec := Matrix.vecMul_aeval_pairMinpoly (prftpsBlockMatrix twoCycleDigraph)
      (prftpsBasis (Fin 2) 0 ᵥ* (prftpsBlockMatrix twoCycleDigraph - 1))
    rw [← hann, map_one, Matrix.vecMul_one] at hvec
    have hentry := congrFun hvec (Sum.inr 0)
    simp [prftpsBasis_def, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      prftpsBlockMatrix_inl_inr, prftpsBlockMatrix_inr_inr] at hentry
  have hstop : 5 ≤ stopThreshold twoCycleDigraph 0 := by
    rw [stopThreshold_def]
    omega
  have hdeg1 : ∀ i : Fin 2, twoCycleDigraph.outDegree i = 1 := by
    intro i
    rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Fin.sum_univ_two]
    fin_cases i <;> simp [hadj2]
  have hconst : ∀ m : ℕ,
      prftpsJointTraj twoCycleDigraph p₀ aβα₀ xα₀ xβ₀ (m + 1) =
        fun s : Fin 2 ⊕ Fin 2 ↦
          Sum.elim (fun _ : Fin 2 ↦ (3 : ℝ)) (fun _ : Fin 2 ↦ (2 : ℝ)) s := by
    intro m
    induction m with
    | zero =>
      ext s
      rcases s with i | i <;>
        fin_cases i <;>
        simp [p₀, aβα₀, xα₀, xβ₀, prftpsJointTraj_one, packDecomp_inl, packDecomp_inr,
          prftpsAlphaOne_def, prftpsBetaOne_def] <;>
        norm_num
    | succ m ih =>
      rw [prftpsJointTraj_succ_succ, ih]
      ext s
      rcases s with i | i <;>
        fin_cases i <;>
        simp only [Matrix.vecApply_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          prftpsBlockMatrix_inl_inl, prftpsBlockMatrix_inl_inr, prftpsBlockMatrix_inr_inl,
          prftpsBlockMatrix_inr_inr, prftpsSubMatrix_apply, prftpsLinkWeight_apply,
          prftpsDiagMatrix_def, hdeg1, Sum.elim_inl, Sum.elim_inr] <;>
        simp [hadj2, prftpsDiagWeight_def, hdeg1] <;>
        norm_num
  have hsing : ¬ IsUnit (prftpsHankel twoCycleDigraph p₀ aβα₀ xα₀ xβ₀ 0 1) := by
    intro hu
    have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    have hzero : (prftpsHankel twoCycleDigraph p₀ aβα₀ xα₀ xβ₀ 0 1).det = 0 := by
      simp only [prftpsHankel_def, NumericalAnalysis.hankelMatrix_apply, Matrix.det_fin_one,
        Fin.val_zero, add_zero, prftpsDiffSeq_def, prftpsAlphaTraj_def]
      rw [hconst 1, hconst 0]
      simp
    exact hdet hzero
  exact ⟨hw, hinit, hdeg_pos, hstop, hsing⟩

end HankelErratum

/-! ### 3. Zero Initial `α`-Substate Privacy Counterexample (`Theorem 2(1)`, `Appendix B`) -/

section PrivacyErratum

/-- Strongly connected loopless `3`-node digraph (`0 → 1 → 2 → 0` with chord `0 → 2`) used in the
privacy counterexample `erratum_theorem2_zero_alpha_init`. -/
def threeNodeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2)

private lemma threeNodeDigraph_adj (u v : Fin 3) :
    threeNodeDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2) := by
  rfl

private lemma threeNodeDigraph_isLoopless : threeNodeDigraph.IsLoopless := by
  intro u h
  fin_cases u <;> simp [threeNodeDigraph_adj] at h

private lemma threeNodeDigraph_isStronglyConnected : threeNodeDigraph.IsStronglyConnected := by
  intro u v
  have h01 : Relation.ReflTransGen threeNodeDigraph.Adj 0 1 :=
    Relation.ReflTransGen.single (by simp [threeNodeDigraph_adj])
  have h12 : Relation.ReflTransGen threeNodeDigraph.Adj 1 2 :=
    Relation.ReflTransGen.single (by simp [threeNodeDigraph_adj])
  have h20 : Relation.ReflTransGen threeNodeDigraph.Adj 2 0 :=
    Relation.ReflTransGen.single (by simp [threeNodeDigraph_adj])
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact h01
  · exact h01.trans h12
  · exact h12.trans h20
  · exact Relation.ReflTransGen.refl
  · exact h12
  · exact h20
  · exact h20.trans h01
  · exact Relation.ReflTransGen.refl

private lemma threeNodeDigraph_outDegree_zero : threeNodeDigraph.outDegree 0 = 2 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Fin.sum_univ_three]
  simp [threeNodeDigraph_adj]

private lemma threeNodeDigraph_outDegree_two : threeNodeDigraph.outDegree 2 = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Fin.sum_univ_three]
  simp [threeNodeDigraph_adj]

private lemma isZeroStepWeight_pushSum {V : Type*} [Fintype V] {G : Digraph V}
    (hloop : G.IsLoopless) : IsZeroStepWeight G (pushSumMatrix G) (0 : V → ℝ) := by
  classical
  refine isZeroStepWeight_iff.mpr ⟨fun i r hadj hne ↦ ?_, fun i ↦ ?_⟩
  · rw [pushSumMatrix_apply, pushSumWeight_apply]
    simp [hne.symm, hadj]
  · rw [Pi.zero_apply, add_zero]
    exact Matrix.sum_col_of_mem_colStochastic (pushSumMatrix_mem_colStochastic G hloop) i

/-- **Counterexample to unguarded `Theorem 2(1)` (`\label{t2}`, L475–L479)**: on the strongly
connected loopless `3`-node digraph `threeNodeDigraph` (`0 → 1 → 2 → 0` with chord `0 → 2`),
for target node `j = 0`, curious set `N = {2}` (`0 ∉ N` and legitimate out-neighbor `1 ∈ N_0^+ \ N`,
so `N_0^+ ∪ N_0^- ⊈ N`), admissible step-`0` weights `p₀ = pushSumMatrix threeNodeDigraph`
(`aβα₀ = 0`), and initial decomposition `x₀ _ = 1`, `xα₀ = ![0, 1, 1]`, `xβ₀ = ![2, 1, 1]`
(so `x_{0,1}^α(0) = 0`), any indistinguishable initial state `x' ∈ honestCuriousUncertainty ... 1 0`
must equal `1`, so `Metric.ediam (honestCuriousUncertainty ...) = 0 ≠ ⊤`. -/
theorem erratum_theorem2_zero_alpha_init :
    let N : Set (Fin 3) := {2}
    let p₀ : Matrix (Fin 3) (Fin 3) ℝ := pushSumMatrix threeNodeDigraph
    let aβα₀ : Fin 3 → ℝ := 0
    let x₀ : Fin 3 → ℝ := fun _ ↦ 1
    let xα₀ : Fin 3 → ℝ := ![0, 1, 1]
    let xβ₀ : Fin 3 → ℝ := ![2, 1, 1]
    threeNodeDigraph.IsLoopless ∧
      threeNodeDigraph.IsStronglyConnected ∧
      IsZeroStepWeight threeNodeDigraph p₀ aβα₀ ∧
      IsDecompInit x₀ xα₀ xβ₀ ∧
      (0 : Fin 3) ∉ N ∧
      (1 : Fin 3) ∈ threeNodeDigraph.outNeighborSet 0 \ N ∧
      Metric.ediam (honestCuriousUncertainty threeNodeDigraph N p₀ aβα₀ xα₀ xβ₀ 1 0) = 0 := by
  intro N p₀ aβα₀ x₀ xα₀ xβ₀
  classical
  have hinit : IsDecompInit x₀ xα₀ xβ₀ :=
    isDecompInit_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀, xα₀, xβ₀]
  have hjN : (0 : Fin 3) ∉ N := by simp [N]
  have h1_leg : (1 : Fin 3) ∈ threeNodeDigraph.outNeighborSet 0 \ N := by
    simp [N, threeNodeDigraph_adj]
  have hsub : honestCuriousUncertainty threeNodeDigraph N p₀ aβα₀ xα₀ xβ₀ 1 0 ⊆ {(1 : ℝ)} := by
    intro x' hx'
    obtain ⟨p₀', aβα₀', x₀', xα₀', xβ₀', hw', hinit', hx0', hobs⟩ :=
      mem_honestCuriousUncertainty_iff.mp hx'
    have hobs0 := hobs 0 (by omega)
    have hobs1 := hobs 1 (by omega)
    let a₂ : N := ⟨2, by simp [N]⟩
    have h0_in_2 : (0 : Fin 3) ∈ threeNodeDigraph.inNeighborSet 2 := by
      simp [threeNodeDigraph_adj]
    let e02 : threeNodeDigraph.inNeighborSet 2 := ⟨0, h0_in_2⟩
    have hp0_01 : p₀' 0 1 = 0 :=
      (isZeroStepWeight_iff.mp hw').1 1 0 (by simp [threeNodeDigraph_adj]) (by decide)
    have hp0_02 : p₀' 0 2 = (1 / 2 : ℝ) := by
      have h := congrFun (congrArg HonestCuriousObs.outWeight hobs0) a₂
      have h0 := congrFun h 0
      simp only [honestCuriousObs_outWeight, ↓reduceIte, a₂, p₀, pushSumMatrix_apply,
        pushSumWeight_apply, threeNodeDigraph_outDegree_two, threeNodeDigraph_adj] at h0
      norm_num at h0
      exact h0
    have hxa2 : xα₀' 2 = 1 := by
      have h := congrFun (congrArg HonestCuriousObs.alphaSub hobs0) a₂
      simpa [prftpsAlphaTraj_def, prftpsJointTraj_zero, packDecomp_inl, a₂, xα₀] using h
    have hxa0_zero : xα₀' 0 = 0 := by
      have h := congrFun (congrArg HonestCuriousObs.inAlphaSub hobs0) a₂
      have h0 := congrFun h e02
      simpa [prftpsAlphaTraj_def, prftpsJointTraj_zero, packDecomp_inl, a₂, e02, xα₀] using h0
    have hxb0_two : xβ₀' 0 = 2 := by
      have h := congrFun (congrArg HonestCuriousObs.inAlphaSub hobs1) a₂
      have h0 := congrFun h e02
      have h0' :
          p₀' 0 0 * xα₀' 0 + p₀' 0 1 * xα₀' 1 + p₀' 0 2 * xα₀' 2 + xβ₀' 0 =
            (1 + 1 : ℝ)⁻¹ + 2 := by
        simpa [honestCuriousObs_inAlphaSub, prftpsAlphaTraj_def, prftpsJointTraj_one,
          packDecomp_inl, prftpsAlphaOne_def, Fin.sum_univ_three, smul_eq_mul, a₂, e02, p₀,
          xα₀, xβ₀, pushSumMatrix_apply, pushSumWeight_apply, threeNodeDigraph_outDegree_zero,
          threeNodeDigraph_outDegree_two, threeNodeDigraph_adj] using h0
      rw [hxa0_zero, hp0_01, hp0_02, hxa2] at h0'
      norm_num at h0'
      linarith
    have hd0 := (isDecompInit_iff.mp hinit') 0
    rw [hxb0_two, hxa0_zero, hx0', smul_eq_mul] at hd0
    simp only [mem_singleton_iff]
    linarith
  have hdiam :
      Metric.ediam (honestCuriousUncertainty threeNodeDigraph N p₀ aβα₀ xα₀ xβ₀ 1 0) = 0 :=
    le_antisymm ((Metric.ediam_mono hsub).trans (by simp)) bot_le
  exact ⟨threeNodeDigraph_isLoopless, threeNodeDigraph_isStronglyConnected,
    isZeroStepWeight_pushSum threeNodeDigraph_isLoopless, hinit, hjN, h1_leg, hdiam⟩

/-- **Counterexample to unguarded `Theorem 2(1)` when `j ∈ N`**: on the strongly
connected loopless `3`-node digraph `threeNodeDigraph` (`0 → 1 → 2 → 0` with chord `0 → 2`), with
curious set `N = {0}` (`0 ∈ N` while `1 ∈ N_0^+ \ N` and `2 ∈ N_0^- \ N`, so
`N_0^+ ∪ N_0^- ⊈ N`) and all initial `α`-substates nonzero (`xα₀ = ![1, 1, 1]`,
`xβ₀ = ![1, 1, 1]`, `x₀ _ = 1`, `p₀ = pushSumMatrix threeNodeDigraph`, `aβα₀ = 0`), step-`0`
curious observations already fix `xα₀' 0 = 1` and `xβ₀' 0 = 1`, so
`Metric.ediam (honestCuriousUncertainty threeNodeDigraph N p₀ aβα₀ xα₀ xβ₀ 0 0) = 0`. -/
theorem erratum_theorem2_target_in_curious :
    let N : Set (Fin 3) := {0}
    let p₀ : Matrix (Fin 3) (Fin 3) ℝ := pushSumMatrix threeNodeDigraph
    let aβα₀ : Fin 3 → ℝ := 0
    let x₀ : Fin 3 → ℝ := fun _ ↦ 1
    let xα₀ : Fin 3 → ℝ := ![1, 1, 1]
    let xβ₀ : Fin 3 → ℝ := ![1, 1, 1]
    threeNodeDigraph.IsLoopless ∧
      threeNodeDigraph.IsStronglyConnected ∧
      IsZeroStepWeight threeNodeDigraph p₀ aβα₀ ∧
      IsDecompInit x₀ xα₀ xβ₀ ∧
      (0 : Fin 3) ∈ N ∧
      (1 : Fin 3) ∈ threeNodeDigraph.outNeighborSet 0 \ N ∧
      (2 : Fin 3) ∈ threeNodeDigraph.inNeighborSet 0 \ N ∧
      (∀ i : Fin 3, xα₀ i ≠ 0) ∧
      Metric.ediam (honestCuriousUncertainty threeNodeDigraph N p₀ aβα₀ xα₀ xβ₀ 0 0) = 0 := by
  intro N p₀ aβα₀ x₀ xα₀ xβ₀
  have hinit : IsDecompInit x₀ xα₀ xβ₀ :=
    isDecompInit_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀, xα₀, xβ₀]
  have hjN : (0 : Fin 3) ∈ N := by simp [N]
  have h1_leg : (1 : Fin 3) ∈ threeNodeDigraph.outNeighborSet 0 \ N := by
    simp [N, threeNodeDigraph_adj]
  have h2_leg : (2 : Fin 3) ∈ threeNodeDigraph.inNeighborSet 0 \ N := by
    simp [N, threeNodeDigraph_adj]
  have halpha_ne : ∀ i : Fin 3, xα₀ i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [xα₀]
  have hsub : honestCuriousUncertainty threeNodeDigraph N p₀ aβα₀ xα₀ xβ₀ 0 0 ⊆ {(1 : ℝ)} := by
    intro x' hx'
    obtain ⟨_, _, x₀', xα₀', xβ₀', _, hinit', hx0', hobs⟩ :=
      mem_honestCuriousUncertainty_iff.mp hx'
    have hobs0 := hobs 0 (by omega)
    let a₀ : N := ⟨0, by simp [N]⟩
    have hxa0 : xα₀' 0 = 1 := by
      have h := congrFun (congrArg HonestCuriousObs.alphaSub hobs0) a₀
      simpa [prftpsAlphaTraj_def, prftpsJointTraj_zero, packDecomp_inl, a₀, xα₀] using h
    have hxb0 : xβ₀' 0 = 1 := by
      have h := congrFun (congrArg HonestCuriousObs.betaSub hobs0) a₀
      simpa [prftpsBetaTraj_def, prftpsJointTraj_zero, packDecomp_inr, a₀, xβ₀] using h
    have hd0 := (isDecompInit_iff.mp hinit') 0
    rw [hxb0, hxa0, hx0', smul_eq_mul] at hd0
    simp only [mem_singleton_iff]
    linarith
  have hdiam :
      Metric.ediam (honestCuriousUncertainty threeNodeDigraph N p₀ aβα₀ xα₀ xβ₀ 0 0) = 0 :=
    le_antisymm ((Metric.ediam_mono hsub).trans (by simp)) bot_le
  exact ⟨threeNodeDigraph_isLoopless, threeNodeDigraph_isStronglyConnected,
    isZeroStepWeight_pushSum threeNodeDigraph_isLoopless, hinit, hjN, h1_leg, h2_leg, halpha_ne,
    hdiam⟩

/-- Directed `3`-cycle (`0 → 1 → 2 → 0`) used in the eavesdropper edge-orientation
counterexample `erratum_theorem2_eavesdropper_orientation`. -/
def cycleThreeDigraph : Digraph (Fin 3) where
  Adj u v := v = u + 1

private lemma cycleThreeDigraph_isLoopless : cycleThreeDigraph.IsLoopless := by
  intro u h
  fin_cases u <;> simp [cycleThreeDigraph] at h

private lemma cycleThreeDigraph_isStronglyConnected : cycleThreeDigraph.IsStronglyConnected := by
  intro u v
  have h01 : Relation.ReflTransGen cycleThreeDigraph.Adj 0 1 :=
    Relation.ReflTransGen.single (by simp [cycleThreeDigraph])
  have h12 : Relation.ReflTransGen cycleThreeDigraph.Adj 1 2 :=
    Relation.ReflTransGen.single (by simp [cycleThreeDigraph])
  have h20 : Relation.ReflTransGen cycleThreeDigraph.Adj 2 0 :=
    Relation.ReflTransGen.single (by simp [cycleThreeDigraph])
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact h01
  · exact h01.trans h12
  · exact h12.trans h20
  · exact Relation.ReflTransGen.refl
  · exact h12
  · exact h20
  · exact h20.trans h01
  · exact Relation.ReflTransGen.refl

private lemma cycleThreeDigraph_outDegree (i : Fin 3) : cycleThreeDigraph.outDegree i = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Fin.sum_univ_three]
  fin_cases i <;> simp [cycleThreeDigraph]

/-- **Counterexample to unguarded `Theorem 2(2)` under reversed edge orientation**:
on the strongly connected loopless `3`-cycle `cycleThreeDigraph` (`0 → 1 → 2 → 0`) with
`E_R = {(1, 0), (2, 1), (0, 2)}` (every directed edge of `cycleThreeDigraph` is eavesdropped!) and
all initial `α`-substates nonzero (`xα₀ = ![1, 1, 1]`, `xβ₀ = ![1, 1, 1]`, `x₀ _ = 1`,
`p₀ = pushSumMatrix cycleThreeDigraph`, `aβα₀ = 0`), for `j = 0` and out-neighbor
`1 ∈ cycleThreeDigraph.outNeighborSet 0`, `(0, 1) ∉ E_R` and `(1, 1) ∉ E_R` (satisfying the
literal unoriented `Theorem 2(2)` condition), yet `eavesdropperUncertainty ... 2 0 ⊆ {1}` and
`Metric.ediam (eavesdropperUncertainty cycleThreeDigraph E_R p₀ aβα₀ xα₀ xβ₀ 2 0) = 0`. -/
theorem erratum_theorem2_eavesdropper_orientation :
    let E_R : Set (Fin 3 × Fin 3) := {(1, 0), (2, 1), (0, 2)}
    let p₀ : Matrix (Fin 3) (Fin 3) ℝ := pushSumMatrix cycleThreeDigraph
    let aβα₀ : Fin 3 → ℝ := 0
    let x₀ : Fin 3 → ℝ := fun _ ↦ 1
    let xα₀ : Fin 3 → ℝ := ![1, 1, 1]
    let xβ₀ : Fin 3 → ℝ := ![1, 1, 1]
    cycleThreeDigraph.IsLoopless ∧
      cycleThreeDigraph.IsStronglyConnected ∧
      IsZeroStepWeight cycleThreeDigraph p₀ aβα₀ ∧
      IsDecompInit x₀ xα₀ xβ₀ ∧
      (1 : Fin 3) ∈ cycleThreeDigraph.outNeighborSet 0 ∧
      (0, 1) ∉ E_R ∧
      (1, 1) ∉ E_R ∧
      (∀ i : Fin 3, xα₀ i ≠ 0) ∧
      eavesdropperUncertainty cycleThreeDigraph E_R p₀ aβα₀ xα₀ xβ₀ 2 0 ⊆ {(1 : ℝ)} ∧
      Metric.ediam (eavesdropperUncertainty cycleThreeDigraph E_R p₀ aβα₀ xα₀ xβ₀ 2 0) = 0 := by
  intro E_R p₀ aβα₀ x₀ xα₀ xβ₀
  classical
  have hinit : IsDecompInit x₀ xα₀ xβ₀ :=
    isDecompInit_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀, xα₀, xβ₀]
  have h1_out : (1 : Fin 3) ∈ cycleThreeDigraph.outNeighborSet 0 := by
    simp [cycleThreeDigraph]
  have h01_nmem : ((0 : Fin 3), (1 : Fin 3)) ∉ E_R := by simp [E_R]
  have h11_nmem : ((1 : Fin 3), (1 : Fin 3)) ∉ E_R := by simp [E_R]
  have halpha_ne : ∀ i : Fin 3, xα₀ i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [xα₀]
  have hsub : eavesdropperUncertainty cycleThreeDigraph E_R p₀ aβα₀ xα₀ xβ₀ 2 0 ⊆ {(1 : ℝ)} := by
    intro x' hx'
    obtain ⟨p₀', aβα₀', x₀', xα₀', xβ₀', hw', hinit', hx0', hobs⟩ :=
      mem_eavesdropperUncertainty_iff.mp hx'
    have hobs0 := hobs 0 (by omega)
    have hobs1 := hobs 1 (by omega)
    have hobs2 := hobs 2 (by omega)
    let e10 : E_R := ⟨(1, 0), by simp [E_R]⟩
    let e21 : E_R := ⟨(2, 1), by simp [E_R]⟩
    let e02 : E_R := ⟨(0, 2), by simp [E_R]⟩
    have hxa0 : xα₀' 0 = 1 := by
      have h := congrFun (congrArg EavesdropperObs.senderAlpha hobs0) e10
      simpa [prftpsAlphaTraj_def, prftpsJointTraj_zero, packDecomp_inl, e10, xα₀] using h
    have hxa1 : xα₀' 1 = 1 := by
      have h := congrFun (congrArg EavesdropperObs.senderAlpha hobs0) e21
      simpa [prftpsAlphaTraj_def, prftpsJointTraj_zero, packDecomp_inl, e21, xα₀] using h
    have hxa2 : xα₀' 2 = 1 := by
      have h := congrFun (congrArg EavesdropperObs.senderAlpha hobs0) e02
      simpa [prftpsAlphaTraj_def, prftpsJointTraj_zero, packDecomp_inl, e02, xα₀] using h
    have hp0_10 : p₀' 1 0 = (1 / 2 : ℝ) := by
      have h := congrFun (congrArg EavesdropperObs.edgeWeight hobs0) e10
      simp only [eavesdropperObs_edgeWeight, ↓reduceIte, e10, p₀, pushSumMatrix_apply,
        pushSumWeight_apply, cycleThreeDigraph_outDegree] at h
      simp only [cycleThreeDigraph] at h
      norm_num at h
      exact h
    have hp0_02 : p₀' 0 2 = (1 / 2 : ℝ) := by
      have h := congrFun (congrArg EavesdropperObs.edgeWeight hobs0) e02
      simp only [eavesdropperObs_edgeWeight, ↓reduceIte, e02, p₀, pushSumMatrix_apply,
        pushSumWeight_apply, cycleThreeDigraph_outDegree] at h
      simp only [cycleThreeDigraph] at h
      norm_num at h
      exact h
    have hp0_20 : p₀' 2 0 = 0 :=
      (isZeroStepWeight_iff.mp hw').1 0 2 (by simp [cycleThreeDigraph]) (by decide)
    have hp0_01 : p₀' 0 1 = 0 :=
      (isZeroStepWeight_iff.mp hw').1 1 0 (by simp [cycleThreeDigraph]) (by decide)
    have hcol0 : p₀' 0 0 + aβα₀' 0 = (1 / 2 : ℝ) := by
      have hc := (isZeroStepWeight_iff.mp hw').2 0
      rw [Fin.sum_univ_three, hp0_10, hp0_20] at hc
      linarith
    have halpha1_all : ∀ q : Fin 3,
        prftpsAlphaTraj cycleThreeDigraph p₀' aβα₀' xα₀' xβ₀' 1 q =
          prftpsAlphaTraj cycleThreeDigraph p₀ aβα₀ xα₀ xβ₀ 1 q := by
      intro q
      fin_cases q
      · simpa [eavesdropperObs_senderAlpha, e10] using
          congrFun (congrArg EavesdropperObs.senderAlpha hobs1) e10
      · simpa [eavesdropperObs_senderAlpha, e21] using
          congrFun (congrArg EavesdropperObs.senderAlpha hobs1) e21
      · simpa [eavesdropperObs_senderAlpha, e02] using
          congrFun (congrArg EavesdropperObs.senderAlpha hobs1) e02
    have hp00_xb0 : p₀' 0 0 + xβ₀' 0 = (3 / 2 : ℝ) := by
      have h1 := halpha1_all 0
      simp only [prftpsAlphaTraj_def, prftpsJointTraj_one, packDecomp_inl, prftpsAlphaOne_def,
        Fin.sum_univ_three, smul_eq_mul, p₀, xα₀, xβ₀, pushSumMatrix_apply, pushSumWeight_apply,
        cycleThreeDigraph_outDegree] at h1
      simp only [cycleThreeDigraph] at h1
      rw [hxa0, hxa1, hxa2, hp0_01, hp0_02] at h1
      norm_num at h1
      linarith
    have haba0 : aβα₀' 0 = 0 := by
      have h2 :
          prftpsAlphaTraj cycleThreeDigraph p₀' aβα₀' xα₀' xβ₀' 2 0 =
            prftpsAlphaTraj cycleThreeDigraph p₀ aβα₀ xα₀ xβ₀ 2 0 := by
        simpa only [eavesdropperObs_senderAlpha, e10] using
          congrFun (congrArg EavesdropperObs.senderAlpha hobs2) e10
      simp only [prftpsAlphaTraj_def, prftpsJointTraj_succ_succ, Matrix.vecApply_apply,
        Fintype.sum_sum_type, prftpsBlockMatrix_inl_inl, prftpsBlockMatrix_inl_inr,
        prftpsSubMatrix_apply, Nat.zero_add, smul_eq_mul] at h2
      simp only [← prftpsAlphaTraj_def, ← prftpsBetaTraj_def] at h2
      have hsum_alpha :
          (∑ q : Fin 3,
            prftpsLinkWeight cycleThreeDigraph 0 q *
              prftpsAlphaTraj cycleThreeDigraph p₀' aβα₀' xα₀' xβ₀' 1 q) =
          (∑ q : Fin 3,
            prftpsLinkWeight cycleThreeDigraph 0 q *
              prftpsAlphaTraj cycleThreeDigraph p₀ aβα₀ xα₀ xβ₀ 1 q) :=
        Finset.sum_congr rfl fun q _ ↦ by rw [halpha1_all q]
      rw [hsum_alpha] at h2
      have hbeta := add_left_cancel h2
      simp [prftpsBetaTraj_def, prftpsJointTraj_one, packDecomp_inr,
        prftpsBetaOne_def, smul_eq_mul, aβα₀, hxa0] at hbeta
      linarith
    have hp0_00 : p₀' 0 0 = (1 / 2 : ℝ) := by linarith
    have hxb0 : xβ₀' 0 = 1 := by linarith
    have hd0 := (isDecompInit_iff.mp hinit') 0
    rw [hxb0, hxa0, hx0', smul_eq_mul] at hd0
    simp only [mem_singleton_iff]
    linarith
  have hdiam :
      Metric.ediam (eavesdropperUncertainty cycleThreeDigraph E_R p₀ aβα₀ xα₀ xβ₀ 2 0) = 0 :=
    le_antisymm ((Metric.ediam_mono hsub).trans (by simp)) bot_le
  exact ⟨cycleThreeDigraph_isLoopless, cycleThreeDigraph_isStronglyConnected,
    isZeroStepWeight_pushSum cycleThreeDigraph_isLoopless, hinit, h1_out, h01_nmem, h11_nmem,
    halpha_ne, hsub, hdiam⟩

/-- **Counterexample to unguarded `Theorem 2(2)` when `x_{j,1}^α(0) = 0`**: on the
strongly connected loopless `3`-node digraph `threeNodeDigraph` (`0 → 1 → 2 → 0` with chord
`0 → 2`), with `E_R = {(1, 0), (2, 1), (0, 2)}` so the true outgoing arc `(2, 0) ∉ E_R` for
`2 ∈ threeNodeDigraph.outNeighborSet 0` and self-loop `(0, 0) ∉ E_R` are both unmonitored, if
`xα₀ = ![0, 1, 1]` and `xβ₀ = ![2, 1, 1]` (`x_{0,1}^α(0) = 0`), then
`Metric.ediam (eavesdropperUncertainty threeNodeDigraph E_R p₀ aβα₀ xα₀ xβ₀ 1 0) = 0`. -/
theorem erratum_theorem2_eavesdropper_zero_alpha_init :
    let E_R : Set (Fin 3 × Fin 3) := {(1, 0), (2, 1), (0, 2)}
    let p₀ : Matrix (Fin 3) (Fin 3) ℝ := pushSumMatrix threeNodeDigraph
    let aβα₀ : Fin 3 → ℝ := 0
    let x₀ : Fin 3 → ℝ := fun _ ↦ 1
    let xα₀ : Fin 3 → ℝ := ![0, 1, 1]
    let xβ₀ : Fin 3 → ℝ := ![2, 1, 1]
    threeNodeDigraph.IsLoopless ∧
      threeNodeDigraph.IsStronglyConnected ∧
      IsZeroStepWeight threeNodeDigraph p₀ aβα₀ ∧
      IsDecompInit x₀ xα₀ xβ₀ ∧
      (2 : Fin 3) ∈ threeNodeDigraph.outNeighborSet 0 ∧
      (2, 0) ∉ E_R ∧
      (0, 0) ∉ E_R ∧
      Metric.ediam (eavesdropperUncertainty threeNodeDigraph E_R p₀ aβα₀ xα₀ xβ₀ 1 0) = 0 := by
  intro E_R p₀ aβα₀ x₀ xα₀ xβ₀
  classical
  have hinit : IsDecompInit x₀ xα₀ xβ₀ :=
    isDecompInit_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀, xα₀, xβ₀]
  have h2_out : (2 : Fin 3) ∈ threeNodeDigraph.outNeighborSet 0 := by
    simp [threeNodeDigraph_adj]
  have h20_nmem : ((2 : Fin 3), (0 : Fin 3)) ∉ E_R := by simp [E_R]
  have h00_nmem : ((0 : Fin 3), (0 : Fin 3)) ∉ E_R := by simp [E_R]
  have hsub : eavesdropperUncertainty threeNodeDigraph E_R p₀ aβα₀ xα₀ xβ₀ 1 0 ⊆ {(1 : ℝ)} := by
    intro x' hx'
    obtain ⟨p₀', aβα₀', x₀', xα₀', xβ₀', hw', hinit', hx0', hobs⟩ :=
      mem_eavesdropperUncertainty_iff.mp hx'
    have hobs0 := hobs 0 (by omega)
    have hobs1 := hobs 1 (by omega)
    let e10 : E_R := ⟨(1, 0), by simp [E_R]⟩
    let e21 : E_R := ⟨(2, 1), by simp [E_R]⟩
    let e02 : E_R := ⟨(0, 2), by simp [E_R]⟩
    have hxa0 : xα₀' 0 = 0 := by
      have h := congrFun (congrArg EavesdropperObs.senderAlpha hobs0) e10
      simpa [prftpsAlphaTraj_def, prftpsJointTraj_zero, packDecomp_inl, e10, xα₀] using h
    have hxa1 : xα₀' 1 = 1 := by
      have h := congrFun (congrArg EavesdropperObs.senderAlpha hobs0) e21
      simpa [prftpsAlphaTraj_def, prftpsJointTraj_zero, packDecomp_inl, e21, xα₀] using h
    have hxa2 : xα₀' 2 = 1 := by
      have h := congrFun (congrArg EavesdropperObs.senderAlpha hobs0) e02
      simpa [prftpsAlphaTraj_def, prftpsJointTraj_zero, packDecomp_inl, e02, xα₀] using h
    have hp0_02 : p₀' 0 2 = (1 / 2 : ℝ) := by
      have h := congrFun (congrArg EavesdropperObs.edgeWeight hobs0) e02
      simp only [eavesdropperObs_edgeWeight, ↓reduceIte, e02, p₀, pushSumMatrix_apply,
        pushSumWeight_apply, threeNodeDigraph_outDegree_two, threeNodeDigraph_adj] at h
      norm_num at h
      exact h
    have hp0_01 : p₀' 0 1 = 0 :=
      (isZeroStepWeight_iff.mp hw').1 1 0 (by simp [threeNodeDigraph_adj]) (by decide)
    have hxb0 : xβ₀' 0 = 2 := by
      have h1 := congrFun (congrArg EavesdropperObs.senderAlpha hobs1) e10
      have h1' :
          p₀' 0 0 * xα₀' 0 + p₀' 0 1 * xα₀' 1 + p₀' 0 2 * xα₀' 2 + xβ₀' 0 =
            (1 + 1 : ℝ)⁻¹ + 2 := by
        simpa [eavesdropperObs_senderAlpha, e10, prftpsAlphaTraj_def, prftpsJointTraj_one,
          packDecomp_inl, prftpsAlphaOne_def, Fin.sum_univ_three, smul_eq_mul, p₀,
          xα₀, xβ₀, pushSumMatrix_apply, pushSumWeight_apply, threeNodeDigraph_outDegree_zero,
          threeNodeDigraph_outDegree_two, threeNodeDigraph_adj] using h1
      rw [hxa0, hp0_01, hp0_02, hxa2] at h1'
      norm_num at h1'
      linarith
    have hd0 := (isDecompInit_iff.mp hinit') 0
    rw [hxb0, hxa0, hx0', smul_eq_mul] at hd0
    simp only [mem_singleton_iff]
    linarith
  have hdiam :
      Metric.ediam (eavesdropperUncertainty threeNodeDigraph E_R p₀ aβα₀ xα₀ xβ₀ 1 0) = 0 :=
    le_antisymm ((Metric.ediam_mono hsub).trans (by simp)) bot_le
  exact ⟨threeNodeDigraph_isLoopless, threeNodeDigraph_isStronglyConnected,
    isZeroStepWeight_pushSum threeNodeDigraph_isLoopless, hinit, h2_out, h20_nmem, h00_nmem,
    hdiam⟩

end PrivacyErratum

end Papers.arxiv_2305_15202
