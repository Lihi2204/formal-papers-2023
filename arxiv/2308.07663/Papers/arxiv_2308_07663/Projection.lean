module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v3), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07663.CoherenceSVD

/-!
# DBMR as a Projection, Best Frobenius Approximation, and Singular Value Bounds

This module formalizes Section 5 and Appendix B of `arXiv:2308.07663v3` (*Coherent set
identification via
direct low rank maximum likelihood estimation* by Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken,
and Péter Koltai) under standard Lean axioms:
1. **Projection matrices $\Pi, \widetilde{\Pi}$ (Lemma 24)**: `dbmrProjection`,
   `rescaledDBMRProjection`, left stochasticity, symmetry, idempotence, and $p^{-1}$-symmetry.
2. **DBMR projection (Theorem 10, Remark 11, Example 8, Remark 9)**:
   $\lambda \Gamma = \widehat{P} \Pi$, cluster eigenvectors $a^{(k)}$, orthogonality,
   $\mathrm{Ran}\,\Pi$, $\mathrm{rank}\,\Pi = \#\mathrm{Ran}\,\gamma \le r$,
   $(\lambda \Gamma)\hat{p} = \hat{q}$, and the $5 \times 2$ block.
3. **Best Frobenius approximation (Corollary 12)**: $\widetilde{\Lambda} = \widetilde{P}
   \widetilde{\Pi}$, Pythagorean identity, $\lambda' \Gamma = A' \Pi$, and Frobenius minimization.
4. **Singular value and coherence bounds (Section 5.2, Proposition 13)**:
   $\widetilde{\Pi} p^{1/2} = p^{1/2}$, $\sigma_0(\widetilde{P} \widetilde{\Pi}) = 1$,
   $\sigma_i(M \widetilde{\Pi}) \le \sigma_i(M)$, and $\mathcal{C}_k(\hat{p}, \lambda \Gamma) \le
   \mathcal{C}_k(\hat{p}, \widehat{P})$.

## Main declarations
- `dbmrProjection`, `rescaledDBMRProjection`, `isLeftStochastic_dbmrProjection`,
  `rescaledDBMRProjection_transpose`, `dbmrProjection_mul_self`, `rescaledDBMRProjection_mul_self`
- `isWeightedSymmetric_dbmrProjection`, `exampleAssignment5_2`, `clusterEigenvector`,
  `dbmrLambda_mul_eq_empTransitionMatrix_mul_dbmrProjection`, `rank_dbmrProjection`,
  `span_clusterEigenvector_eq_range_dbmrProjection`, `dbmrLambda_mul_mulVec_empInputDist`
- `rescaledTransitionMatrix_dbmrLambda_mul`, `frobInner_sub_mul_rescaledDBMRProjection_eq_zero`,
  `frobenius_norm_sub_rescaledTransitionMatrix_dbmr_le`, `counterexample_cor12_argmax`
- `matrixSingularValues_mul_orthogonalProjection_le`, `degreeOfCoherence_dbmr_le`,
  `matrixSingularValues_rescaledTransitionMatrix_mul_rescaledDBMRProjection_le`

## Source correspondence
- Section 5 (Example 8, Remark 9, Theorem 10, Remark 11, Corollary 12, Proposition 13,
  Equations (21)–(32)) and Appendix B (Lemma 24) (`bibliography.tex`, lines 780–1014, 1888–1981).

## Formalization Notes
- In Corollary 12, Equation (29) (`arXiv:2308.07663v3`, `bibliography.tex`, lines 930–935),
  $\mathrm{argmax}_{\lambda'}$ is printed instead of $\mathrm{argmin}_{\lambda'}$ for
  $\|\widetilde{P} - D_q^{-1/2} \lambda' \Gamma D_p^{1/2}\|_F$. For `erratumCountMatrix` and
  $\Gamma = I_2$, `dbmrLambda` achieves zero error whereas $\lambda' = I_2$ gives strictly positive
  error (`counterexample_cor12_argmax`); minimization is proved in
  `frobenius_norm_sub_rescaledTransitionMatrix_dbmr_le`.
-/

public section

namespace Papers.arxiv_2308_07663

open Function Matrix ProbabilityTheory Real BigOperators
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Projection matrices $\Pi$ and $\widetilde{\Pi}$, similarity, and Lemma 24 -/

section ProjectionMatrices

variable {n r : Type*} [Fintype n] [DecidableEq r]

/-- The DBMR column-averaging projection matrix $\Pi \in \mathbb{R}^{n \times n}$. -/
noncomputable def dbmrProjection (p : n → ℝ) (γ : n → r) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if γ i = γ j then p i / (∑ l, if γ l = γ i then p l else 0) else 0

theorem dbmrProjection_def (p : n → ℝ) (γ : n → r) : dbmrProjection p γ =
    Matrix.of fun i j ↦ if γ i = γ j then p i / (∑ l, if γ l = γ i then p l else 0) else 0 := by
  unfold dbmrProjection; rfl

@[simp, grind =]
theorem dbmrProjection_apply (p : n → ℝ) (γ : n → r) (i j : n) : dbmrProjection p γ i j =
    if γ i = γ j then p i / (∑ l, if γ l = γ i then p l else 0) else 0 := by
  unfold dbmrProjection; rfl

/-- Symmetrically rescaled DBMR projection $\widetilde{\Pi} \in \mathbb{R}^{n \times n}$. -/
noncomputable def rescaledDBMRProjection (p : n → ℝ) (γ : n → r) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if γ i = γ j then √(p i * p j) / (∑ l, if γ l = γ i then p l else 0) else 0

theorem rescaledDBMRProjection_def (p : n → ℝ) (γ : n → r) : rescaledDBMRProjection p γ =
    Matrix.of fun i j ↦
      if γ i = γ j then √(p i * p j) / (∑ l, if γ l = γ i then p l else 0) else 0 := by
  unfold rescaledDBMRProjection; rfl

@[simp, grind =]
theorem rescaledDBMRProjection_apply (p : n → ℝ) (γ : n → r) (i j : n) :
    rescaledDBMRProjection p γ i j =
      if γ i = γ j then √(p i * p j) / (∑ l, if γ l = γ i then p l else 0) else 0 := by
  unfold rescaledDBMRProjection; rfl

private theorem sum_ite_eq_sum_clusterFiber (f : n → ℝ) (γ : n → r) (k : r) :
    (∑ l, if γ l = k then f l else 0) = ∑ l ∈ clusterFiber γ k, f l := by
  rw [clusterFiber_def, Finset.sum_filter]

private theorem clusterWeight_pos {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) (i : n) :
    0 < ∑ l, if γ l = γ i then p l else 0 :=
  (sum_ite_eq_sum_clusterFiber p γ (γ i)).symm ▸
    Finset.sum_pos (fun l _ ↦ hp l) ⟨i, mem_clusterFiber_iff.mpr rfl⟩

private theorem inv_sqrt_mul_self {x : ℝ} (hx : 0 < x) : (√x)⁻¹ * x = √x := by
  nth_rw 2 [← Real.mul_self_sqrt hx.le]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hx)), one_mul]

/-- For $p > 0$, the DBMR projection matrix $\Pi$ is left stochastic. -/
theorem isLeftStochastic_dbmrProjection {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    IsLeftStochastic (dbmrProjection p γ) := by
  rw [isLeftStochastic_iff]; refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [dbmrProjection_apply]; split_ifs
    · exact div_nonneg (hp i).le (clusterWeight_pos hp γ i).le
    · exact le_rfl
  · set S := ∑ l, if γ l = γ j then p l else 0
    have hterm : ∀ i : n, dbmrProjection p γ i j = (if γ i = γ j then p i else 0) / S :=
      fun i ↦ by rw [dbmrProjection_apply]; split_ifs with hij <;> simp [hij, S]
    simp_rw [hterm, ← Finset.sum_div]; exact div_self (ne_of_gt (clusterWeight_pos hp γ j))

/-- Similarity relation $\widetilde{\Pi} = D_p^{-1/2} \Pi D_p^{1/2}$ for $p > 0$. -/
theorem rescaledDBMRProjection_eq_diagInvSqrt_mul_dbmrProjection_mul_diagSqrt
    [DecidableEq n] {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    rescaledDBMRProjection p γ = diagInvSqrt p * dbmrProjection p γ * diagSqrt p := by
  ext i j
  simp only [rescaledDBMRProjection_apply, diagInvSqrt_def, diagSqrt_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal, vecInvSqrt_apply, vecSqrt_apply, dbmrProjection_apply]
  split_ifs with hij
  · rw [Real.sqrt_mul (hp i).le,
      show (√(p i))⁻¹ * (p i / ∑ l, if γ l = γ i then p l else 0) * √(p j) =
        ((√(p i))⁻¹ * p i) * √(p j) / ∑ l, if γ l = γ i then p l else 0 by ring,
      inv_sqrt_mul_self (hp i)]
  · ring

/-- Inverse similarity relation $\Pi = D_p^{1/2} \widetilde{\Pi} D_p^{-1/2}$ for $p > 0$. -/
theorem dbmrProjection_eq_diagSqrt_mul_rescaledDBMRProjection_mul_diagInvSqrt
    [DecidableEq n] {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    dbmrProjection p γ = diagSqrt p * rescaledDBMRProjection p γ * diagInvSqrt p := by
  rw [rescaledDBMRProjection_eq_diagInvSqrt_mul_dbmrProjection_mul_diagSqrt hp]
  simp only [← Matrix.mul_assoc, diagSqrt_mul_diagInvSqrt hp, Matrix.one_mul]
  rw [Matrix.mul_assoc, diagSqrt_mul_diagInvSqrt hp, Matrix.mul_one]

/-- Symmetry of the rescaled projection: $\widetilde{\Pi}^\top = \widetilde{\Pi}$. -/
@[simp]
theorem rescaledDBMRProjection_transpose (p : n → ℝ) (γ : n → r) :
    (rescaledDBMRProjection p γ)ᵀ = rescaledDBMRProjection p γ := by
  ext i j; rw [Matrix.transpose_apply, rescaledDBMRProjection_apply, rescaledDBMRProjection_apply]
  split_ifs <;> simp_all [mul_comm]

/-- For $p > 0$, $\Pi$ is idempotent: $\Pi^2 = \Pi$. -/
theorem dbmrProjection_mul_self {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    dbmrProjection p γ * dbmrProjection p γ = dbmrProjection p γ := by
  ext i j; rw [Matrix.mul_apply]
  have hterm : ∀ k : n, dbmrProjection p γ i k * dbmrProjection p γ k j =
      dbmrProjection p γ i j * dbmrProjection p γ k j := fun k ↦ by
    rw [dbmrProjection_apply, dbmrProjection_apply, dbmrProjection_apply]
    by_cases hkj : γ k = γ j
    · by_cases hij : γ i = γ j <;> simp [hij, hkj]
    · simp [hkj]
  simp_rw [hterm, ← Finset.mul_sum, (isLeftStochastic_dbmrProjection hp γ).col_sum j, mul_one]

/-- For $p > 0$, $\widetilde{\Pi}$ is idempotent: $\widetilde{\Pi}^2 = \widetilde{\Pi}$. -/
theorem rescaledDBMRProjection_mul_self {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    rescaledDBMRProjection p γ * rescaledDBMRProjection p γ = rescaledDBMRProjection p γ := by
  classical
  rw [rescaledDBMRProjection_eq_diagInvSqrt_mul_dbmrProjection_mul_diagSqrt hp]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagSqrt p), diagSqrt_mul_diagInvSqrt hp, Matrix.one_mul,
    ← Matrix.mul_assoc (dbmrProjection p γ), dbmrProjection_mul_self hp]

/-- For $p > 0$, $\Pi$ is $p^{-1}$-symmetric. -/
theorem isWeightedSymmetric_dbmrProjection {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    IsWeightedSymmetric (vecInv p) (dbmrProjection p γ) := by
  rw [isWeightedSymmetric_iff]; intro x y
  simp only [weightedInner_def, vecInv_apply, Matrix.mulVec, dotProduct, dbmrProjection_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : p i ≠ 0 := (hp i).ne'; have hpj : p j ≠ 0 := (hp j).ne'
  by_cases hij : γ i = γ j
  · simp only [hij, ↓reduceIte]; field_simp
  · simp [hij, show γ j ≠ γ i from fun h ↦ hij h.symm]

end ProjectionMatrices

/-! ### 2. Theorem 10 and Remark 11: structure of $\Pi$ and DBMR projection identity -/

section ProjectionTheorem

variable {m n r : Type*}

/-- Active-cluster eigenvector $a^{(k)}_i = p_i \delta_{\gamma(i), k}$. -/
def clusterEigenvector [DecidableEq r] (p : n → ℝ) (γ : n → r) (k : r) : n → ℝ :=
  fun i ↦ if γ i = k then p i else 0

theorem clusterEigenvector_def [DecidableEq r] (p : n → ℝ) (γ : n → r) (k : r) :
    clusterEigenvector p γ k = fun i ↦ if γ i = k then p i else 0 := by
  unfold clusterEigenvector; rfl

@[simp, grind =]
theorem clusterEigenvector_apply [DecidableEq r] (p : n → ℝ) (γ : n → r) (k : r) (i : n) :
    clusterEigenvector p γ k i = if γ i = k then p i else 0 := by
  unfold clusterEigenvector; rfl

/-- `clusterEigenvector p γ k` restricts $p$ to the cluster fiber $\gamma^{-1}(\{k\})$. -/
theorem clusterEigenvector_eq_ite_mem_clusterFiber [Fintype n] [DecidableEq n] [DecidableEq r]
    (p : n → ℝ) (γ : n → r) (k : r) (i : n) :
    clusterEigenvector p γ k i = if i ∈ clusterFiber γ k then p i else 0 := by simp

/-- For $k \ne l$, $a^{(k)}$ and $a^{(l)}$ have disjoint supports: $a^{(k)}_i a^{(l)}_i = 0$. -/
theorem clusterEigenvector_mul_eq_zero_of_ne [DecidableEq r] (p : n → ℝ) (γ : n → r) {k l : r}
    (hkl : k ≠ l) (i : n) : clusterEigenvector p γ k i * clusterEigenvector p γ l i = 0 := by
  simp only [clusterEigenvector_apply]; by_cases hik : γ i = k <;> simp [hik, hkl]

section FintypeN

variable [Fintype n] [DecidableEq r]

/-- Euclidean orthogonality of distinct cluster eigenvectors: $a^{(k)} \cdot a^{(l)} = 0$. -/
theorem dotProduct_clusterEigenvector_eq_zero_of_ne (p : n → ℝ) (γ : n → r) {k l : r}
    (hkl : k ≠ l) : clusterEigenvector p γ k ⬝ᵥ clusterEigenvector p γ l = 0 :=
  Finset.sum_eq_zero fun i _ ↦ clusterEigenvector_mul_eq_zero_of_ne p γ hkl i

/-- Weighted orthogonality of distinct cluster eigenvectors for any weight $w$. -/
theorem isWeightedOrthogonal_clusterEigenvector_of_ne (w p : n → ℝ) (γ : n → r) {k l : r}
    (hkl : k ≠ l) :
    IsWeightedOrthogonal w (clusterEigenvector p γ k) (clusterEigenvector p γ l) := by
  rw [isWeightedOrthogonal_iff, weightedInner_def]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [mul_assoc, clusterEigenvector_mul_eq_zero_of_ne p γ hkl i, mul_zero]

/-- $p^{-1}$-orthogonality of distinct cluster eigenvectors $a^{(k)}$ and $a^{(l)}$. -/
theorem isWeightedOrthogonal_vecInv_clusterEigenvector_of_ne (p : n → ℝ) (γ : n → r) {k l : r}
    (hkl : k ≠ l) :
    IsWeightedOrthogonal (vecInv p) (clusterEigenvector p γ k) (clusterEigenvector p γ l) :=
  isWeightedOrthogonal_clusterEigenvector_of_ne (vecInv p) p γ hkl

/-- Summing $a^{(k)}$ over $k \in \mathrm{Ran}\,\gamma$ recovers $p$. -/
theorem sum_activeLatentStates_clusterEigenvector_eq (p : n → ℝ) (γ : n → r) :
    ∑ k ∈ activeLatentStates γ, clusterEigenvector p γ k = p := by
  ext i; rw [Finset.sum_apply]
  simp [clusterEigenvector_apply, mem_activeLatentStates_iff.mpr ⟨i, rfl⟩]

/-- For $p > 0$ and $k \in \mathrm{Ran}\,\gamma$, the eigenvector $a^{(k)}$ is nonzero. -/
theorem clusterEigenvector_ne_zero_of_mem_activeLatentStates {p : n → ℝ} (hp : ∀ i, 0 < p i)
    {γ : n → r} {k : r} (hk : k ∈ activeLatentStates γ) : clusterEigenvector p γ k ≠ 0 := by
  obtain ⟨i, rfl⟩ := mem_activeLatentStates_iff.mp hk
  intro h0; have hi := congr_fun h0 i
  simp only [clusterEigenvector_apply, ↓reduceIte, Pi.zero_apply] at hi; exact (hp i).ne' hi

/-- For $p > 0$, every cluster vector $a^{(k)}$ satisfies $\Pi a^{(k)} = a^{(k)}$. -/
theorem dbmrProjection_mulVec_clusterEigenvector {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r)
    (k : r) :
    (dbmrProjection p γ).mulVec (clusterEigenvector p γ k) = clusterEigenvector p γ k := by
  ext i; change ∑ j, dbmrProjection p γ i j * clusterEigenvector p γ k j = _
  have hterm : ∀ j : n, dbmrProjection p γ i j * clusterEigenvector p γ k j =
      clusterEigenvector p γ k i * dbmrProjection p γ j i := fun j ↦ by
    rw [dbmrProjection_apply, dbmrProjection_apply, clusterEigenvector_apply,
      clusterEigenvector_apply]
    by_cases hik : γ i = k
    · by_cases hjk : γ j = k
      · simp only [hik, hjk, ↓reduceIte]; ring
      · simp [hik, hjk]
    · by_cases hjk : γ j = k <;> simp [hik, hjk]
  simp_rw [hterm, ← Finset.mul_sum, (isLeftStochastic_dbmrProjection hp γ).col_sum i, mul_one]

/-- For $p > 0$, $\Pi p = p$. -/
theorem dbmrProjection_mulVec_self {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    (dbmrProjection p γ).mulVec p = p := by
  have hsum := sum_activeLatentStates_clusterEigenvector_eq p γ
  calc
    (dbmrProjection p γ).mulVec p =
        (dbmrProjection p γ).mulVecLin (∑ k ∈ activeLatentStates γ, clusterEigenvector p γ k) :=
      congr_arg (dbmrProjection p γ).mulVec hsum.symm
    _ = ∑ k ∈ activeLatentStates γ, clusterEigenvector p γ k := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ dbmrProjection_mulVec_clusterEigenvector hp γ k
    _ = p := hsum

/-- Active cluster eigenvectors $\{a^{(k)} \mid k \in \mathrm{Ran}\,\gamma\}$ span
$\mathrm{Ran}\,\Pi$. -/
theorem span_clusterEigenvector_eq_range_dbmrProjection {p : n → ℝ} (hp : ∀ i, 0 < p i)
    (γ : n → r) :
    Submodule.span ℝ (clusterEigenvector p γ '' (activeLatentStates γ : Set r)) =
      LinearMap.range (dbmrProjection p γ).mulVecLin := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, -, rfl⟩
    exact ⟨clusterEigenvector p γ k, dbmrProjection_mulVec_clusterEigenvector hp γ k⟩
  · rintro y ⟨b, rfl⟩
    set c : r → ℝ := fun k ↦
      (∑ j, if γ j = k then b j else 0) / (∑ l, if γ l = k then p l else 0)
    have hy : (dbmrProjection p γ).mulVecLin b =
        ∑ k ∈ activeLatentStates γ, c k • clusterEigenvector p γ k := by
      ext i; change ((dbmrProjection p γ).mulVec b) i = _; rw [Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, dbmrProjection_apply, Pi.smul_apply, smul_eq_mul,
        clusterEigenvector_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
        mem_activeLatentStates_iff.mpr ⟨i, rfl⟩, ↓reduceIte, c]
      set S := ∑ l, if γ l = γ i then p l else 0
      have hterm : ∀ j : n, (if γ i = γ j then p i / S else 0) * b j =
          (if γ j = γ i then b j else 0) / S * p i := fun j ↦ by
        by_cases hij : γ i = γ j
        · simp only [hij, ↓reduceIte]; ring
        · simp [hij, show γ j ≠ γ i from fun h ↦ hij h.symm]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
    rw [hy]
    exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ (c k) (Submodule.subset_span ⟨k, hk, rfl⟩)

private theorem linearIndependent_clusterEigenvector {p : n → ℝ} (hp : ∀ i, 0 < p i)
    (γ : n → r) :
    LinearIndependent ℝ (fun k : activeLatentStates γ ↦ clusterEigenvector p γ k.1) := by
  rw [linearIndependent_iff']; intro s g hsum k hk
  obtain ⟨i, hi⟩ := mem_activeLatentStates_iff.mp k.2
  have hval : (∑ l ∈ s, g l • clusterEigenvector p γ l.1) i = 0 := congr_fun hsum i
  rw [Finset.sum_apply] at hval
  simp only [Pi.smul_apply, smul_eq_mul, clusterEigenvector_apply, hi, Subtype.ext_iff.symm,
    mul_ite, mul_zero, Finset.sum_ite_eq, hk, ↓reduceIte] at hval
  exact (mul_eq_zero.mp hval).resolve_right (hp i).ne'

/-- For $p > 0$, $\mathrm{rank}\,\Pi = \#\mathrm{Ran}\,\gamma$. -/
theorem rank_dbmrProjection {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    (dbmrProjection p γ).rank = (activeLatentStates γ).card := by
  rw [Matrix.rank, ← span_clusterEigenvector_eq_range_dbmrProjection hp γ]
  have hset : clusterEigenvector p γ '' (activeLatentStates γ : Set r) =
      Set.range (fun k : activeLatentStates γ ↦ clusterEigenvector p γ k.1) := by ext; simp
  rw [hset, finrank_span_eq_card (linearIndependent_clusterEigenvector hp γ), Fintype.card_coe]

/-- For $p > 0$, $\mathrm{rank}\,\Pi \le |r|$. -/
theorem rank_dbmrProjection_le [Fintype r] {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    (dbmrProjection p γ).rank ≤ Fintype.card r :=
  (rank_dbmrProjection hp γ).trans_le (card_activeLatentStates_le γ)

/-- For $p > 0$, $\mathrm{rank}\,\widetilde{\Pi} = \#\mathrm{Ran}\,\gamma$. -/
theorem rank_rescaledDBMRProjection {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    (rescaledDBMRProjection p γ).rank = (activeLatentStates γ).card := by
  classical
  rw [← rank_dbmrProjection hp γ]; refine le_antisymm ?_ ?_
  · rw [rescaledDBMRProjection_eq_diagInvSqrt_mul_dbmrProjection_mul_diagSqrt hp]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [dbmrProjection_eq_diagSqrt_mul_rescaledDBMRProjection_mul_diagInvSqrt hp]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- For $p > 0$, $\mathrm{rank}\,\widetilde{\Pi} \le |r|$. -/
theorem rank_rescaledDBMRProjection_le [Fintype r] {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) :
    (rescaledDBMRProjection p γ).rank ≤ Fintype.card r :=
  (rank_rescaledDBMRProjection hp γ).trans_le (card_activeLatentStates_le γ)

/-- For $p > 0$ and $P p = q$, $(P \Pi) p = q$. -/
theorem mul_dbmrProjection_mulVec_eq {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hp : ∀ i, 0 < p i) (hq : P.mulVec p = q) (γ : n → r) :
    (P * dbmrProjection p γ).mulVec p = q := by
  rw [← Matrix.mulVec_mulVec, dbmrProjection_mulVec_self hp γ, hq]

end FintypeN

private theorem nonempty_col_of_row [Fintype m] [Fintype n] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) (i : m) : Nonempty n := by
  by_contra h; rw [not_nonempty_iff] at h
  linarith [hN.rowCount_pos i, show rowCount N i = 0 by simp [rowCount_def]]

private theorem nonempty_row_of_col [Fintype m] [Fintype n] {N : Matrix m n ℝ}
    (hN : IsPosCountMatrix N) (j : n) : Nonempty m := by
  by_contra h; rw [not_nonempty_iff] at h
  linarith [hN.colCount_pos j, show colCount N j = 0 by simp [colCount_def]]

private theorem matrix_eq_of_not_nonempty_col {α : Type*} (hn : ¬ Nonempty n)
    (A B : Matrix m n α) : A = B := by
  rw [not_nonempty_iff] at hn; ext _ j; exact IsEmpty.elim hn j

/-- DBMR projection identity $\lambda \Gamma = \widehat{P} \Pi$. -/
theorem dbmrLambda_mul_eq_empTransitionMatrix_mul_dbmrProjection
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    dbmrLambda N Γ * Γ =
      empTransitionMatrix N * dbmrProjection (empInputDist N) hΓ.assignment := by
  ext i l; have : Nonempty n := ⟨l⟩; have hS : sampleSize N ≠ 0 := hN.sampleSize_pos.ne'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs : ∑ k, dbmrLambda N Γ i k * Γ k l = dbmrLambda N Γ i (hΓ.assignment l) := by
    simp [hΓ.apply_eq_ite_assignment, mul_ite]
  rw [hlhs, dbmrLambda_apply]
  have hnum : (∑ j, Γ (hΓ.assignment l) j * N i j) = sampleSize N * ∑ j,
      if hΓ.assignment j = hΓ.assignment l then empTransitionMatrix N i j * empInputDist N j
      else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hΓ.apply_eq_ite_assignment, ← hN.sampleSize_mul_empTransitionMatrix_mul_empInputDist i j]
    simp only [eq_comm (a := hΓ.assignment l), ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    ring_nf
  have hden : (∑ i', ∑ j', Γ (hΓ.assignment l) j' * N i' j') = sampleSize N *
      ∑ j', if hΓ.assignment j' = hΓ.assignment l then empInputDist N j' else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [← Finset.mul_sum, ← colCount_def, hΓ.apply_eq_ite_assignment, empInputDist_apply]
    simp only [eq_comm (a := hΓ.assignment l), ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    split_ifs; exacts [(mul_div_cancel₀ _ hS).symm, rfl]
  rw [hnum, hden, mul_div_mul_left _ _ hS, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dbmrProjection_apply]; split_ifs with hjl
  · simp only [hjl]; ring
  · ring

/-- Empirical marginal preservation $(\lambda \Gamma) \hat{p} = \hat{q}$. -/
theorem dbmrLambda_mul_mulVec_empInputDist [Fintype m] [Fintype n] [Fintype r]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    (dbmrLambda N Γ * Γ).mulVec (empInputDist N) = empOutputDist N := by
  classical
  by_cases hm : Nonempty m
  · have ⟨i₀⟩ := hm; have : Nonempty n := nonempty_col_of_row hN i₀
    rw [dbmrLambda_mul_eq_empTransitionMatrix_mul_dbmrProjection hN hΓ]
    exact mul_dbmrProjection_mulVec_eq hN.isPosProbDist_empInputDist.pos
      hN.empTransitionMatrix_mulVec_empInputDist hΓ.assignment
  · rw [not_nonempty_iff] at hm; ext i; exact IsEmpty.elim hm i

/-- The DBMR low-rank transition matrix $\Lambda = \lambda \Gamma$ is left stochastic. -/
theorem isLeftStochastic_dbmrLambda_mul [Fintype m] [Fintype n] [Fintype r]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    IsLeftStochastic (dbmrLambda N Γ * Γ) := by
  classical
  by_cases hn : Nonempty n
  · rw [dbmrLambda_mul_eq_empTransitionMatrix_mul_dbmrProjection hN hΓ]
    exact hN.isLeftStochastic_empTransitionMatrix.mul
      (isLeftStochastic_dbmrProjection hN.isPosProbDist_empInputDist.pos hΓ.assignment)
  · rw [not_nonempty_iff] at hn
    exact isLeftStochastic_iff.mpr ⟨fun _ j ↦ IsEmpty.elim hn j, fun j ↦ IsEmpty.elim hn j⟩

end ProjectionTheorem

/-! ### 3. Example 8: explicit $5 \times 2$ block projection -/

/-- Five-state two-cluster assignment $\gamma : \mathrm{Fin}\,5 \to \mathrm{Fin}\,2$. -/
def exampleAssignment5_2 : Fin 5 → Fin 2 := fun j ↦ if j.val < 2 then 0 else 1

theorem exampleAssignment5_2_def : exampleAssignment5_2 = fun j ↦ if j.val < 2 then 0 else 1 := by
  unfold exampleAssignment5_2; rfl

@[simp, grind =]
theorem exampleAssignment5_2_apply (j : Fin 5) :
    exampleAssignment5_2 j = if j.val < 2 then 0 else 1 := by unfold exampleAssignment5_2; rfl

/-- Hard affiliation matrix $\Gamma \in \{0, 1\}^{2 \times 5}$ for `exampleAssignment5_2`. -/
def exampleAffiliation5_2 : Matrix (Fin 2) (Fin 5) ℝ :=
  affiliationOfAssignment exampleAssignment5_2

theorem exampleAffiliation5_2_def :
    exampleAffiliation5_2 = affiliationOfAssignment exampleAssignment5_2 := by
  unfold exampleAffiliation5_2; rfl

theorem isHardAffiliation_exampleAffiliation5_2 : IsHardAffiliation exampleAffiliation5_2 :=
  isHardAffiliation_affiliationOfAssignment exampleAssignment5_2

/-- Explicit block-diagonal entry formula for `dbmrProjection p exampleAssignment5_2`. -/
theorem dbmrProjection_exampleAssignment5_2_apply (p : Fin 5 → ℝ) (i j : Fin 5) :
    dbmrProjection p exampleAssignment5_2 i j =
      if i.val < 2 ∧ j.val < 2 then p i / (p 0 + p 1)
      else if 2 ≤ i.val ∧ 2 ≤ j.val then p i / (p 2 + p 3 + p 4) else 0 := by
  rw [dbmrProjection_apply]
  fin_cases i <;> fin_cases j <;> simp [exampleAssignment5_2_apply, Fin.sum_univ_five]

/-- Projection factorization $\lambda \Gamma = \widehat{P} \Pi$ for `exampleAffiliation5_2`. -/
theorem dbmrLambda_mul_exampleAffiliation5_2 {m : Type*} [Fintype m]
    {N : Matrix m (Fin 5) ℝ} (hN : IsPosCountMatrix N) :
    dbmrLambda N exampleAffiliation5_2 * exampleAffiliation5_2 =
      empTransitionMatrix N * dbmrProjection (empInputDist N) exampleAssignment5_2 := by
  rw [exampleAffiliation5_2_def,
    dbmrLambda_mul_eq_empTransitionMatrix_mul_dbmrProjection hN
      (isHardAffiliation_affiliationOfAssignment exampleAssignment5_2),
    assignment_affiliationOfAssignment]

/-! ### 4. Corollary 12 and Erratum #2: Frobenius orthogonality and best approximation -/

section BestFrobeniusApproximation

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n]

omit [Fintype r] in
/-- Rescaled factorization $D_q^{-1/2} (P \Pi) D_p^{1/2} = \widetilde{P} \widetilde{\Pi}$. -/
theorem rescaledTransitionMatrix_mul_dbmrProjection [DecidableEq r]
    {p : n → ℝ} (hp : ∀ j, 0 < p j) (q : m → ℝ) (P : Matrix m n ℝ) (γ : n → r) :
    rescaledTransitionMatrix p q (P * dbmrProjection p γ) =
      rescaledTransitionMatrix p q P * rescaledDBMRProjection p γ := by
  rw [rescaledTransitionMatrix_def, rescaledTransitionMatrix_def,
    dbmrProjection_eq_diagSqrt_mul_rescaledDBMRProjection_mul_diagInvSqrt hp]
  simp only [Matrix.mul_assoc, diagInvSqrt_mul_diagSqrt hp, Matrix.mul_one]

/-- Rescaled DBMR factorization $\widetilde{\Lambda} = \widetilde{P} \widetilde{\Pi}$. -/
theorem rescaledTransitionMatrix_dbmrLambda_mul [DecidableEq r]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ) =
      rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) *
        rescaledDBMRProjection (empInputDist N) hΓ.assignment := by
  by_cases hn : Nonempty n
  · rw [dbmrLambda_mul_eq_empTransitionMatrix_mul_dbmrProjection hN hΓ]
    exact rescaledTransitionMatrix_mul_dbmrProjection hN.isPosProbDist_empInputDist.pos _ _ _
  · exact matrix_eq_of_not_nonempty_col hn _ _

omit [Fintype r] [DecidableEq m] [DecidableEq n] in
/-- Frobenius orthogonality $\langle M - M \widetilde{\Pi}, A \widetilde{\Pi} \rangle_F = 0$. -/
theorem frobInner_sub_mul_rescaledDBMRProjection_eq_zero [DecidableEq r]
    {p : n → ℝ} (hp : ∀ i, 0 < p i) (γ : n → r) (M A : Matrix m n ℝ) :
    frobInner (M - M * rescaledDBMRProjection p γ) (A * rescaledDBMRProjection p γ) = 0 := by
  rw [frobInner_def, Matrix.transpose_sub, Matrix.transpose_mul, rescaledDBMRProjection_transpose,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    rescaledDBMRProjection_mul_self hp, sub_self, Matrix.trace_zero]

/-- Pythagorean identity $\|\widetilde{P} - \widetilde{\Lambda}\|_F^2 = \|\widetilde{P}\|_F^2 -
\|\widetilde{\Lambda}\|_F^2$. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_dbmr_sq
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ)‖ ^ 2 =
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N)‖ ^ 2 -
        ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
          (dbmrLambda N Γ * Γ)‖ ^ 2 := by
  classical
  rw [rescaledTransitionMatrix_dbmrLambda_mul hN hΓ]
  apply frobenius_norm_sub_sq_of_frobInner_eq_zero
  by_cases hn : Nonempty n
  · exact frobInner_sub_mul_rescaledDBMRProjection_eq_zero hN.isPosProbDist_empInputDist.pos
      hΓ.assignment _ _
  · rw [frobInner_eq_sum]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦ (hn ⟨j⟩).elim

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem mul_hardAffiliation_apply {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ)
    (lam' : Matrix m r ℝ) (i : m) (j : n) : (lam' * Γ) i j = lam' i (hΓ.assignment j) := by
  classical simp [Matrix.mul_apply, hΓ.apply_eq_ite_assignment, mul_ite]

/-- Any product $\lambda' \Gamma$ factors as $A' \Pi$ and rescales to $\widetilde{A}'
\widetilde{\Pi}$. -/
theorem mul_hardAffiliation_eq_mul_dbmrProjection [DecidableEq r]
    {p : n → ℝ} (hp : ∀ j, 0 < p j) (q : m → ℝ) {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (lam' : Matrix m r ℝ) :
    let A' : Matrix m n ℝ := Matrix.of fun i l ↦ lam' i (hΓ.assignment l)
    lam' * Γ = A' * dbmrProjection p hΓ.assignment ∧
      rescaledTransitionMatrix p q (lam' * Γ) =
        rescaledTransitionMatrix p q A' * rescaledDBMRProjection p hΓ.assignment := by
  dsimp only; set A' : Matrix m n ℝ := Matrix.of fun i l ↦ lam' i (hΓ.assignment l)
  have hfac : lam' * Γ = A' * dbmrProjection p hΓ.assignment := by
    ext i j; rw [mul_hardAffiliation_apply hΓ, Matrix.mul_apply]
    have hterm : ∀ l : n, A' i l * dbmrProjection p hΓ.assignment l j =
        lam' i (hΓ.assignment j) * dbmrProjection p hΓ.assignment l j := fun l ↦ by
      dsimp [A']; rw [dbmrProjection_apply]
      by_cases hlj : hΓ.assignment l = hΓ.assignment j <;> simp [hlj]
    have hcol := (isLeftStochastic_dbmrProjection hp hΓ.assignment).col_sum j
    simp_rw [hterm, ← Finset.mul_sum, hcol, mul_one]
  exact ⟨hfac, by rw [hfac, rescaledTransitionMatrix_mul_dbmrProjection hp]⟩

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- Hard-affiliation Gram identity $\Gamma \Gamma^\top = \mathrm{diag}(\#\gamma^{-1}(\{k\}))$. -/
theorem hardAffiliation_mul_transpose_eq_diagonal [DecidableEq r] {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) :
    Γ * Γᵀ = Matrix.diagonal (fun k ↦ ((clusterFiber hΓ.assignment k).card : ℝ)) := by
  ext k₁ k₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte, Matrix.transpose_apply, hΓ.apply_eq_ite_assignment, eq_comm (a := k₁)]
    have h1 : ∀ j : n, (if hΓ.assignment j = k₁ then (1 : ℝ) else 0) *
        (if hΓ.assignment j = k₁ then 1 else 0) = if hΓ.assignment j = k₁ then 1 else 0 :=
      fun j ↦ by split_ifs <;> ring
    simp_rw [h1, sum_ite_eq_sum_clusterFiber]; simp
  · simp only [hk, ↓reduceIte, Matrix.transpose_apply, hΓ.apply_eq_ite_assignment]
    exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp_all

omit [DecidableEq m] in
/-- Diagonal factorization $\lambda' \Gamma = (\lambda' D_1 G^{-1} \Gamma D_c^{-1}) \Pi$ for
surjective $\gamma$. -/
theorem mul_hardAffiliation_eq_diagonal_factorization_mul_dbmrProjection [DecidableEq r]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (hsurj : Surjective hΓ.assignment) (lam' : Matrix m r ℝ) :
    let c := colCount N; let d₁ := Γ.mulVec c
    let G_inv := diagInv (fun k ↦ ((clusterFiber hΓ.assignment k).card : ℝ))
    empTransitionMatrix N = N * diagInv c ∧ (Γ * Γᵀ) * G_inv = 1 ∧
      lam' * Γ = (lam' * Matrix.diagonal d₁ * G_inv * Γ * diagInv c) *
        dbmrProjection (empInputDist N) hΓ.assignment := by
  dsimp only; set c := colCount N; set d₁ := Γ.mulVec c
  set G_inv := diagInv (fun k ↦ ((clusterFiber hΓ.assignment k).card : ℝ))
  have hP : empTransitionMatrix N = N * diagInv c := by
    ext i j; simp [empTransitionMatrix_apply, diagInv_def, Matrix.mul_diagonal, div_eq_mul_inv, c]
  have hcard : ∀ k : r, 0 < ((clusterFiber hΓ.assignment k).card : ℝ) := fun k ↦
    let ⟨j, hj⟩ := hsurj k
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, mem_clusterFiber_iff.mpr hj⟩)
  refine ⟨hP, (hardAffiliation_mul_transpose_eq_diagonal hΓ) ▸ diagonal_mul_diagInv hcard, ?_⟩
  ext i j; have : Nonempty n := ⟨j⟩; have hS : sampleSize N ≠ 0 := hN.sampleSize_pos.ne'
  have hd₁ : d₁ (hΓ.assignment j) =
      ∑ l, if hΓ.assignment l = hΓ.assignment j then c l else 0 := by
    change (Γ.mulVec c) _ = _
    simp [Matrix.mulVec, dotProduct, hΓ.apply_eq_ite_assignment, eq_comm (a := hΓ.assignment j)]
  have hd₁_ne : d₁ (hΓ.assignment j) ≠ 0 := ne_of_gt <| (hd₁.trans
    (sum_ite_eq_sum_clusterFiber c hΓ.assignment _)).symm ▸
    Finset.sum_pos (fun l _ ↦ hN.colCount_pos l) ⟨j, mem_clusterFiber_iff.mpr rfl⟩
  have hden : (∑ l, if hΓ.assignment l = hΓ.assignment j then empInputDist N l else 0) =
      d₁ (hΓ.assignment j) / sampleSize N := by
    rw [hd₁, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp [empInputDist_apply, c]
  rw [mul_hardAffiliation_apply hΓ, Matrix.mul_apply]
  have hterm : ∀ l : n, (lam' * Matrix.diagonal d₁ * G_inv * Γ * diagInv c) i l *
      dbmrProjection (empInputDist N) hΓ.assignment l j =
      if hΓ.assignment l = hΓ.assignment j then
        lam' i (hΓ.assignment j) * (((clusterFiber hΓ.assignment (hΓ.assignment j)).card : ℝ))⁻¹
      else 0 := fun l ↦ by
    rw [diagInv_def c, Matrix.mul_diagonal, vecInv_apply, mul_hardAffiliation_apply hΓ,
      dbmrProjection_apply]
    simp only [G_inv, diagInv_def, Matrix.mul_diagonal, vecInv_apply]
    by_cases hlj : hΓ.assignment l = hΓ.assignment j
    · simp only [hlj, ↓reduceIte]; rw [hden, empInputDist_apply, div_div_div_cancel_right₀ hS]
      have hcl : c l ≠ 0 := (hN.colCount_pos l).ne'; dsimp only [c] at hcl ⊢; field_simp
    · simp [hlj]
  simp_rw [hterm, sum_ite_eq_sum_clusterFiber, Finset.sum_const, nsmul_eq_mul]
  have hc_ne := (hcard (hΓ.assignment j)).ne'; field_simp

/-- Pythagorean identity for $\|\widetilde{P} - D_q^{-1/2} \lambda' \Gamma D_p^{1/2}\|_F^2$. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_mul_hardAffiliation_sq
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (lam' : Matrix m r ℝ) :
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam' * Γ)‖ ^ 2 =
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
          rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
            (dbmrLambda N Γ * Γ)‖ ^ 2 +
        ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ) -
          rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam' * Γ)‖ ^ 2 := by
  classical
  set p := empInputDist N; set q := empOutputDist N
  set MP := rescaledTransitionMatrix p q (empTransitionMatrix N)
  set ML := rescaledTransitionMatrix p q (dbmrLambda N Γ * Γ)
  set ML' := rescaledTransitionMatrix p q (lam' * Γ)
  rw [show MP - ML' = (MP - ML) + (ML - ML') by abel]
  apply frobenius_norm_add_sq_of_frobInner_eq_zero
  by_cases hn : Nonempty n
  · have hp : ∀ j, 0 < p j := hN.isPosProbDist_empInputDist.pos
    have hML : ML = MP * rescaledDBMRProjection p hΓ.assignment :=
      rescaledTransitionMatrix_dbmrLambda_mul hN hΓ
    have hML' : ML' = _ := (mul_hardAffiliation_eq_mul_dbmrProjection hp q hΓ lam').2
    rw [hML, hML', ← Matrix.sub_mul]
    exact frobInner_sub_mul_rescaledDBMRProjection_eq_zero hp hΓ.assignment MP _
  · rw [frobInner_eq_sum]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦ (hn ⟨j⟩).elim

/-- `dbmrLambda N Γ` minimizes $\|\widetilde{P} - D_q^{-1/2} \lambda' \Gamma D_p^{1/2}\|_F$. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_dbmr_le
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (lam' : Matrix m r ℝ) :
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ)‖ ≤
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam' * Γ)‖ := by
  have hsq := frobenius_norm_sub_rescaledTransitionMatrix_mul_hardAffiliation_sq hN hΓ lam'
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  nlinarith [sq_nonneg
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ) -
      rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam' * Γ)‖]

/-- Frobenius-error attainment iff $\lambda' \Gamma = (\mathrm{dbmrLambda}\,N\,\Gamma) \Gamma$. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_eq_iff_mul_eq
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (lam' : Matrix m r ℝ) :
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam' * Γ)‖ =
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ)‖ ↔
      lam' * Γ = dbmrLambda N Γ * Γ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := frobenius_norm_sub_rescaledTransitionMatrix_mul_hardAffiliation_sq hN hΓ lam'
  have hdiff : ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ) -
      rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam' * Γ)‖ ^ 2 = 0 := by
    rw [heq] at hsq; linarith
  have hres_eq := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  ext i j; have : Nonempty m := ⟨i⟩; have : Nonempty n := ⟨j⟩
  have hij := congr_arg (fun M ↦ M i j) hres_eq.symm
  simp only [rescaledTransitionMatrix_apply] at hij
  exact mul_left_cancel₀
    (inv_ne_zero (Real.sqrt_pos.mpr (hN.isPosProbDist_empOutputDist.pos i)).ne')
    (mul_right_cancel₀ (Real.sqrt_pos.mpr (hN.isPosProbDist_empInputDist.pos j)).ne' hij)

/-- When $\gamma$ is surjective, `dbmrLambda N Γ` is the unique Frobenius-error minimizer. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_eq_iff_eq_of_surjective
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (hsurj : Surjective hΓ.assignment) (lam' : Matrix m r ℝ) :
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam' * Γ)‖ =
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ)‖ ↔
      lam' = dbmrLambda N Γ := by
  rw [frobenius_norm_sub_rescaledTransitionMatrix_eq_iff_mul_eq hN hΓ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext i k; obtain ⟨j, hj⟩ := hsurj k; have hij := congr_arg (fun M ↦ M i j) h
  rwa [mul_hardAffiliation_apply hΓ, mul_hardAffiliation_apply hΓ, hj] at hij

omit [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n] in
/-- For `erratumCountMatrix` and $\Gamma = I_2$, `dbmrLambda` achieves zero Frobenius error while
$\lambda' = I_2$ yields strictly positive error. -/
theorem counterexample_cor12_argmax :
    let N := erratumCountMatrix; let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam := dbmrLambda N Γ; let lam' : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsPosCountMatrix N ∧ IsHardAffiliation Γ ∧ Γ.rank = 2 ∧ IsLeftStochastic lam' ∧
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
          rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam * Γ)‖ = 0 ∧
      0 < ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
          rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam' * Γ)‖ := by
  dsimp only; set N := erratumCountMatrix; set Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hΓ_eq : Γ = affiliationOfAssignment (id : Fin 2 → Fin 2) := by
    ext k j; simp [Γ, Matrix.one_apply]
  have hlam : dbmrLambda N Γ * Γ = empTransitionMatrix N := by
    ext i j; simp [Γ, dbmrLambda_apply, Matrix.one_apply, empTransitionMatrix_apply, colCount_def]
  have hpos :
      0 < ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
          rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
            ((1 : Matrix _ _ ℝ) * Γ)‖ := by
    rw [norm_pos_iff]; intro hsub
    have h01 := congr_arg (fun M ↦ M 0 1) (sub_eq_zero.mp hsub)
    rw [rescaledTransitionMatrix_erratumCountMatrix] at h01
    simp only [Matrix.of_apply, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte, Γ,
      Matrix.mul_one, rescaledTransitionMatrix_apply, Matrix.one_apply, mul_zero, zero_mul] at h01
    norm_num at h01
  exact ⟨isPosCountMatrix_erratumCountMatrix,
    hΓ_eq ▸ isHardAffiliation_affiliationOfAssignment id,
    by change (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2; simp,
    IsLeftStochastic.one, by rw [hlam, sub_self, norm_zero], hpos⟩

end BestFrobeniusApproximation

/-! ### 5. Section 5.2 and Proposition 13: pointwise singular value and coherence bounds -/

section SingularValueBounds

variable {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- For $p > 0$, $\widetilde{\Pi} p^{1/2} = p^{1/2}$. -/
theorem rescaledDBMRProjection_mulVec_vecSqrt [DecidableEq r] {p : n → ℝ}
    (hp : ∀ i, 0 < p i) (γ : n → r) :
    (rescaledDBMRProjection p γ).mulVec (vecSqrt p) = vecSqrt p := by
  classical
  rw [rescaledDBMRProjection_eq_diagInvSqrt_mul_dbmrProjection_mul_diagSqrt hp, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : (diagSqrt p).mulVec (vecSqrt p) = p := by
    ext i; simp [diagSqrt_def, Matrix.mulVec_diagonal, Real.mul_self_sqrt (hp i).le]
  have h2 : (diagInvSqrt p).mulVec p = vecSqrt p := by
    ext i; simp [diagInvSqrt_def, Matrix.mulVec_diagonal, inv_sqrt_mul_self (hp i)]
  rw [h1, dbmrProjection_mulVec_self hp γ, h2]

/-- For $p > 0$ and $q = P p > 0$, $(\widetilde{P} \widetilde{\Pi}) p^{1/2} = q^{1/2}$. -/
theorem rescaledTransitionMatrix_mul_rescaledDBMRProjection_mulVec_vecSqrt [DecidableEq r]
    {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hp : ∀ j, 0 < p j) (hq_eq : P.mulVec p = q) (hq : ∀ i, 0 < q i) (γ : n → r) :
    (rescaledTransitionMatrix p q P * rescaledDBMRProjection p γ).mulVec (vecSqrt p) =
      vecSqrt q := by
  rw [← Matrix.mulVec_mulVec, rescaledDBMRProjection_mulVec_vecSqrt hp γ,
    rescaledTransitionMatrix_mulVec_vecSqrt (fun j ↦ (hp j).le) hq_eq hq]

omit [Fintype m] [DecidableEq m] in
private theorem norm_toEuclideanLin_orthogonalProjection_le
    {Q : Matrix n n ℝ} (hSymm : Qᵀ = Q) (hIdem : Q * Q = Q) (x : EuclideanSpace ℝ n) :
    ‖(Matrix.toEuclideanLin Q) x‖ ≤ ‖x‖ := by
  set T := Matrix.toEuclideanLin Q
  have hsq : ‖T x‖ ^ 2 ≤ ‖T x‖ * ‖x‖ := by
    rw [← real_inner_self_eq_norm_sq]
    have heq : ⟪T x, T x⟫_ℝ = ⟪T x, x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      change (Q.mulVec x.ofLp) ⬝ᵥ (Q.mulVec x.ofLp) = x.ofLp ⬝ᵥ (Q.mulVec x.ofLp)
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm, Matrix.mulVec_mulVec, hIdem,
        dotProduct_comm]
    exact heq.trans_le (real_inner_le_norm (T x) x)
  rcases eq_or_lt_of_le (norm_nonneg (T x)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg x
  · exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hpos

omit [DecidableEq m] in
/-- For symmetric idempotent $Q$, $\sigma_i(M Q) \le \sigma_i(M)$ for all $i \in \mathbb{N}$. -/
theorem matrixSingularValues_mul_orthogonalProjection_le (M : Matrix m n ℝ) {Q : Matrix n n ℝ}
    (hSymm : Qᵀ = Q) (hIdem : Q * Q = Q) (i : ℕ) :
    matrixSingularValues (M * Q) i ≤ matrixSingularValues M i := by
  rcases eq_or_lt_of_le (matrixSingularValues_nonneg (M * Q) i) with h0 | hpos
  · rw [← h0]; exact matrixSingularValues_nonneg M i
  · have hi : i < Fintype.card n := by
      by_contra hge; push Not at hge
      linarith [(matrixSingularValues_eq_zero_iff_rank_le (M * Q)).mpr
        ((Matrix.rank_le_card_width (M * Q)).trans hge)]
    have hunit : ∀ {v : EuclideanSpace ℝ n}, v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := fun hv ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    set F_i := dominantRightSingularSubspace (M * Q) i
    have hF_low := (matrixSingularValues_le_norm_on_dominantRightSingularSubspace (M * Q) hi).1
    have hcomp : Matrix.toEuclideanLin (M * Q) =
        (Matrix.toEuclideanLin M) ∘ₗ (Matrix.toEuclideanLin Q) := by
      ext x k; simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec_mulVec]
    have hker : ∀ h ∈ F_i, (Matrix.toEuclideanLin Q) h = 0 → h = 0 := fun h hh hQh ↦ by
      by_contra hne; have hle := hF_low _ (F_i.smul_mem _ hh) (hunit hne)
      rw [hcomp, LinearMap.comp_apply, map_smul, hQh, smul_zero, map_zero, norm_zero] at hle
      linarith
    set W := F_i.map (Matrix.toEuclideanLin Q)
    have hW_dim : Module.finrank ℝ W = i + 1 := by
      have hW_range : LinearMap.range ((Matrix.toEuclideanLin Q).domRestrict F_i) = W := by
        ext; simp [W]
      rw [← hW_range, LinearMap.finrank_range_of_inj fun x y hxy ↦
        Subtype.ext (sub_eq_zero.mp (hker _ (F_i.sub_mem x.2 y.2)
          (by rw [map_sub, sub_eq_zero]; exact hxy))),
        finrank_dominantRightSingularSubspace (M * Q) hi]
    obtain ⟨_, hhW, hh1, hhle⟩ :=
      exists_unit_norm_toEuclideanLin_le_matrixSingularValues M hi W hW_dim
    obtain ⟨f, hfF, rfl⟩ := Submodule.mem_map.mp hhW
    have hf1 : 1 ≤ ‖f‖ := hh1 ▸ norm_toEuclideanLin_orthogonalProjection_le hSymm hIdem f
    have hf_pos : 0 < ‖f‖ := zero_lt_one.trans_le hf1
    calc
      matrixSingularValues (M * Q) i ≤ ‖(Matrix.toEuclideanLin (M * Q)) (‖f‖⁻¹ • f)‖ :=
        hF_low _ (F_i.smul_mem _ hfF) (hunit (norm_ne_zero_iff.mp hf_pos.ne'))
      _ = ‖f‖⁻¹ * ‖(Matrix.toEuclideanLin M) ((Matrix.toEuclideanLin Q) f)‖ := by
        rw [hcomp, LinearMap.comp_apply, map_smul, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hf_pos)]
      _ ≤ matrixSingularValues M i := (mul_le_mul_of_nonneg_right
        (inv_le_one_of_one_le₀ hf1) (norm_nonneg _)).trans (by rwa [one_mul])

/-- Pointwise singular value bound $\sigma_i(\widetilde{P} \widetilde{\Pi}) \le
\sigma_i(\widetilde{P})$. -/
theorem matrixSingularValues_rescaledTransitionMatrix_mul_rescaledDBMRProjection_le
    [DecidableEq r] {p : n → ℝ} (hp : ∀ j, 0 < p j) (q : m → ℝ) (P : Matrix m n ℝ)
    (γ : n → r) (i : ℕ) :
    matrixSingularValues (rescaledTransitionMatrix p q P * rescaledDBMRProjection p γ) i ≤
      matrixSingularValues (rescaledTransitionMatrix p q P) i :=
  matrixSingularValues_mul_orthogonalProjection_le _
    (rescaledDBMRProjection_transpose p γ) (rescaledDBMRProjection_mul_self hp γ) i

/-- For left stochastic $P$, $p > 0$ with $\sum p = 1$, and $q = P p > 0$,
$\sigma_0(\widetilde{P} \widetilde{\Pi}) = 1$. -/
theorem matrixSingularValues_rescaledTransitionMatrix_mul_rescaledDBMRProjection_zero
    [DecidableEq r] {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hP : IsLeftStochastic P) (hp : IsPosProbDist p) (hq_eq : P.mulVec p = q) (hq : ∀ i, 0 < q i)
    (γ : n → r) :
    matrixSingularValues (rescaledTransitionMatrix p q P * rescaledDBMRProjection p γ) 0 = 1 := by
  rw [← rescaledTransitionMatrix_mul_dbmrProjection hp.pos q P γ]
  exact matrixSingularValues_rescaledTransitionMatrix_zero
    (hP.mul (isLeftStochastic_dbmrProjection hp.pos γ)) hp.isProbDist
    (mul_dbmrProjection_mulVec_eq hp.pos hq_eq γ) hq

/-- Pointwise singular value bound $\sigma_i(\widetilde{\Lambda}) \le \sigma_i(\widetilde{P})$. -/
theorem matrixSingularValues_rescaledTransitionMatrix_dbmr_le [Fintype r]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (i : ℕ) :
    matrixSingularValues
        (rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ)) i ≤
      matrixSingularValues (rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
        (empTransitionMatrix N)) i := by
  classical
  by_cases hn : Nonempty n
  · rw [rescaledTransitionMatrix_dbmrLambda_mul hN hΓ]
    exact matrixSingularValues_rescaledTransitionMatrix_mul_rescaledDBMRProjection_le
      hN.isPosProbDist_empInputDist.pos _ _ hΓ.assignment i
  · rw [matrix_eq_of_not_nonempty_col hn
      (rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ))
      (rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N))]

/-- Every singular value of $\widetilde{\Lambda}$ is at most $1$. -/
theorem matrixSingularValues_rescaledTransitionMatrix_dbmr_le_one [Fintype r]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ}
    (hΓ : IsHardAffiliation Γ) (i : ℕ) :
    matrixSingularValues (rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
        (dbmrLambda N Γ * Γ)) i ≤ 1 := by
  by_cases hn : Nonempty n
  · have ⟨j₀⟩ := hn; have : Nonempty m := nonempty_row_of_col hN j₀
    exact (matrixSingularValues_rescaledTransitionMatrix_dbmr_le hN hΓ i).trans
      (matrixSingularValues_rescaledTransitionMatrix_le_one
        hN.isLeftStochastic_empTransitionMatrix hN.isPosProbDist_empInputDist.nonneg
        hN.empTransitionMatrix_mulVec_empInputDist hN.isPosProbDist_empOutputDist.pos i)
  · rw [not_nonempty_iff] at hn
    exact ((matrixSingularValues_eq_zero_iff_rank_le _).mpr
      ((Matrix.rank_le_card_width _).trans (by simp))).trans_le zero_le_one

/-- Coherence monotonicity $\mathcal{C}_k(\hat{p}, \lambda \Gamma) \le
\mathcal{C}_k(\hat{p}, \widehat{P})$. -/
theorem degreeOfCoherence_dbmr_le [Fintype r] {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) (k : ℕ) :
    degreeOfCoherence k (empInputDist N) (dbmrLambda N Γ * Γ) ≤
      degreeOfCoherence k (empInputDist N) (empTransitionMatrix N) := by
  rw [degreeOfCoherence_def, degreeOfCoherence_def, dbmrLambda_mul_mulVec_empInputDist hN hΓ,
    hN.empTransitionMatrix_mulVec_empInputDist]
  exact Finset.sum_le_sum fun i _ ↦ matrixSingularValues_rescaledTransitionMatrix_dbmr_le hN hΓ i

/-- The rank of $\widetilde{\Lambda}$ is at most $|r|$. -/
theorem rank_rescaledTransitionMatrix_dbmr_le [Fintype r]
    (N : Matrix m n ℝ) (Γ : Matrix r n ℝ) :
    (rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ)).rank ≤
      Fintype.card r := by
  simp only [rescaledTransitionMatrix_def, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_right _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))

end SingularValueBounds

end Papers.arxiv_2308_07663
