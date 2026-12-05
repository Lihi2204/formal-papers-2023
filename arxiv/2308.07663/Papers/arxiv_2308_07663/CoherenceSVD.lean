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

public import Papers.arxiv_2308_07663.Notation
public import Papers.arxiv_2308_07663.CourantFischer

/-!
# Coherent Set Spectral Relaxation, Degree of Coherence, and Complete Coherence

This module formalizes the normalized transition operators, degree of coherence, classical SVD
relaxation, contraction theory, complete coherence characterization, and positive-count-matrix
erratum counterexample from Sections 3.1–3.2 and Appendix D of `arXiv:2308.07663v1` (*Coherent set
identification via direct low rank maximum likelihood estimation* by Robert M. Polzin, Ilja
Klebanov, Nikolas Nüsken, and Péter Koltai) under standard Lean axioms:

1. **Normalized transition matrices and degree of coherence (Section 3.1)**:
   density transition matrix $P' = D_q^{-1} P D_p$, symmetrically rescaled transition matrix
   $\widetilde{P} = D_q^{-1/2} P D_p^{1/2}$, degree of $r$-coherence $\mathcal{C}_r(p, P)$, and
   back-transformed rank-$r$ approximation
   $P_{\mathrm{red}} = D_q^{1/2} \widetilde{P}_{\mathrm{red}} D_p^{-1/2}$.
2. **Weighted inner-product relaxation of coherent pairs (Section 3.2)**:
   representation of $\mathbb{P}[Y \in F \mid X \in E]$ via $P'$ and weighted norms, equivalence
   $\|P' D_p^{-1/2} \tilde{e}\|_q = \|\widetilde{P} \tilde{e}\|_2$, Cauchy–Schwarz attainment at
   $f = \|P' e\|_q^{-1} P' e$, and weighted Ky Fan upper bound and attainment.
3. **Variance defect identity, Footnote 4 similarity, contraction, and complete coherence
   (Section 3.2)**:
   exact variance defect identity $\|x\|_2^2 - \|\widetilde{P} x\|_2^2 =
   \sum_{i, j} P_{ij} p_j (p_j^{-1/2} x_j - q_i^{-1/2} (\widetilde{P} x)_i)^2$, similarity
   $D_p^{-1/2} \widetilde{P}^\top \widetilde{P} D_p^{1/2} = P^\top D_q^{-1} P D_p$ and row
   stochasticity, contraction $\|\widetilde{P} x\|_2 \le \|x\|_2$, $\sigma_0(\widetilde{P}) = 1$,
   $\mathcal{C}_r(p, P) \le r$, and the characterization $\mathcal{C}_r(p, P) = r$ if and only if
   $P$ is block-diagonal with respect to nontrivial $r$-partitions $(E_k)$ and $(F_k)$.
4. **Source erratum counterexample**: explicit $2 \times 2$ positive count matrix showing that the
   unsquared single-family orthonormal sum $\sum_{k < r} \|\widetilde{P} \tilde{e}_k\|_2$ can
   strictly exceed $\sum_{k < r} \sigma_k(\widetilde{P})$.

## Main declarations

- `Papers.arxiv_2308_07663.densityTransitionMatrix`,
  `Papers.arxiv_2308_07663.rescaledTransitionMatrix`,
  `Papers.arxiv_2308_07663.degreeOfCoherence`,
  `Papers.arxiv_2308_07663.degreeOfCoherenceWithOutput`,
  `Papers.arxiv_2308_07663.classicalReducedMatrix`
- `Papers.arxiv_2308_07663.coherentPairCondProb_eq_weightedInner_densityTransitionMatrix_div_sq`,
  `Papers.arxiv_2308_07663.weightedNorm_densityTransitionMatrix_mulVec_diagInvSqrt`,
  `Papers.arxiv_2308_07663.sum_weightedInner_densityTransitionMatrix_le_degreeOfCoherence`
- `Papers.arxiv_2308_07663.norm_sq_sub_norm_rescaledTransitionMatrix_sq`,
  `Papers.arxiv_2308_07663.diagInvSqrt_mul_transpose_mul_rescaledTransitionMatrix_mul_diagSqrt`,
  `Papers.arxiv_2308_07663.matrixSingularValues_rescaledTransitionMatrix_zero`,
  `Papers.arxiv_2308_07663.degreeOfCoherence_le`,
  `Papers.arxiv_2308_07663.degreeOfCoherence_eq_iff_exists_block_partitions`
- `Papers.arxiv_2308_07663.erratumCountMatrix`,
  `Papers.arxiv_2308_07663.counterexample_unsquared_orthonormal_sum_gt_sum_singularValues`

## Source correspondence

- `\label{eq:P_tilde}`, `\label{def:coherence}` (`bibliography.tex`, lines 396–440):
  `densityTransitionMatrix`, `rescaledTransitionMatrix`, `densityTransitionMatrix_mulVec_one`,
  `degreeOfCoherence`, `degreeOfCoherenceWithOutput`.
- `\label{sec:coh_svd}`, `\label{alg:classical_approach_coherence}` (`bibliography.tex`,
  lines 443–545): `coherentPairCondProb_eq_dotProduct_div`,
  `coherentPairCondProb_eq_weightedInner_densityTransitionMatrix_div_sq`,
  `weightedNorm_densityTransitionMatrix_mulVec_diagInvSqrt`,
  `weightedInner_densityTransitionMatrix_le_weightedNorm`,
  `sum_weightedInner_densityTransitionMatrix_le_degreeOfCoherence`, `classicalReducedMatrix`,
  `diagInvSqrt_mul_transpose_mul_rescaledTransitionMatrix_mul_diagSqrt`,
  `norm_toEuclideanLin_rescaledTransitionMatrix_le`,
  `matrixSingularValues_rescaledTransitionMatrix_zero`, `degreeOfCoherence_le`,
  `degreeOfCoherence_eq_iff_exists_block_partitions`.

## Formalization Notes

- In `\label{eq:coherence_relax2}` and Appendix D
  `\label{equ:min_max_thm_singular_values_our_version}` (`arXiv:2308.07663v1`), the unsquared
  single-family orthonormal sum $\max_{(\tilde{e}_k)} \sum_{k=1}^r \|\widetilde{P} \tilde{e}_k\|_2$
  is equated to $\sum_{k=1}^r \sigma_k(\widetilde{P})$. For the positive count matrix
  $N = \begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}$ (`erratumCountMatrix`),
  $\sigma_0(\widetilde{P}) + \sigma_1(\widetilde{P}) = 3/2 < \sqrt{10}/2 =
  \|\widetilde{P} e_0\|_2 + \|\widetilde{P} e_1\|_2$
  (`counterexample_unsquared_orthonormal_sum_gt_sum_singularValues`). Both the bilinear weighted
  Ky Fan bound (`sum_weightedInner_densityTransitionMatrix_le_degreeOfCoherence`) and the
  right-singular-vector attainment (`sum_norm_toEuclideanLin_rightSingularBasis_eq`) hold.
-/

public section

namespace Papers.arxiv_2308_07663

open Function Matrix ProbabilityTheory Real BigOperators
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Normalized transition matrices, degree of coherence, and classical SVD reduction -/

section NormalizedTransition

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Density-normalized transition matrix $P' = D_q^{-1} P D_p$. -/
noncomputable def densityTransitionMatrix (p : n → ℝ) (q : m → ℝ) (P : Matrix m n ℝ) :
    Matrix m n ℝ :=
  diagInv q * P * Matrix.diagonal p

theorem densityTransitionMatrix_def (p : n → ℝ) (q : m → ℝ) (P : Matrix m n ℝ) :
    densityTransitionMatrix p q P = diagInv q * P * Matrix.diagonal p := by
  unfold densityTransitionMatrix; rfl

@[simp, grind =]
theorem densityTransitionMatrix_apply (p : n → ℝ) (q : m → ℝ) (P : Matrix m n ℝ)
    (i : m) (j : n) :
    densityTransitionMatrix p q P i j = (q i)⁻¹ * P i j * p j := by
  simp [densityTransitionMatrix_def, diagInv_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Symmetrically rescaled transition matrix $\widetilde{P} = D_q^{-1/2} P D_p^{1/2}$. -/
noncomputable def rescaledTransitionMatrix (p : n → ℝ) (q : m → ℝ) (P : Matrix m n ℝ) :
    Matrix m n ℝ :=
  diagInvSqrt q * P * diagSqrt p

theorem rescaledTransitionMatrix_def (p : n → ℝ) (q : m → ℝ) (P : Matrix m n ℝ) :
    rescaledTransitionMatrix p q P = diagInvSqrt q * P * diagSqrt p := by
  unfold rescaledTransitionMatrix; rfl

@[simp, grind =]
theorem rescaledTransitionMatrix_apply (p : n → ℝ) (q : m → ℝ) (P : Matrix m n ℝ)
    (i : m) (j : n) :
    rescaledTransitionMatrix p q P i j = (√(q i))⁻¹ * P i j * √(p j) := by
  simp [rescaledTransitionMatrix_def, diagInvSqrt_def, diagSqrt_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal]

/-- When $q = P p$ has nonvanishing entries, $P' \mathds{1}_{[n]} = \mathds{1}_{[m]}$. -/
theorem densityTransitionMatrix_mulVec_one {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hq : P.mulVec p = q) (hq0 : ∀ i, q i ≠ 0) :
    (densityTransitionMatrix p q P).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, densityTransitionMatrix_apply, mul_one]
  have hsum : ∑ j, (q i)⁻¹ * P i j * p j = (q i)⁻¹ * (P.mulVec p) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hq, inv_mul_cancel₀ (hq0 i)]

/-- For strictly positive distributions $p, q$, $\widetilde{P} = D_q^{1/2} P' D_p^{-1/2}$. -/
theorem rescaledTransitionMatrix_eq_diagSqrt_mul_densityTransitionMatrix_mul_diagInvSqrt
    {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i) (P : Matrix m n ℝ) :
    rescaledTransitionMatrix p q P =
      diagSqrt q * densityTransitionMatrix p q P * diagInvSqrt p := by
  rw [rescaledTransitionMatrix_def, densityTransitionMatrix_def]
  calc
    diagInvSqrt q * P * diagSqrt p =
        (diagSqrt q * diagInv q) * P * (Matrix.diagonal p * diagInvSqrt p) := by
      rw [diagSqrt_mul_diagInv hq, diagonal_mul_diagInvSqrt hp]
    _ = diagSqrt q * (diagInv q * P * Matrix.diagonal p) * diagInvSqrt p := by
      simp only [Matrix.mul_assoc]

/-- The degree of $r$-coherence $\mathcal{C}_r(p, P) = \sum_{i=0}^{r-1} \sigma_i(\widetilde{P})$
with $\widetilde{P} = D_{Pp}^{-1/2} P D_p^{1/2}$. -/
noncomputable def degreeOfCoherence (r : ℕ) (p : n → ℝ) (P : Matrix m n ℝ) : ℝ :=
  ∑ i ∈ Finset.range r, matrixSingularValues (rescaledTransitionMatrix p (P.mulVec p) P) i

theorem degreeOfCoherence_def (r : ℕ) (p : n → ℝ) (P : Matrix m n ℝ) :
    degreeOfCoherence r p P =
      ∑ i ∈ Finset.range r, matrixSingularValues (rescaledTransitionMatrix p (P.mulVec p) P) i := by
  unfold degreeOfCoherence; rfl

/-- Degree of $r$-coherence $\sum_{i=0}^{r-1} \sigma_i(D_q^{-1/2} \Lambda D_p^{1/2})$ with respect
to an explicit output reference distribution $q$. -/
noncomputable def degreeOfCoherenceWithOutput (r : ℕ) (p : n → ℝ) (q : m → ℝ)
    (Λ : Matrix m n ℝ) : ℝ :=
  ∑ i ∈ Finset.range r, matrixSingularValues (rescaledTransitionMatrix p q Λ) i

theorem degreeOfCoherenceWithOutput_def (r : ℕ) (p : n → ℝ) (q : m → ℝ) (Λ : Matrix m n ℝ) :
    degreeOfCoherenceWithOutput r p q Λ =
      ∑ i ∈ Finset.range r, matrixSingularValues (rescaledTransitionMatrix p q Λ) i := by
  unfold degreeOfCoherenceWithOutput; rfl

/-- When $\Lambda p = q$, `degreeOfCoherenceWithOutput r p q Λ` coincides with
`degreeOfCoherence r p Λ`. -/
theorem degreeOfCoherenceWithOutput_eq_degreeOfCoherence (r : ℕ) {p : n → ℝ} {q : m → ℝ}
    {Λ : Matrix m n ℝ} (h : Λ.mulVec p = q) :
    degreeOfCoherenceWithOutput r p q Λ = degreeOfCoherence r p Λ := by
  rw [degreeOfCoherenceWithOutput_def, degreeOfCoherence_def, h]

/-- Back-transformed classical rank-$r$ approximation
$P_{\mathrm{red}} = D_q^{1/2} \widetilde{P}_{\mathrm{red}} D_p^{-1/2}$, whose rescaled matrix
recovers `truncatedSVD r (rescaledTransitionMatrix p q P)` when $p, q > 0$. -/
noncomputable def classicalReducedMatrix (r : ℕ) (p : n → ℝ) (q : m → ℝ) (P : Matrix m n ℝ) :
    Matrix m n ℝ :=
  diagSqrt q * truncatedSVD r (rescaledTransitionMatrix p q P) * diagInvSqrt p

theorem classicalReducedMatrix_def (r : ℕ) (p : n → ℝ) (q : m → ℝ) (P : Matrix m n ℝ) :
    classicalReducedMatrix r p q P =
      diagSqrt q * truncatedSVD r (rescaledTransitionMatrix p q P) * diagInvSqrt p := by
  unfold classicalReducedMatrix; rfl

/-- Rescaling `classicalReducedMatrix r p q P` recovers `truncatedSVD r P̃`. -/
theorem rescaledTransitionMatrix_classicalReducedMatrix (r : ℕ) {p : n → ℝ} {q : m → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i) (P : Matrix m n ℝ) :
    rescaledTransitionMatrix p q (classicalReducedMatrix r p q P) =
      truncatedSVD r (rescaledTransitionMatrix p q P) := by
  rw [rescaledTransitionMatrix_def, classicalReducedMatrix_def]
  calc
    diagInvSqrt q * (diagSqrt q * truncatedSVD r (rescaledTransitionMatrix p q P) *
        diagInvSqrt p) * diagSqrt p =
      (diagInvSqrt q * diagSqrt q) * truncatedSVD r (rescaledTransitionMatrix p q P) *
        (diagInvSqrt p * diagSqrt p) := by
      simp only [Matrix.mul_assoc]
    _ = truncatedSVD r (rescaledTransitionMatrix p q P) := by
      rw [diagInvSqrt_mul_diagSqrt hq, diagInvSqrt_mul_diagSqrt hp, Matrix.one_mul, Matrix.mul_one]

end NormalizedTransition

/-! ### 2. Section 3.2: Conditional probability and weighted inner-product relaxation -/

section CoherenceRelaxation

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Vector and diagonal-matrix form of the conditional transition probability:
$\mathbb{P}[Y \in F \mid X \in E] =
\frac{\langle \mathds{1}_F, P D_p \mathds{1}_E \rangle_2}
{\langle \mathds{1}_E, D_p \mathds{1}_E \rangle_2}$. -/
theorem coherentPairCondProb_eq_dotProduct_div (p : n → ℝ) (P : Matrix m n ℝ) (E : Finset n)
    (F : Finset m) :
    coherentPairCondProb p P E F =
      (indicatorVec F ⬝ᵥ (P * Matrix.diagonal p).mulVec (indicatorVec E)) /
        (indicatorVec E ⬝ᵥ (Matrix.diagonal p).mulVec (indicatorVec E)) := by
  have hcol : ∀ i, ((P * Matrix.diagonal p).mulVec (indicatorVec E)) i =
      ∑ j ∈ E, P i j * p j := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, indicatorVec_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hnum : ∑ i ∈ F, ∑ j ∈ E, P i j * p j =
      indicatorVec F ⬝ᵥ (P * Matrix.diagonal p).mulVec (indicatorVec E) := by
    simp only [dotProduct, hcol, indicatorVec_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [coherentPairCondProb_def, hnum, ← weightedInner_eq_dotProduct_diagonal,
    ← weightedNormSq_def, weightedNormSq_indicatorVec]

/-- Weighted inner-product form of the conditional transition probability via $P' = D_q^{-1} P D_p$
for $p \ge 0$ and nonvanishing $q$:
$\mathbb{P}[Y \in F \mid X \in E] =
\frac{\langle \mathds{1}_F, P' \mathds{1}_E \rangle_q}{\|\mathds{1}_E\|_p^2}$. -/
theorem coherentPairCondProb_eq_weightedInner_densityTransitionMatrix_div_sq
    {p : n → ℝ} (hp : ∀ j, 0 ≤ p j) {q : m → ℝ} (hq : ∀ i, q i ≠ 0) (P : Matrix m n ℝ)
    (E : Finset n) (F : Finset m) :
    coherentPairCondProb p P E F =
      weightedInner q (indicatorVec F)
        ((densityTransitionMatrix p q P).mulVec (indicatorVec E)) /
        (weightedNorm p (indicatorVec E)) ^ 2 := by
  rw [coherentPairCondProb_eq_dotProduct_div, ← weightedInner_eq_dotProduct_diagonal,
    ← weightedNormSq_def, ← sq_weightedNorm hp]
  congr 1
  rw [weightedInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, densityTransitionMatrix_apply]
  have hsum : q i * ∑ j, (q i)⁻¹ * P i j * p j * indicatorVec E j =
      ∑ j, P i j * p j * indicatorVec E j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show q i * ((q i)⁻¹ * P i j * p j * indicatorVec E j) =
      (q i * (q i)⁻¹) * (P i j * p j * indicatorVec E j) by ring,
      mul_inv_cancel₀ (hq i), one_mul]
  rw [← hsum]; ring

/-- For strictly positive distributions $p$ and $q$,
$\|P' D_p^{-1/2} \tilde{e}\|_q = \|\widetilde{P} \tilde{e}\|_2$. -/
theorem weightedNorm_densityTransitionMatrix_mulVec_diagInvSqrt
    {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    (P : Matrix m n ℝ) (e : n → ℝ) :
    weightedNorm q ((densityTransitionMatrix p q P).mulVec ((diagInvSqrt p).mulVec e)) =
      ‖(Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) (WithLp.toLp 2 e)‖ := by
  have hmul : (diagSqrt q).mulVec
      ((densityTransitionMatrix p q P).mulVec ((diagInvSqrt p).mulVec e)) =
      (rescaledTransitionMatrix p q P).mulVec e := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← rescaledTransitionMatrix_eq_diagSqrt_mul_densityTransitionMatrix_mul_diagInvSqrt hp hq P]
  rw [weightedNorm_eq_norm_toLp_diagSqrt (fun i ↦ le_of_lt (hq i)), hmul]
  rfl

/-- Cauchy–Schwarz upper bound for the coherence relaxation: for $\|f\|_q = 1$,
$\langle f, P' e \rangle_q \le \|P' e\|_q$, with attainment at $f = \|P' e\|_q^{-1} P' e$ when
$\|P' e\|_q > 0$. -/
theorem weightedInner_densityTransitionMatrix_le_weightedNorm
    (p : n → ℝ) {q : m → ℝ} (hq : ∀ i, 0 ≤ q i) (P : Matrix m n ℝ)
    {f : m → ℝ} (hf : weightedNorm q f = 1) (e : n → ℝ) :
    weightedInner q f ((densityTransitionMatrix p q P).mulVec e) ≤
      weightedNorm q ((densityTransitionMatrix p q P).mulVec e) := by
  calc
    weightedInner q f ((densityTransitionMatrix p q P).mulVec e) ≤
        weightedNorm q f * weightedNorm q ((densityTransitionMatrix p q P).mulVec e) :=
      weightedInner_le_weightedNorm_mul_weightedNorm hq f _
    _ = weightedNorm q ((densityTransitionMatrix p q P).mulVec e) := by rw [hf, one_mul]

/-- Weighted Ky Fan upper bound: for any $p$-orthonormal family
$e : \mathrm{Fin}\,r \to n \to \mathbb{R}$ and $q$-orthonormal family
$f : \mathrm{Fin}\,r \to m \to \mathbb{R}$ ($p, q > 0$, $q = P p$),
$\sum_{k < r} \langle f_k, P' e_k \rangle_q \le \mathcal{C}_r(p, P)$. -/
theorem sum_weightedInner_densityTransitionMatrix_le_degreeOfCoherence
    {r : ℕ} {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    {P : Matrix m n ℝ} (hq_eq : P.mulVec p = q)
    {e : Fin r → n → ℝ} {f : Fin r → m → ℝ}
    (he : IsWeightedOrthonormal p e) (hf : IsWeightedOrthonormal q f) :
    ∑ k : Fin r, weightedInner q (f k) ((densityTransitionMatrix p q P).mulVec (e k)) ≤
      degreeOfCoherence r p P := by
  set e' : Fin r → EuclideanSpace ℝ n := fun k ↦ WithLp.toLp 2 ((diagSqrt p).mulVec (e k))
  set f' : Fin r → EuclideanSpace ℝ m := fun k ↦ WithLp.toLp 2 ((diagSqrt q).mulVec (f k))
  have he_eq : ∀ k, (diagInvSqrt p).mulVec (e' k).ofLp = e k := fun k ↦ by
    change (diagInvSqrt p).mulVec ((diagSqrt p).mulVec (e k)) = e k
    rw [Matrix.mulVec_mulVec, diagInvSqrt_mul_diagSqrt hp, Matrix.one_mulVec]
  have hf_eq : ∀ k, (diagInvSqrt q).mulVec (f' k).ofLp = f k := fun k ↦ by
    change (diagInvSqrt q).mulVec ((diagSqrt q).mulVec (f k)) = f k
    rw [Matrix.mulVec_mulVec, diagInvSqrt_mul_diagSqrt hq, Matrix.one_mulVec]
  have he' : Orthonormal ℝ e' := by
    rw [← isWeightedOrthonormal_diagInvSqrt_iff hp]
    simpa [he_eq] using he
  have hf' : Orthonormal ℝ f' := by
    rw [← isWeightedOrthonormal_diagInvSqrt_iff hq]
    simpa [hf_eq] using hf
  have hmat : diagSqrt q * densityTransitionMatrix p q P =
      rescaledTransitionMatrix p q P * diagSqrt p := by
    rw [rescaledTransitionMatrix_eq_diagSqrt_mul_densityTransitionMatrix_mul_diagInvSqrt hp hq P,
      Matrix.mul_assoc _ (diagInvSqrt p) (diagSqrt p), diagInvSqrt_mul_diagSqrt hp,
      Matrix.mul_one]
  have hterm : ∀ k : Fin r,
      weightedInner q (f k) ((densityTransitionMatrix p q P).mulVec (e k)) =
        ⟪f' k, (Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) (e' k)⟫_ℝ := fun k ↦ by
    rw [weightedInner_eq_inner_toLp_diagSqrt (fun i ↦ le_of_lt (hq i))]
    congr 1
    ext i
    change ((diagSqrt q).mulVec ((densityTransitionMatrix p q P).mulVec (e k))) i =
      ((rescaledTransitionMatrix p q P).mulVec ((diagSqrt p).mulVec (e k))) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]
  simp_rw [hterm]
  rw [degreeOfCoherence_def, hq_eq]
  exact sum_inner_toEuclideanLin_orthonormal_le _ hf' he'

end CoherenceRelaxation

/-! ### 3. Variance defect identity, Footnote 4 similarity, contraction, and complete coherence -/

section ContractionAndCompleteCoherence

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Footnote 4 similarity identity:
$D_p^{-1/2} \widetilde{P}^\top \widetilde{P} D_p^{1/2} = P^\top D_q^{-1} P D_p$ for $p, q > 0$,
and the transpose $(P^\top D_q^{-1} P D_p)^\top$ is left stochastic when $P$ is left stochastic and
$q = P p$. -/
theorem diagInvSqrt_mul_transpose_mul_rescaledTransitionMatrix_mul_diagSqrt
    {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hP : IsLeftStochastic P) (hp : ∀ j, 0 < p j) (hq_eq : P.mulVec p = q) (hq : ∀ i, 0 < q i) :
    diagInvSqrt p * (rescaledTransitionMatrix p q P)ᵀ * rescaledTransitionMatrix p q P *
        diagSqrt p = Pᵀ * diagInv q * P * Matrix.diagonal p ∧
      IsLeftStochastic (Pᵀ * diagInv q * P * Matrix.diagonal p)ᵀ := by
  refine ⟨?_, ?_⟩
  · rw [rescaledTransitionMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
      diagSqrt_transpose, diagInvSqrt_transpose]
    have hq_inv : diagInvSqrt q * diagInvSqrt q = diagInv q := by
      rw [diagInvSqrt_def, diagInv_def, Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      rw [vecInvSqrt_apply, vecInv_apply, ← mul_inv, Real.mul_self_sqrt (le_of_lt (hq i))]
    calc
      diagInvSqrt p * (diagSqrt p * (Pᵀ * diagInvSqrt q)) *
          (diagInvSqrt q * P * diagSqrt p) * diagSqrt p =
        (diagInvSqrt p * diagSqrt p) * Pᵀ * (diagInvSqrt q * diagInvSqrt q) * P *
          (diagSqrt p * diagSqrt p) := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * diagInv q * P * Matrix.diagonal p := by
        rw [diagInvSqrt_mul_diagSqrt hp, hq_inv,
          diagSqrt_mul_diagSqrt (fun j ↦ le_of_lt (hp j)), Matrix.one_mul]
  · rw [isLeftStochastic_iff]
    have hentry : ∀ j l : n, (Pᵀ * diagInv q * P * Matrix.diagonal p)ᵀ j l =
        ∑ i : m, P i l * (q i)⁻¹ * P i j * p j := fun j l ↦ by
      rw [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diagInv_def, Matrix.mul_diagonal, Matrix.transpose_apply, vecInv_apply]
    refine ⟨fun j l ↦ ?_, fun l ↦ ?_⟩
    · rw [hentry]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (mul_nonneg (mul_nonneg (hP.nonneg i l) (inv_nonneg.mpr (le_of_lt (hq i))))
          (hP.nonneg i j)) (le_of_lt (hp j))
    · simp_rw [hentry]
      rw [Finset.sum_comm]
      calc
        ∑ i : m, ∑ j : n, P i l * (q i)⁻¹ * P i j * p j =
            ∑ i : m, P i l * ((q i)⁻¹ * ∑ j : n, P i j * p j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : m, P i l * 1 := Finset.sum_congr rfl fun i _ ↦ by
            have hqi : ∑ j : n, P i j * p j = q i := by rw [← hq_eq]; rfl
            rw [hqi, inv_mul_cancel₀ (ne_of_gt (hq i))]
        _ = 1 := by simp [hP.col_sum l]

/-- Exact variance defect identity for the rescaled transition matrix $\widetilde{P}$: for $p > 0$,
left stochastic $P$, and $q = P p > 0$,
$\|x\|_2^2 - \|\widetilde{P} x\|_2^2 =
\sum_{i, j} P_{ij} p_j (p_j^{-1/2} x_j - q_i^{-1/2} (\widetilde{P} x)_i)^2$. -/
theorem norm_sq_sub_norm_rescaledTransitionMatrix_sq
    {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hP : IsLeftStochastic P) (hp : ∀ j, 0 < p j) (hq_eq : P.mulVec p = q) (hq : ∀ i, 0 < q i)
    (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 - ‖(Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) x‖ ^ 2 =
      ∑ i : m, ∑ j : n, P i j * p j *
        ((√(p j))⁻¹ * x.ofLp j -
          (√(q i))⁻¹ *
            ((Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) x).ofLp i) ^ 2 := by
  set y : m → ℝ := fun i ↦
    ((Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) x).ofLp i
  have hy : ∀ i : m, (√(q i)) * y i = ∑ j : n, P i j * √(p j) * x.ofLp j := fun i ↦ by
    have hyi : y i = ∑ j : n, (√(q i))⁻¹ * P i j * √(p j) * x.ofLp j := by
      change ((rescaledTransitionMatrix p q P).mulVec x.ofLp) i = _
      simp only [Matrix.mulVec, dotProduct, rescaledTransitionMatrix_apply]
    rw [hyi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsqrtq : √(q i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hq i))
    rw [show √(q i) * ((√(q i))⁻¹ * P i j * √(p j) * x.ofLp j) =
      (√(q i) * (√(q i))⁻¹) * (P i j * √(p j) * x.ofLp j) by ring,
      mul_inv_cancel₀ hsqrtq, one_mul]
  have hexpand : ∀ i : m,
      ∑ j : n, P i j * p j * ((√(p j))⁻¹ * x.ofLp j - (√(q i))⁻¹ * y i) ^ 2 =
        (∑ j : n, P i j * x.ofLp j ^ 2) - y i ^ 2 := fun i ↦ by
    have h1 : ∀ j : n, P i j * p j * ((√(p j))⁻¹ * x.ofLp j) ^ 2 = P i j * x.ofLp j ^ 2 :=
      fun j ↦ by
        rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt (hp j))]
        have hpj : p j ≠ 0 := ne_of_gt (hp j)
        field_simp
    have h2 : ∑ j : n, P i j * p j * (2 * ((√(p j))⁻¹ * x.ofLp j) * ((√(q i))⁻¹ * y i)) =
        2 * y i ^ 2 := by
      have hterm : ∀ j : n,
          P i j * p j * (2 * ((√(p j))⁻¹ * x.ofLp j) * ((√(q i))⁻¹ * y i)) =
            (2 * (√(q i))⁻¹ * y i) * (P i j * √(p j) * x.ofLp j) := fun j ↦ by
        have hsqrtp : √(p j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hp j))
        have hp_sq : p j = √(p j) * √(p j) := (Real.mul_self_sqrt (le_of_lt (hp j))).symm
        calc
          P i j * p j * (2 * ((√(p j))⁻¹ * x.ofLp j) * ((√(q i))⁻¹ * y i)) =
              P i j * (√(p j) * √(p j)) *
                (2 * ((√(p j))⁻¹ * x.ofLp j) * ((√(q i))⁻¹ * y i)) := by
            rw [← hp_sq]
          _ = (√(p j) * (√(p j))⁻¹) *
                ((2 * (√(q i))⁻¹ * y i) * (P i j * √(p j) * x.ofLp j)) := by ring
          _ = (2 * (√(q i))⁻¹ * y i) * (P i j * √(p j) * x.ofLp j) := by
            rw [mul_inv_cancel₀ hsqrtp, one_mul]
      simp_rw [hterm, ← Finset.mul_sum, ← hy i]
      have hsqrtq : √(q i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hq i))
      calc
        2 * (√(q i))⁻¹ * y i * (√(q i) * y i) =
            ((√(q i))⁻¹ * √(q i)) * (2 * y i ^ 2) := by ring
        _ = 2 * y i ^ 2 := by rw [inv_mul_cancel₀ hsqrtq, one_mul]
    have h3 : ∑ j : n, P i j * p j * ((√(q i))⁻¹ * y i) ^ 2 = y i ^ 2 := by
      simp_rw [← Finset.sum_mul]
      have hqi : ∑ j : n, P i j * p j = q i := by rw [← hq_eq]; rfl
      rw [hqi, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt (hq i)),
        mul_inv_cancel_left₀ (ne_of_gt (hq i))]
    have hsplit : ∑ j : n, P i j * p j * ((√(p j))⁻¹ * x.ofLp j - (√(q i))⁻¹ * y i) ^ 2 =
        (∑ j : n, P i j * p j * ((√(p j))⁻¹ * x.ofLp j) ^ 2) -
          (∑ j : n, P i j * p j * (2 * ((√(p j))⁻¹ * x.ofLp j) * ((√(q i))⁻¹ * y i))) +
          ∑ j : n, P i j * p j * ((√(q i))⁻¹ * y i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, Finset.sum_congr rfl fun j _ ↦ h1 j, h2, h3]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hexpand i, Finset.sum_sub_distrib,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hx_sum : ∑ i : m, ∑ j : n, P i j * x.ofLp j ^ 2 = ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hP.col_sum j, one_mul, Real.norm_eq_abs, sq_abs]
  have hy_sum : ∑ i : m, y i ^ 2 = ∑ i : m, ‖y i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hx_sum, hy_sum]

/-- For a nonnegative input vector $p$ and strictly positive output vector $q = P p$,
$\widetilde{P} p^{1/2} = q^{1/2}$, and $\widetilde{P}^\top q^{1/2} = p^{1/2}$ when $P$ is left
stochastic. -/
theorem rescaledTransitionMatrix_mulVec_vecSqrt
    {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq_eq : P.mulVec p = q) (hq : ∀ i, 0 < q i) :
    (rescaledTransitionMatrix p q P).mulVec (vecSqrt p) = vecSqrt q := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rescaledTransitionMatrix_apply, vecSqrt_apply]
  have hsum : ∑ j, (√(q i))⁻¹ * P i j * √(p j) * √(p j) =
      (√(q i))⁻¹ * ∑ j, P i j * p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (√(q i))⁻¹ * P i j * √(p j) * √(p j) =
          (√(q i))⁻¹ * (P i j * (√(p j) * √(p j))) := by ring
      _ = (√(q i))⁻¹ * (P i j * p j) := by rw [Real.mul_self_sqrt (hp j)]
  have hqi : ∑ j, P i j * p j = q i := by rw [← hq_eq]; rfl
  have hsqrt : √(q i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hq i))
  rw [hsum, hqi]
  calc
    (√(q i))⁻¹ * q i = (√(q i))⁻¹ * (√(q i) * √(q i)) := by
      congr 1; exact (Real.mul_self_sqrt (le_of_lt (hq i))).symm
    _ = ((√(q i))⁻¹ * √(q i)) * √(q i) := by ring
    _ = √(q i) := by rw [mul_comm (√(q i))⁻¹, mul_inv_cancel₀ hsqrt, one_mul]

/-- The rescaled transition matrix $\widetilde{P}$ of a left stochastic matrix $P$ with $p \ge 0$
and $q = P p > 0$ is a contraction in the Euclidean norm: $\|\widetilde{P} x\|_2 \le \|x\|_2$. -/
theorem norm_toEuclideanLin_rescaledTransitionMatrix_le
    {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hP : IsLeftStochastic P) (hp : ∀ j, 0 ≤ p j) (hq_eq : P.mulVec p = q) (hq : ∀ i, 0 < q i)
    (x : EuclideanSpace ℝ n) :
    ‖(Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) x‖ ≤ ‖x‖ := by
  have hsq : ‖(Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : m,
        ‖((Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) x).ofLp i‖ ^ 2 ≤
          ∑ j : n, P i j * ‖x.ofLp j‖ ^ 2 := fun i ↦ by
      simp only [Real.norm_eq_abs, sq_abs]
      change (((rescaledTransitionMatrix p q P).mulVec x.ofLp) i) ^ 2 ≤
        ∑ j : n, P i j * x.ofLp j ^ 2
      simp only [Matrix.mulVec, dotProduct, rescaledTransitionMatrix_apply]
      have hfactor : (∑ j : n, (√(q i))⁻¹ * P i j * √(p j) * x.ofLp j) =
          (√(q i))⁻¹ * ∑ j : n, √(P i j * p j) * (√(P i j) * x.ofLp j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hPij : √(P i j) * √(P i j) = P i j := Real.mul_self_sqrt (hP.nonneg i j)
        rw [Real.sqrt_mul (hP.nonneg i j),
          show (√(q i))⁻¹ * P i j * √(p j) * x.ofLp j =
            (√(q i))⁻¹ * ((√(P i j) * √(P i j)) * √(p j) * x.ofLp j) by rw [hPij]; ring]
        ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
        (fun j ↦ √(P i j * p j)) (fun j ↦ √(P i j) * x.ofLp j)
      have hsum1 : ∑ j : n, √(P i j * p j) ^ 2 = q i := by
        rw [← hq_eq]
        change ∑ j : n, √(P i j * p j) ^ 2 = ∑ j : n, P i j * p j
        exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (mul_nonneg (hP.nonneg i j) (hp j))
      have hsum2 : ∑ j : n, (√(P i j) * x.ofLp j) ^ 2 = ∑ j : n, P i j * x.ofLp j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hP.nonneg i j)]
      rw [hsum1, hsum2] at hcs
      rw [hfactor, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt (hq i))]
      calc
        (q i)⁻¹ * (∑ j : n, √(P i j * p j) * (√(P i j) * x.ofLp j)) ^ 2 ≤
            (q i)⁻¹ * (q i * ∑ j : n, P i j * x.ofLp j ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (le_of_lt (hq i)))
        _ = ∑ j : n, P i j * x.ofLp j ^ 2 := inv_mul_cancel_left₀ (ne_of_gt (hq i)) _
    calc
      ∑ i : m, ‖((Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) x).ofLp i‖ ^ 2 ≤
          ∑ i : m, ∑ j : n, P i j * ‖x.ofLp j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ∑ j : n, (∑ i : m, P i j) * ‖x.ofLp j‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ j : n, ‖x.ofLp j‖ ^ 2 := by simp [hP.col_sum]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Every singular value of $\widetilde{P}$ is at most $1$. -/
theorem matrixSingularValues_rescaledTransitionMatrix_le_one
    {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hP : IsLeftStochastic P) (hp : ∀ j, 0 ≤ p j) (hq_eq : P.mulVec p = q) (hq : ∀ i, 0 < q i)
    (i : ℕ) :
    matrixSingularValues (rescaledTransitionMatrix p q P) i ≤ 1 := by
  rw [matrixSingularValues_def]
  refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ ?_) i
  simpa using norm_toEuclideanLin_rescaledTransitionMatrix_le hP hp hq_eq hq x

/-- For a left stochastic matrix $P$, probability distribution $p$, and $q = P p > 0$,
$\sigma_0(\widetilde{P}) = 1$. -/
theorem matrixSingularValues_rescaledTransitionMatrix_zero
    {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hP : IsLeftStochastic P) (hp : IsProbDist p) (hq_eq : P.mulVec p = q) (hq : ∀ i, 0 < q i) :
    matrixSingularValues (rescaledTransitionMatrix p q P) 0 = 1 := by
  refine le_antisymm
    (matrixSingularValues_rescaledTransitionMatrix_le_one hP hp.nonneg hq_eq hq 0) ?_
  rw [matrixSingularValues_def, ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  set T := Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)
  set x : EuclideanSpace ℝ n := WithLp.toLp 2 (vecSqrt p)
  have hx : ‖x‖ = 1 := norm_toLp_vecSqrt_eq_one hp
  have hTx : T x = WithLp.toLp 2 (vecSqrt q) := by
    change WithLp.toLp 2 ((rescaledTransitionMatrix p q P).mulVec (vecSqrt p)) = _
    rw [rescaledTransitionMatrix_mulVec_vecSqrt hp.nonneg hq_eq hq]
  have hTx_norm : ‖T x‖ = 1 := by
    rw [hTx]; exact norm_toLp_vecSqrt_eq_one (hq_eq ▸ hP.mulVec_isProbDist hp)
  have hle := T.toContinuousLinearMap.le_opNorm x
  rwa [LinearMap.coe_toContinuousLinearMap', hTx_norm, hx, mul_one] at hle

/-- For left stochastic $P$ with $p \ge 0$ and $q = P p > 0$,
`degreeOfCoherenceWithOutput r p q P ≤ r`. -/
theorem degreeOfCoherenceWithOutput_le
    (r : ℕ) {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hP : IsLeftStochastic P) (hp : ∀ j, 0 ≤ p j) (hq_eq : P.mulVec p = q) (hq : ∀ i, 0 < q i) :
    degreeOfCoherenceWithOutput r p q P ≤ r := by
  rw [degreeOfCoherenceWithOutput_def]
  calc
    ∑ i ∈ Finset.range r, matrixSingularValues (rescaledTransitionMatrix p q P) i ≤
        ∑ _i ∈ Finset.range r, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦
        matrixSingularValues_rescaledTransitionMatrix_le_one hP hp hq_eq hq i
    _ = r := by simp

/-- For left stochastic $P$ with $p \ge 0$ and $P p > 0$, $\mathcal{C}_r(p, P) \le r$. -/
theorem degreeOfCoherence_le
    (r : ℕ) {p : n → ℝ} {P : Matrix m n ℝ}
    (hP : IsLeftStochastic P) (hp : ∀ j, 0 ≤ p j) (hq : ∀ i, 0 < (P.mulVec p) i) :
    degreeOfCoherence r p P ≤ r := by
  rw [← degreeOfCoherenceWithOutput_eq_degreeOfCoherence r rfl]
  exact degreeOfCoherenceWithOutput_le r hP hp rfl hq

private def transitionSetoid (P : Matrix m n ℝ) : Setoid n :=
  Relation.EqvGen.setoid fun a b ↦ ∃ i : m, 0 < P i a ∧ 0 < P i b

/-- Complete coherence characterization: for $r \ge 1$, strictly positive input distribution $p$,
left stochastic $P$, and strictly positive output distribution $P p > 0$,
$\mathcal{C}_r(p, P) = r$ holds if and only if there exist nontrivial $r$-partitions
$(E_k)_{k \in \mathrm{Fin}\,r}$ of $n$ and $(F_k)_{k \in \mathrm{Fin}\,r}$ of $m$ such that every
positive transition entry $P_{ij} > 0$ maps $j \in E_k$ to $i \in F_k$ for the same index $k$
(and in that case `coherentPartitionObjective p P E F = r`). -/
theorem degreeOfCoherence_eq_iff_exists_block_partitions
    {r : ℕ} (hr : 0 < r) {p : n → ℝ} (hp : IsPosProbDist p) {P : Matrix m n ℝ}
    (hP : IsLeftStochastic P) (hq : ∀ i, 0 < (P.mulVec p) i) :
    degreeOfCoherence r p P = r ↔
      ∃ (E : Fin r → Finset n) (F : Fin r → Finset m),
        IsNontrivialPartition E ∧ IsNontrivialPartition F ∧
          (∀ i j, 0 < P i j → ∃ k, j ∈ E k ∧ i ∈ F k) ∧
          coherentPartitionObjective p P E F = r := by
  classical
  set q := P.mulVec p
  set M := rescaledTransitionMatrix p q P
  constructor
  · intro hcoh
    have hσ1 : ∀ k < r, matrixSingularValues M k = 1 := fun k hk ↦ by
      by_contra hne
      have hlt : matrixSingularValues M k < 1 :=
        lt_of_le_of_ne (matrixSingularValues_rescaledTransitionMatrix_le_one hP hp.nonneg rfl hq k)
          hne
      have hsum_lt : ∑ i ∈ Finset.range r, matrixSingularValues M i <
          ∑ _i ∈ Finset.range r, (1 : ℝ) :=
        Finset.sum_lt_sum
          (fun i _ ↦ matrixSingularValues_rescaledTransitionMatrix_le_one hP hp.nonneg rfl hq i)
          ⟨k, Finset.mem_range.mpr hk, hlt⟩
      rw [← degreeOfCoherence_def] at hsum_lt
      simp [hcoh] at hsum_lt
    have hrn : r ≤ Fintype.card n := by
      by_contra hgt
      push Not at hgt
      have h0 : matrixSingularValues M (r - 1) = 0 := by
        rw [matrixSingularValues_eq_zero_iff_rank_le]
        exact (Matrix.rank_le_card_width M).trans (by omega)
      linarith [hσ1 (r - 1) (Nat.sub_lt hr Nat.one_pos)]
    set W := dominantRightSingularSubspace M (r - 1)
    have hWdim : Module.finrank ℝ W = r := by
      have h := finrank_dominantRightSingularSubspace M (k := r - 1) (by omega)
      rwa [Nat.sub_add_cancel hr] at h
    have hWiso : ∀ x ∈ W, ‖(Matrix.toEuclideanLin M) x‖ = ‖x‖ := fun x hxW ↦ by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · refine le_antisymm
          (norm_toEuclideanLin_rescaledTransitionMatrix_le hP hp.nonneg rfl hq x) ?_
        have hlow := (matrixSingularValues_le_norm_on_dominantRightSingularSubspace M
          (k := r - 1) (by omega)).1 (‖x‖⁻¹ • x) (W.smul_mem _ hxW)
          (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)])
        rw [hσ1 (r - 1) (Nat.sub_lt hr Nat.one_pos), map_smul, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_norm, one_le_inv_mul₀ (norm_pos_iff.mpr hx0)] at hlow
        exact hlow
    have hconst : ∀ x ∈ W, ∀ a b : n, (transitionSetoid P).r a b →
        (√(p a))⁻¹ * x.ofLp a = (√(p b))⁻¹ * x.ofLp b := fun x hxW a b hab ↦ by
      have hdef := norm_sq_sub_norm_rescaledTransitionMatrix_sq hP hp.pos rfl hq x
      rw [hWiso x hxW, sub_self] at hdef
      have hzero : ∀ i j, P i j * p j *
          ((√(p j))⁻¹ * x.ofLp j -
            (√(q i))⁻¹ * ((Matrix.toEuclideanLin M) x).ofLp i) ^ 2 = 0 := fun i j ↦ by
        have hsum0 : ∑ i' : m, ∑ j' : n, P i' j' * p j' *
            ((√(p j'))⁻¹ * x.ofLp j' -
              (√(q i'))⁻¹ * ((Matrix.toEuclideanLin M) x).ofLp i') ^ 2 = 0 := hdef.symm
        have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ mul_nonneg (mul_nonneg (hP.nonneg i' j') (hp.nonneg j'))
            (sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
          mul_nonneg (mul_nonneg (hP.nonneg i j') (hp.nonneg j')) (sq_nonneg _)).mp
          hrow0 j (Finset.mem_univ j)
      have hedge : ∀ a' b' : n, (∃ i : m, 0 < P i a' ∧ 0 < P i b') →
          (√(p a'))⁻¹ * x.ofLp a' = (√(p b'))⁻¹ * x.ofLp b' := by
        rintro a' b' ⟨i, ha', hb'⟩
        have hza := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero i a')).resolve_left
          (ne_of_gt (mul_pos ha' (hp.pos a'))))
        have hzb := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero i b')).resolve_left
          (ne_of_gt (mul_pos hb' (hp.pos b'))))
        linarith
      induction hab with
      | rel _ _ h => exact hedge _ _ h
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    let Q := Quotient (transitionSetoid P)
    let L : W →ₗ[ℝ] (Q → ℝ) :=
      { toFun := fun x ↦ Quotient.lift (fun j ↦ (√(p j))⁻¹ * x.1.ofLp j) (hconst x.1 x.2)
        map_add' := fun x y ↦ by
          ext qv; refine Quotient.inductionOn qv fun j ↦ ?_; simp [mul_add]
        map_smul' := fun c x ↦ by
          ext qv; refine Quotient.inductionOn qv fun j ↦ ?_; simp; ring }
    have hLinj : Injective L := fun x y hxy ↦ by
      apply Subtype.ext; ext j
      have hj : L x (Quotient.mk (transitionSetoid P) j) =
          L y (Quotient.mk (transitionSetoid P) j) := congr_fun hxy _
      dsimp [L] at hj
      exact mul_left_cancel₀ (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hp.pos j)))) hj
    have hcardQ : r ≤ Fintype.card Q := by
      have hdim := LinearMap.finrank_le_finrank_of_injective hLinj
      rwa [hWdim, Module.finrank_pi] at hdim
    let projQ : Q → Fin r := fun qv ↦ ⟨min (Fintype.equivFin Q qv).val (r - 1), by omega⟩
    have hprojQ_surj : Surjective projQ := fun k ↦ by
      refine ⟨(Fintype.equivFin Q).symm ⟨k.val, lt_of_lt_of_le k.isLt hcardQ⟩, ?_⟩
      ext
      simp [projQ, Nat.min_eq_left (Nat.le_sub_one_of_lt k.isLt)]
    let γ : n → Fin r := fun j ↦ projQ (Quotient.mk (transitionSetoid P) j)
    have hγ_surj : Surjective γ := hprojQ_surj.comp Quotient.mk_surjective
    have hex_col : ∀ i : m, ∃ j : n, 0 < P i j := fun i ↦ by
      by_contra! hle
      have h0 : (P.mulVec p) i = 0 := by
        change ∑ j : n, P i j * p j = 0
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [le_antisymm (hle j) (hP.nonneg i j), zero_mul]
      linarith [hq i]
    let δ : m → Fin r := fun i ↦ γ (hex_col i).choose
    have hδ_eq : ∀ i j, 0 < P i j → δ i = γ j := fun i j hij ↦ by
      have hrel : (transitionSetoid P).r (hex_col i).choose j :=
        Relation.EqvGen.rel _ _ ⟨i, (hex_col i).choose_spec, hij⟩
      exact congr_arg projQ (Quotient.sound hrel)
    have hδ_surj : Surjective δ := fun k ↦ by
      obtain ⟨j, rfl⟩ := hγ_surj k
      have hex_row : ∃ i : m, 0 < P i j := by
        by_contra! hle
        have h0 : ∑ i : m, P i j = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (hle i) (hP.nonneg i j)
        linarith [hP.col_sum j]
      obtain ⟨i, hij⟩ := hex_row
      exact ⟨i, hδ_eq i j hij⟩
    refine ⟨clusterFiber γ, clusterFiber δ,
      (isNontrivialPartition_clusterFiber_iff_surjective γ).mpr hγ_surj,
      (isNontrivialPartition_clusterFiber_iff_surjective δ).mpr hδ_surj,
      fun i j hij ↦ ⟨γ j, mem_clusterFiber_iff.mpr rfl, mem_clusterFiber_iff.mpr (hδ_eq i j hij)⟩,
      ?_⟩
    rw [coherentPartitionObjective_def]
    have hcond1 : ∀ k : Fin r,
        coherentPairCondProb p P (clusterFiber γ k) (clusterFiber δ k) = 1 := fun k ↦ by
      rw [coherentPairCondProb_def, Finset.sum_comm]
      have hcol1 : ∀ j ∈ clusterFiber γ k, ∑ i ∈ clusterFiber δ k, P i j * p j = p j :=
        fun j hj ↦ by
          rw [← Finset.sum_mul]
          have hsumP : ∑ i ∈ clusterFiber δ k, P i j = 1 := by
            rw [← hP.col_sum j]
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
            by_contra hne
            have hpos : 0 < P i j := lt_of_le_of_ne (hP.nonneg i j) (Ne.symm hne)
            exact hi (mem_clusterFiber_iff.mpr
              ((hδ_eq i j hpos).trans (mem_clusterFiber_iff.mp hj)))
          rw [hsumP, one_mul]
      have hp_sum_pos : 0 < ∑ j ∈ clusterFiber γ k, p j :=
        Finset.sum_pos (fun j _ ↦ hp.pos j)
          ((clusterFiber_nonempty_iff_mem_activeLatentStates γ k).mpr
            (mem_activeLatentStates_iff.mpr (hγ_surj k)))
      rw [Finset.sum_congr rfl hcol1, div_self (ne_of_gt hp_sum_pos)]
    simp [hcond1]
  · rintro ⟨E, F, hE, hF, hblock, -⟩
    rcases isNontrivialPartition_iff.mp hE with ⟨hE_ne, hE_disj, -⟩
    rcases isNontrivialPartition_iff.mp hF with ⟨-, hF_disj, -⟩
    have hcE_pos : ∀ k : Fin r, 0 < ∑ j ∈ E k, p j := fun k ↦
      Finset.sum_pos (fun j _ ↦ hp.pos j) (hE_ne k)
    have hP_zero : ∀ k : Fin r, ∀ i j, (j ∈ E k ∧ i ∉ F k) ∨ (j ∉ E k ∧ i ∈ F k) →
        P i j = 0 := fun k i j hcase ↦ by
      by_contra hne
      have hpos : 0 < P i j := lt_of_le_of_ne (hP.nonneg i j) (Ne.symm hne)
      obtain ⟨k', hj', hi'⟩ := hblock i j hpos
      rcases hcase with ⟨hj, hi⟩ | ⟨hj, hi⟩
      · have hk : k = k' := by_contra fun hkk' ↦
          Finset.disjoint_left.mp (hE_disj hkk') hj hj'
        exact hi (hk ▸ hi')
      · have hk : k = k' := by_contra fun hkk' ↦
          Finset.disjoint_left.mp (hF_disj hkk') hi hi'
        exact hj (hk ▸ hj')
    have hqF_eq : ∀ k : Fin r, ∑ i ∈ F k, q i = ∑ j ∈ E k, p j := fun k ↦ by
      have hqi : ∀ i ∈ F k, q i = ∑ j ∈ E k, P i j * p j := fun i hi ↦ by
        change ∑ j : n, P i j * p j = ∑ j ∈ E k, P i j * p j
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        rw [hP_zero k i j (Or.inr ⟨hj, hi⟩), zero_mul]
      rw [Finset.sum_congr rfl hqi, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_mul]
      have hsumP : ∑ i ∈ F k, P i j = 1 := by
        rw [← hP.col_sum j]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
          hP_zero k i j (Or.inl ⟨hj, hi⟩)
      rw [hsumP, one_mul]
    let e : Fin r → EuclideanSpace ℝ n := fun k ↦
      WithLp.toLp 2 fun j ↦ (√(∑ l ∈ E k, p l))⁻¹ * √(p j) * indicatorVec (E k) j
    let f : Fin r → EuclideanSpace ℝ m := fun k ↦
      WithLp.toLp 2 fun i ↦ (√(∑ l ∈ F k, q l))⁻¹ * √(q i) * indicatorVec (F k) i
    have he : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]
      intro k₁ k₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceIte, dotProduct]
        have hsum : ∑ j : n,
            ((√(∑ l ∈ E k₁, p l))⁻¹ * √(p j) * indicatorVec (E k₁) j) *
              ((√(∑ l ∈ E k₁, p l))⁻¹ * √(p j) * indicatorVec (E k₁) j) =
            (∑ l ∈ E k₁, p l)⁻¹ * ∑ j ∈ E k₁, p j := by
          trans ∑ j : n, if j ∈ E k₁ then (∑ l ∈ E k₁, p l)⁻¹ * p j else 0
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ E k₁
            · simp only [indicatorVec_apply, hj, ↓reduceIte, mul_one]
              calc
                (√(∑ l ∈ E k₁, p l))⁻¹ * √(p j) * ((√(∑ l ∈ E k₁, p l))⁻¹ * √(p j)) =
                    ((√(∑ l ∈ E k₁, p l))⁻¹ * (√(∑ l ∈ E k₁, p l))⁻¹) *
                      (√(p j) * √(p j)) := by ring
                _ = (∑ l ∈ E k₁, p l)⁻¹ * p j := by
                  rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hcE_pos k₁)),
                    Real.mul_self_sqrt (hp.nonneg j)]
            · simp [hj]
          · rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        exact hsum.trans (inv_mul_cancel₀ (ne_of_gt (hcE_pos k₁)))
      · simp only [hk, ↓reduceIte, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj1 : j ∈ E k₁
        · have hj2 : j ∉ E k₂ := Finset.disjoint_left.mp (hE_disj hk) hj1
          simp [e, hj2]
        · simp [e, hj1]
    have hf : Orthonormal ℝ f := by
      rw [orthonormal_iff_ite]
      intro k₁ k₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceIte, dotProduct]
        have hcF_pos : 0 < ∑ l ∈ F k₁, q l := by rw [hqF_eq]; exact hcE_pos k₁
        have hsum : ∑ i : m,
            ((√(∑ l ∈ F k₁, q l))⁻¹ * √(q i) * indicatorVec (F k₁) i) *
              ((√(∑ l ∈ F k₁, q l))⁻¹ * √(q i) * indicatorVec (F k₁) i) =
            (∑ l ∈ F k₁, q l)⁻¹ * ∑ i ∈ F k₁, q i := by
          trans ∑ i : m, if i ∈ F k₁ then (∑ l ∈ F k₁, q l)⁻¹ * q i else 0
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ F k₁
            · simp only [indicatorVec_apply, hi, ↓reduceIte, mul_one]
              calc
                (√(∑ l ∈ F k₁, q l))⁻¹ * √(q i) * ((√(∑ l ∈ F k₁, q l))⁻¹ * √(q i)) =
                    ((√(∑ l ∈ F k₁, q l))⁻¹ * (√(∑ l ∈ F k₁, q l))⁻¹) *
                      (√(q i) * √(q i)) := by ring
                _ = (∑ l ∈ F k₁, q l)⁻¹ * q i := by
                  rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hcF_pos),
                    Real.mul_self_sqrt (le_of_lt (hq i))]
            · simp [hi]
          · rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        exact hsum.trans (inv_mul_cancel₀ (ne_of_gt hcF_pos))
      · simp only [hk, ↓reduceIte, dotProduct]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi1 : i ∈ F k₁
        · have hi2 : i ∉ F k₂ := Finset.disjoint_left.mp (hF_disj hk) hi1
          simp [f, hi2]
        · simp [f, hi1]
    have hMe : ∀ k : Fin r, (Matrix.toEuclideanLin M) (e k) = f k := fun k ↦ by
      ext i
      change (M.mulVec (e k).ofLp) i = (f k).ofLp i
      simp only [Matrix.mulVec, dotProduct, M, rescaledTransitionMatrix_apply, e, f,
        indicatorVec_apply]
      by_cases hi : i ∈ F k
      · simp only [hi, ↓reduceIte, mul_one, hqF_eq k]
        have hqi : q i = ∑ j ∈ E k, P i j * p j := by
          change ∑ j : n, P i j * p j = ∑ j ∈ E k, P i j * p j
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          rw [hP_zero k i j (Or.inr ⟨hj, hi⟩), zero_mul]
        have hsum : ∑ j : n,
            (√(q i))⁻¹ * P i j * √(p j) *
              ((√(∑ l ∈ E k, p l))⁻¹ * √(p j) * if j ∈ E k then 1 else 0) =
            (√(∑ l ∈ E k, p l))⁻¹ * (√(q i))⁻¹ * q i := by
          rw [show (√(∑ l ∈ E k, p l))⁻¹ * (√(q i))⁻¹ * q i =
              (√(∑ l ∈ E k, p l))⁻¹ * (√(q i))⁻¹ * ∑ j ∈ E k, P i j * p j by rw [hqi],
            Finset.mul_sum]
          trans ∑ j : n, if j ∈ E k then
              (√(∑ l ∈ E k, p l))⁻¹ * (√(q i))⁻¹ * (P i j * p j) else 0
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ E k
            · simp only [hj, ↓reduceIte, mul_one]
              calc
                (√(q i))⁻¹ * P i j * √(p j) * ((√(∑ l ∈ E k, p l))⁻¹ * √(p j)) =
                    (√(∑ l ∈ E k, p l))⁻¹ * (√(q i))⁻¹ * (P i j * (√(p j) * √(p j))) := by ring
                _ = (√(∑ l ∈ E k, p l))⁻¹ * (√(q i))⁻¹ * (P i j * p j) := by
                  rw [Real.mul_self_sqrt (hp.nonneg j)]
            · simp [hj]
          · rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsum]
        have hsqrtq : √(q i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hq i))
        have hq_sq : q i = √(q i) * √(q i) := (Real.mul_self_sqrt (le_of_lt (hq i))).symm
        calc
          (√(∑ l ∈ E k, p l))⁻¹ * (√(q i))⁻¹ * q i =
              (√(∑ l ∈ E k, p l))⁻¹ * (√(q i))⁻¹ * (√(q i) * √(q i)) := by
            congr 1
          _ = (√(∑ l ∈ E k, p l))⁻¹ * ((√(q i))⁻¹ * √(q i)) * √(q i) := by ring
          _ = (√(∑ l ∈ E k, p l))⁻¹ * √(q i) := by
            rw [inv_mul_cancel₀ hsqrtq, mul_one]
      · simp only [hi, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j ∈ E k
        · simp [hj, hP_zero k i j (Or.inl ⟨hj, hi⟩)]
        · simp [hj]
    refine le_antisymm (degreeOfCoherence_le r hP hp.nonneg hq) ?_
    have hky := sum_inner_toEuclideanLin_orthonormal_le M hf he
    have hinner : ∑ k : Fin r, ⟪f k, (Matrix.toEuclideanLin M) (e k)⟫_ℝ = r := by
      have h1 : ∀ k : Fin r, ⟪f k, (Matrix.toEuclideanLin M) (e k)⟫_ℝ = 1 := fun k ↦ by
        rw [hMe k, real_inner_self_eq_norm_sq, hf.1 k, one_pow]
      simp [h1]
    rwa [hinner, ← degreeOfCoherence_def] at hky

end ContractionAndCompleteCoherence

/-! ### 4. Source erratum counterexample for the unsquared orthonormal sum -/

section ErratumCounterexample

/-- Concrete $2 \times 2$ positive count matrix
$N = \begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}$ demonstrating that the unsquared single-family
orthonormal sum $\sum_{k < r} \|\widetilde{P} e_k\|_2$ can strictly exceed
$\sum_{k < r} \sigma_k(\widetilde{P})$. -/
def erratumCountMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 else 1

/-- `erratumCountMatrix` has nonnegative entries and strictly positive row and column counts. -/
theorem isPosCountMatrix_erratumCountMatrix : IsPosCountMatrix erratumCountMatrix := by
  rw [isPosCountMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [erratumCountMatrix]
  · fin_cases i <;> norm_num [rowCount_def, Fin.sum_univ_two, erratumCountMatrix]
  · fin_cases j <;> norm_num [colCount_def, Fin.sum_univ_two, erratumCountMatrix]

/-- The rescaled transition matrix $\widetilde{P}$ associated to `erratumCountMatrix` has diagonal
entries $3/4$ and off-diagonal entries $1/4$. -/
theorem rescaledTransitionMatrix_erratumCountMatrix :
    rescaledTransitionMatrix (empInputDist erratumCountMatrix)
      (empOutputDist erratumCountMatrix) (empTransitionMatrix erratumCountMatrix) =
      Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else 1 / 4 := by
  have hp : ∀ j : Fin 2, empInputDist erratumCountMatrix j = 1 / 2 := fun j ↦ by
    fin_cases j <;>
      norm_num [empInputDist_apply, colCount_def, sampleSize_def, Fin.sum_univ_two,
        erratumCountMatrix]
  have hq : ∀ i : Fin 2, empOutputDist erratumCountMatrix i = 1 / 2 := fun i ↦ by
    fin_cases i <;>
      norm_num [empOutputDist_apply, rowCount_def, sampleSize_def, Fin.sum_univ_two,
        erratumCountMatrix]
  have hsqrt : √(1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i j
  rw [rescaledTransitionMatrix_apply, hp j, hq i,
    mul_right_comm ((√(1 / 2 : ℝ))⁻¹), mul_comm (√(1 / 2 : ℝ))⁻¹, mul_inv_cancel₀ hsqrt, one_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [empTransitionMatrix_apply, colCount_def, Fin.sum_univ_two, erratumCountMatrix]

/-- For the rescaled transition matrix $M$ of `erratumCountMatrix`, $\sigma_0(M) = 1$ and
$\sigma_1(M) = 1/2$ ($\sum_{k < 2} \sigma_k(M) = 3/2$), whereas the standard orthonormal basis
$e : \mathrm{Fin}\,2 \to \mathbb{R}^2$ gives $\sum_{k : \mathrm{Fin}\,2} \|M e_k\|_2 = \sqrt{10}/2 >
3/2$. -/
theorem counterexample_unsquared_orthonormal_sum_gt_sum_singularValues :
    let N := erratumCountMatrix
    let M := rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N)
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := ⇑(EuclideanSpace.basisFun (Fin 2) ℝ)
    IsPosCountMatrix N ∧
      M = Matrix.of (fun i j ↦ if i = j then (3 / 4 : ℝ) else 1 / 4) ∧
      matrixSingularValues M 0 = 1 ∧
      matrixSingularValues M 1 = 1 / 2 ∧
      M.rank = 2 ∧
      Orthonormal ℝ e ∧
      ∑ k ∈ Finset.range 2, matrixSingularValues M k = 3 / 2 ∧
      ∑ k : Fin 2, ‖(Matrix.toEuclideanLin M) (e k)‖ = √10 / 2 ∧
      ∑ k ∈ Finset.range 2, matrixSingularValues M k <
        ∑ k : Fin 2, ‖(Matrix.toEuclideanLin M) (e k)‖ := by
  dsimp only
  set N := erratumCountMatrix
  set M := rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N)
  set e : Fin 2 → EuclideanSpace ℝ (Fin 2) := ⇑(EuclideanSpace.basisFun (Fin 2) ℝ)
  have hN : IsPosCountMatrix N := isPosCountMatrix_erratumCountMatrix
  have hM : M = Matrix.of (fun i j ↦ if i = j then (3 / 4 : ℝ) else 1 / 4) :=
    rescaledTransitionMatrix_erratumCountMatrix
  have hσ0 : matrixSingularValues M 0 = 1 :=
    matrixSingularValues_rescaledTransitionMatrix_zero hN.isLeftStochastic_empTransitionMatrix
      hN.isPosProbDist_empInputDist.isProbDist hN.empTransitionMatrix_mulVec_empInputDist
      hN.isPosProbDist_empOutputDist.pos
  have hfrob : ‖M‖ ^ 2 = 5 / 4 := by
    rw [hM, frobenius_norm_sq_eq_sum]
    norm_num [Fin.sum_univ_two]
  have hσ1 : matrixSingularValues M 1 = 1 / 2 := by
    have hsum := frobenius_norm_sq_eq_sum_sq_matrixSingularValues M
    rw [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_one, hfrob, hσ0] at hsum
    have hsq : (matrixSingularValues M 1) ^ 2 = (1 / 2 : ℝ) ^ 2 := by linarith
    exact (sq_eq_sq₀ (matrixSingularValues_nonneg M 1) (by norm_num)).mp hsq
  have hrank : M.rank = 2 := by
    have hle : M.rank ≤ 2 := Matrix.rank_le_width M
    have hnot : ¬ M.rank ≤ 1 := by
      rw [← matrixSingularValues_eq_zero_iff_rank_le, hσ1]
      norm_num
    omega
  have he : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have hsum_σ : ∑ k ∈ Finset.range 2, matrixSingularValues M k = 3 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hσ0, hσ1]; norm_num
  have hnorm : ∀ k : Fin 2, ‖(Matrix.toEuclideanLin M) (e k)‖ = √10 / 4 := fun k ↦ by
    have hsq : ‖(Matrix.toEuclideanLin M) (e k)‖ ^ 2 = (√10 / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((Matrix.toEuclideanLin M) (e k)).ofLp 0 = M 0 k := by
        change (M.mulVec (e k).ofLp) 0 = M 0 k
        simp [e, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
      have h1 : ((Matrix.toEuclideanLin M) (e k)).ofLp 1 = M 1 k := by
        change (M.mulVec (e k).ofLp) 1 = M 1 k
        simp [e, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h0, h1, div_pow]
      fin_cases k <;> norm_num [hM]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hsum_e : ∑ k : Fin 2, ‖(Matrix.toEuclideanLin M) (e k)‖ = √10 / 2 := by
    rw [Fin.sum_univ_two, hnorm 0, hnorm 1]; ring
  have hlt : ∑ k ∈ Finset.range 2, matrixSingularValues M k <
      ∑ k : Fin 2, ‖(Matrix.toEuclideanLin M) (e k)‖ := by
    rw [hsum_σ, hsum_e]
    have h9 : (3 : ℝ) < √10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hN, hM, hσ0, hσ1, hrank, he, hsum_σ, hsum_e, hlt⟩

end ErratumCounterexample

end Papers.arxiv_2308_07663
