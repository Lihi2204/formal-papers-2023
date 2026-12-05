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

public import Papers.arxiv_2308_07663.CoherenceSVD

/-!
# Classical SVD Coherence Reduction and Algorithm 1 Optimality

This module completes the formalization of Section 3.2 of `arXiv:2308.07663v1` (*Coherent set
identification via direct low rank maximum likelihood estimation* by Robert M. Polzin, Ilja
Klebanov, Nikolas Nüsken, and Péter Koltai), complementing `CoherenceSVD`, under standard Lean
axioms:

1. **Weighted relaxation attainment (Eqs. (7)–(8))**:
   Cauchy–Schwarz attainment for `densityTransitionMatrix` at the $q$-normalized image vector
   `f = ‖P' e‖_q⁻¹ • (P' e)` (`weightedInner_densityTransitionMatrix_inv_smul_eq`), and weighted
   Ky Fan attainment of `degreeOfCoherence r p P` by pairs of $p$- and $q$-orthonormal families
   (`exists_weightedOrthonormal_sum_weightedInner_eq_degreeOfCoherence`).
2. **Problem 1, Eq. (9), and Algorithm 1 optimality (`classicalReducedMatrix`)**:
   exactness of `truncatedSVD` and `classicalReducedMatrix` at or below matrix rank or dimension
   (`truncatedSVD_eq_self_of_rank_le`, `classicalReducedMatrix_eq_self_of_rank_le`,
   `classicalReducedMatrix_eq_self_of_card_le`), rank characterization
   (`rank_classicalReducedMatrix`, `rank_classicalReducedMatrix_le`,
   `rank_classicalReducedMatrix_eq_of_le`), Eckart–Young–Mirsky optimality of
   `classicalReducedMatrix r p q P` in both Frobenius and spectral norms over all matrices of rank
   at most $r$ (`frobenius_norm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le`,
   `opNorm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le`), and preservation of the
   leading $r$ singular values and degree of coherence
   (`matrixSingularValues_rescaledTransitionMatrix_classicalReducedMatrix`,
   `degreeOfCoherenceWithOutput_classicalReducedMatrix_eq`).
3. **Algorithm 1, step 4 back-transformation sign note**:
   explicit $2 \times 2$ positive count matrix (`alg1ErratumCountMatrix`) showing that the printed
   back-transformation formula $D_q^{-1/2} \widetilde{P}_{\mathrm{red}} D_p^{1/2}$ violates
   left stochasticity, marginal transport $P_{\mathrm{red}} p = q$, and full-rank exact recovery
   $P_{\mathrm{red}} = P$, whereas `classicalReducedMatrix`
   ($D_q^{1/2} \widetilde{P}_{\mathrm{red}} D_p^{-1/2}$) satisfies all three
   (`counterexample_alg1_rescaling_sign`); see `README.md` under `## Formalization Notes`.

## Main declarations

All declarations below reside in `Papers.arxiv_2308_07663`:

- `weightedInner_densityTransitionMatrix_inv_smul_eq`,
  `exists_weightedOrthonormal_sum_weightedInner_eq_degreeOfCoherence`
- `truncatedSVD_eq_self_of_rank_le`, `classicalReducedMatrix_eq_self_of_rank_le`,
  `classicalReducedMatrix_eq_self_of_card_le`, `rank_classicalReducedMatrix`,
  `rank_classicalReducedMatrix_le`, `rank_classicalReducedMatrix_eq_of_le`
- `frobenius_norm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le`,
  `opNorm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le`,
  `matrixSingularValues_rescaledTransitionMatrix_classicalReducedMatrix`,
  `degreeOfCoherenceWithOutput_classicalReducedMatrix_eq`,
  `degreeOfCoherenceWithOutput_classicalReducedMatrix_eq_degreeOfCoherence`
- `alg1ErratumCountMatrix`, `isPosCountMatrix_alg1ErratumCountMatrix`,
  `counterexample_alg1_rescaling_sign`

## Source correspondence

- Equations (7)–(8) (`bibliography.tex`, lines 456–474):
  `weightedInner_densityTransitionMatrix_inv_smul_eq`,
  `exists_weightedOrthonormal_sum_weightedInner_eq_degreeOfCoherence`.
- Equation (9), Problem 1, Algorithm 1 (`bibliography.tex`, lines 476–530):
  `truncatedSVD_eq_self_of_rank_le`, `classicalReducedMatrix_eq_self_of_rank_le`,
  `classicalReducedMatrix_eq_self_of_card_le`, `rank_classicalReducedMatrix`,
  `rank_classicalReducedMatrix_le`, `rank_classicalReducedMatrix_eq_of_le`,
  `frobenius_norm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le`,
  `opNorm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le`,
  `matrixSingularValues_rescaledTransitionMatrix_classicalReducedMatrix`,
  `degreeOfCoherenceWithOutput_classicalReducedMatrix_eq`,
  `degreeOfCoherenceWithOutput_classicalReducedMatrix_eq_degreeOfCoherence`.
- Algorithm 1, step 4 (`bibliography.tex`, line 525):
  `alg1ErratumCountMatrix`, `isPosCountMatrix_alg1ErratumCountMatrix`,
  `counterexample_alg1_rescaling_sign`.
-/

public section

namespace Papers.arxiv_2308_07663

open Function Matrix Real BigOperators
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Weighted relaxation and Ky Fan attainment -/

section RelaxationAttainment

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Cauchy–Schwarz attainment for the weighted coherence relaxation: normalizing `(P' e)` by the
reciprocal of its `q`-weighted norm produces a `q`-unit vector attaining `‖P' e‖_q`. -/
theorem weightedInner_densityTransitionMatrix_inv_smul_eq
    {p : n → ℝ} {q : m → ℝ} (hq : ∀ i, 0 ≤ q i) {P : Matrix m n ℝ} {e : n → ℝ}
    (hpos : 0 < weightedNorm q ((densityTransitionMatrix p q P).mulVec e)) :
    let f := (weightedNorm q ((densityTransitionMatrix p q P).mulVec e))⁻¹ •
      (densityTransitionMatrix p q P).mulVec e
    weightedNorm q f = 1 ∧
      weightedInner q f ((densityTransitionMatrix p q P).mulVec e) =
        weightedNorm q ((densityTransitionMatrix p q P).mulVec e) :=
  ⟨weightedNorm_inv_smul_eq_one hpos, weightedInner_inv_smul_self hq hpos⟩

/-- Weighted Ky Fan attainment: for `r ≤ |m|`, `r ≤ |n|`, strictly positive `p, q`, and
`P.mulVec p = q`, there exist `p`- and `q`-orthonormal families `(e_k)` and `(f_k)` attaining
`degreeOfCoherence r p P`. -/
theorem exists_weightedOrthonormal_sum_weightedInner_eq_degreeOfCoherence
    {r : ℕ} {p : n → ℝ} {q : m → ℝ} {P : Matrix m n ℝ}
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n)
    (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i) (hq_eq : P.mulVec p = q) :
    ∃ (e : Fin r → n → ℝ) (f : Fin r → m → ℝ),
      IsWeightedOrthonormal p e ∧ IsWeightedOrthonormal q f ∧
        ∑ k : Fin r, weightedInner q (f k) ((densityTransitionMatrix p q P).mulVec (e k)) =
          degreeOfCoherence r p P := by
  obtain ⟨f', e', hf', he', hsum⟩ :=
    exists_orthonormal_sum_inner_toEuclideanLin_eq (rescaledTransitionMatrix p q P) hrm hrn
  let e : Fin r → n → ℝ := fun k ↦ (diagInvSqrt p).mulVec (e' k).ofLp
  let f : Fin r → m → ℝ := fun k ↦ (diagInvSqrt q).mulVec (f' k).ofLp
  have he : IsWeightedOrthonormal p e := (isWeightedOrthonormal_diagInvSqrt_iff hp e').mpr he'
  have hf : IsWeightedOrthonormal q f := (isWeightedOrthonormal_diagInvSqrt_iff hq f').mpr hf'
  have hmat : diagSqrt q * densityTransitionMatrix p q P * diagInvSqrt p =
      rescaledTransitionMatrix p q P :=
    (rescaledTransitionMatrix_eq_diagSqrt_mul_densityTransitionMatrix_mul_diagInvSqrt
      hp hq P).symm
  have hterm : ∀ k : Fin r,
      weightedInner q (f k) ((densityTransitionMatrix p q P).mulVec (e k)) =
        ⟪f' k, (Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) (e' k)⟫_ℝ := fun k ↦ by
    rw [weightedInner_eq_inner_toLp_diagSqrt (fun i ↦ le_of_lt (hq i))]
    have hf_k : WithLp.toLp 2 ((diagSqrt q).mulVec (f k)) = f' k := by
      ext i
      change ((diagSqrt q).mulVec ((diagInvSqrt q).mulVec (f' k).ofLp)) i = (f' k).ofLp i
      rw [Matrix.mulVec_mulVec, diagSqrt_mul_diagInvSqrt hq, Matrix.one_mulVec]
    have hPe_k : WithLp.toLp 2 ((diagSqrt q).mulVec
        ((densityTransitionMatrix p q P).mulVec (e k))) =
        (Matrix.toEuclideanLin (rescaledTransitionMatrix p q P)) (e' k) := by
      ext i
      change ((diagSqrt q).mulVec
          ((densityTransitionMatrix p q P).mulVec ((diagInvSqrt p).mulVec (e' k).ofLp))) i =
        ((rescaledTransitionMatrix p q P).mulVec (e' k).ofLp) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]
    rw [hf_k, hPe_k]
  refine ⟨e, f, he, hf, ?_⟩
  simp_rw [hterm]
  rw [hsum, degreeOfCoherence_def, hq_eq]

end RelaxationAttainment

/-! ### 2. Rank, optimality, and spectral preservation of `classicalReducedMatrix` -/

section ClassicalOptimality

section TruncatedSVD

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- If `M.rank ≤ r`, then the `r`-truncated SVD of `M` recovers `M` exactly. -/
theorem truncatedSVD_eq_self_of_rank_le (M : Matrix m n ℝ) {r : ℕ} (hr : M.rank ≤ r) :
    truncatedSVD r M = M := by
  have hsq : ‖M - truncatedSVD r M‖ ^ 2 = 0 := by
    rw [frobenius_norm_sub_truncatedSVD_sq]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjr : M.rank ≤ j := hr.trans (Finset.mem_Ico.mp hj).1
    rw [(matrixSingularValues_eq_zero_iff_rank_le M).mpr hjr, zero_pow two_ne_zero]
  have hnorm : ‖M - truncatedSVD r M‖ = 0 := sq_eq_zero_iff.mp hsq
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

end TruncatedSVD

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem rank_diagSqrt_mul_mul_diagInvSqrt
    {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i) (A : Matrix m n ℝ) :
    (diagSqrt q * A * diagInvSqrt p).rank = A.rank := by
  refine le_antisymm ?_ ?_
  · exact (Matrix.rank_mul_le_left (diagSqrt q * A) (diagInvSqrt p)).trans
      (Matrix.rank_mul_le_right (diagSqrt q) A)
  · have hA : A = diagInvSqrt q * (diagSqrt q * A * diagInvSqrt p) * diagSqrt p := by
      calc
        A = (1 : Matrix m m ℝ) * A * (1 : Matrix n n ℝ) := by
          rw [Matrix.one_mul, Matrix.mul_one]
        _ = (diagInvSqrt q * diagSqrt q) * A * (diagInvSqrt p * diagSqrt p) := by
          rw [diagInvSqrt_mul_diagSqrt hq, diagInvSqrt_mul_diagSqrt hp]
        _ = diagInvSqrt q * (diagSqrt q * A * diagInvSqrt p) * diagSqrt p := by
          simp only [Matrix.mul_assoc]
    conv_lhs => rw [hA]
    exact (Matrix.rank_mul_le_left (diagInvSqrt q * (diagSqrt q * A * diagInvSqrt p))
        (diagSqrt p)).trans
      (Matrix.rank_mul_le_right (diagInvSqrt q) (diagSqrt q * A * diagInvSqrt p))

private theorem rank_rescaledTransitionMatrix_le
    (p : n → ℝ) (q : m → ℝ) (B : Matrix m n ℝ) :
    (rescaledTransitionMatrix p q B).rank ≤ B.rank := by
  rw [rescaledTransitionMatrix_def]
  exact (Matrix.rank_mul_le_left (diagInvSqrt q * B) (diagSqrt p)).trans
    (Matrix.rank_mul_le_right (diagInvSqrt q) B)

/-- When `p, q > 0` and `(rescaledTransitionMatrix p q P).rank ≤ r`, `classicalReducedMatrix`
recovers `P` exactly. -/
theorem classicalReducedMatrix_eq_self_of_rank_le
    {r : ℕ} {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    {P : Matrix m n ℝ} (hr : (rescaledTransitionMatrix p q P).rank ≤ r) :
    classicalReducedMatrix r p q P = P := by
  rw [classicalReducedMatrix_def, truncatedSVD_eq_self_of_rank_le _ hr,
    rescaledTransitionMatrix_def]
  calc
    diagSqrt q * (diagInvSqrt q * P * diagSqrt p) * diagInvSqrt p =
        (diagSqrt q * diagInvSqrt q) * P * (diagSqrt p * diagInvSqrt p) := by
      simp only [Matrix.mul_assoc]
    _ = P := by
      rw [diagSqrt_mul_diagInvSqrt hq, diagSqrt_mul_diagInvSqrt hp,
        Matrix.one_mul, Matrix.mul_one]

/-- When `p, q > 0` and either `Fintype.card m ≤ r` or `Fintype.card n ≤ r`,
`classicalReducedMatrix` recovers `P` exactly. -/
theorem classicalReducedMatrix_eq_self_of_card_le
    {r : ℕ} {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    (P : Matrix m n ℝ) (hcard : Fintype.card m ≤ r ∨ Fintype.card n ≤ r) :
    classicalReducedMatrix r p q P = P := by
  refine classicalReducedMatrix_eq_self_of_rank_le hp hq ?_
  rcases hcard with hm | hn
  · exact (Matrix.rank_le_card_height (rescaledTransitionMatrix p q P)).trans hm
  · exact (Matrix.rank_le_card_width (rescaledTransitionMatrix p q P)).trans hn

/-- For strictly positive `p, q`, the rank of `classicalReducedMatrix r p q P` equals
`min r (rescaledTransitionMatrix p q P).rank`. -/
theorem rank_classicalReducedMatrix
    (r : ℕ) {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    (P : Matrix m n ℝ) :
    (classicalReducedMatrix r p q P).rank = min r (rescaledTransitionMatrix p q P).rank := by
  rw [classicalReducedMatrix_def, rank_diagSqrt_mul_mul_diagInvSqrt hp hq, rank_truncatedSVD]

/-- The rank of `classicalReducedMatrix r p q P` is at most `r`. -/
theorem rank_classicalReducedMatrix_le
    (r : ℕ) (p : n → ℝ) (q : m → ℝ) (P : Matrix m n ℝ) :
    (classicalReducedMatrix r p q P).rank ≤ r := by
  rw [classicalReducedMatrix_def]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (rank_truncatedSVD_le r _))

/-- When `p, q > 0` and `r ≤ (rescaledTransitionMatrix p q P).rank`, `classicalReducedMatrix` has
exact rank `r`. -/
theorem rank_classicalReducedMatrix_eq_of_le
    {r : ℕ} {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    {P : Matrix m n ℝ} (hr : r ≤ (rescaledTransitionMatrix p q P).rank) :
    (classicalReducedMatrix r p q P).rank = r := by
  rw [rank_classicalReducedMatrix r hp hq P, min_eq_left hr]

/-- Frobenius-norm Eckart–Young optimality of `classicalReducedMatrix r p q P`: among all matrices
`B` of rank at most `r`, `rescaledTransitionMatrix p q (classicalReducedMatrix r p q P)` minimizes
the Frobenius distance to `rescaledTransitionMatrix p q P`. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le
    {r : ℕ} {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    (P : Matrix m n ℝ) {B : Matrix m n ℝ} (hB : B.rank ≤ r) :
    ‖rescaledTransitionMatrix p q P -
        rescaledTransitionMatrix p q (classicalReducedMatrix r p q P)‖ ≤
      ‖rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q B‖ := by
  rw [rescaledTransitionMatrix_classicalReducedMatrix r hp hq P]
  exact eckart_young_frobenius (rescaledTransitionMatrix p q P)
    ((rank_rescaledTransitionMatrix_le p q B).trans hB)

/-- Spectral-norm Eckart–Young optimality of `classicalReducedMatrix r p q P`: among all matrices
`B` of rank at most `r`, `rescaledTransitionMatrix p q (classicalReducedMatrix r p q P)` minimizes
the Euclidean operator-norm distance to `rescaledTransitionMatrix p q P`. -/
theorem opNorm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le
    {r : ℕ} {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    (P : Matrix m n ℝ) {B : Matrix m n ℝ} (hB : B.rank ≤ r) :
    ‖(Matrix.toEuclideanLin (rescaledTransitionMatrix p q P -
        rescaledTransitionMatrix p q (classicalReducedMatrix r p q P))).toContinuousLinearMap‖ ≤
      ‖(Matrix.toEuclideanLin (rescaledTransitionMatrix p q P -
        rescaledTransitionMatrix p q B)).toContinuousLinearMap‖ := by
  rw [rescaledTransitionMatrix_classicalReducedMatrix r hp hq P]
  exact eckart_young_spectral (rescaledTransitionMatrix p q P)
    ((rank_rescaledTransitionMatrix_le p q B).trans hB)

/-- Singular values of `rescaledTransitionMatrix p q (classicalReducedMatrix r p q P)`: the
leading `r` singular values match those of `rescaledTransitionMatrix p q P`, and the rest
vanish. -/
theorem matrixSingularValues_rescaledTransitionMatrix_classicalReducedMatrix
    (r : ℕ) {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    (P : Matrix m n ℝ) (k : ℕ) :
    matrixSingularValues (rescaledTransitionMatrix p q (classicalReducedMatrix r p q P)) k =
      if k < r then matrixSingularValues (rescaledTransitionMatrix p q P) k else 0 := by
  rw [rescaledTransitionMatrix_classicalReducedMatrix r hp hq P,
    matrixSingularValues_truncatedSVD]

/-- For `k ≤ r` and `p, q > 0`, `classicalReducedMatrix r p q P` preserves
`degreeOfCoherenceWithOutput k p q`. -/
theorem degreeOfCoherenceWithOutput_classicalReducedMatrix_eq
    {k r : ℕ} (hk : k ≤ r) {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    (P : Matrix m n ℝ) :
    degreeOfCoherenceWithOutput k p q (classicalReducedMatrix r p q P) =
      degreeOfCoherenceWithOutput k p q P := by
  rw [degreeOfCoherenceWithOutput_def, degreeOfCoherenceWithOutput_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [matrixSingularValues_rescaledTransitionMatrix_classicalReducedMatrix r hp hq P i]
  simp only [(Finset.mem_range.mp hi).trans_le hk, ↓reduceIte]

/-- For `k ≤ r`, `p, q > 0`, and `P.mulVec p = q`, `degreeOfCoherenceWithOutput k p q` evaluated
at `classicalReducedMatrix r p q P` equals `degreeOfCoherence k p P`. -/
theorem degreeOfCoherenceWithOutput_classicalReducedMatrix_eq_degreeOfCoherence
    {k r : ℕ} (hk : k ≤ r) {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i)
    {P : Matrix m n ℝ} (hq_eq : P.mulVec p = q) :
    degreeOfCoherenceWithOutput k p q (classicalReducedMatrix r p q P) =
      degreeOfCoherence k p P := by
  rw [degreeOfCoherenceWithOutput_classicalReducedMatrix_eq hk hp hq P,
    degreeOfCoherenceWithOutput_eq_degreeOfCoherence k hq_eq]

end ClassicalOptimality

/-! ### 3. Counterexample to the printed back-transformation sign -/

section RescalingSignErratum

/-- Concrete positive-marginal `2 × 2` count matrix witnessing the back-transformation sign error
in the printed reduced matrix formula. -/
def alg1ErratumCountMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 2, 4]

theorem alg1ErratumCountMatrix_def :
    alg1ErratumCountMatrix = !![1, 1; 2, 4] := by
  unfold alg1ErratumCountMatrix; rfl

/-- `alg1ErratumCountMatrix` has nonnegative entries and strictly positive row and column
counts. -/
theorem isPosCountMatrix_alg1ErratumCountMatrix : IsPosCountMatrix alg1ErratumCountMatrix := by
  rw [isPosCountMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [alg1ErratumCountMatrix_def]
  · fin_cases i <;> norm_num [rowCount_def, Fin.sum_univ_two, alg1ErratumCountMatrix_def]
  · fin_cases j <;> norm_num [colCount_def, Fin.sum_univ_two, alg1ErratumCountMatrix_def]

/-- Counterexample showing that for the positive count matrix `alg1ErratumCountMatrix` at full
rank `r = 2`, the printed back-transformation `D_q⁻¹/² * P̃_red * D_p¹/²` equals
`densityTransitionMatrix p q P`, has column-0 sum `5 / 6 ≠ 1` (not left stochastic), fails
`P_red * p = q` (`(1 / 2) ≠ (1 / 4)` at index `0`), and differs from `P`, whereas
`classicalReducedMatrix 2 p q P` recovers `P` and preserves left stochasticity and
`P * p = q`. -/
theorem counterexample_alg1_rescaling_sign :
    let N := alg1ErratumCountMatrix
    let p := empInputDist N
    let q := empOutputDist N
    let P := empTransitionMatrix N
    let P_red_good := classicalReducedMatrix 2 p q P
    let P_red_printed := diagInvSqrt q * truncatedSVD 2 (rescaledTransitionMatrix p q P) *
      diagSqrt p
    IsPosCountMatrix N ∧
      P_red_good = P ∧
      IsLeftStochastic P_red_good ∧
      P_red_good.mulVec p = q ∧
      P_red_printed = densityTransitionMatrix p q P ∧
      (∑ i : Fin 2, P_red_printed i 0 = 5 / 6) ∧
      ¬ IsLeftStochastic P_red_printed ∧
      (P_red_printed.mulVec p) 0 = 1 / 2 ∧
      q 0 = 1 / 4 ∧
      P_red_printed ≠ P := by
  dsimp only
  set N := alg1ErratumCountMatrix
  set p := empInputDist N
  set q := empOutputDist N
  set P := empTransitionMatrix N
  set P_red_good := classicalReducedMatrix 2 p q P
  set P_red_printed := diagInvSqrt q * truncatedSVD 2 (rescaledTransitionMatrix p q P) *
    diagSqrt p
  have hN : IsPosCountMatrix N := isPosCountMatrix_alg1ErratumCountMatrix
  have hp_pos : ∀ j, 0 < p j := hN.isPosProbDist_empInputDist.pos
  have hq_pos : ∀ i, 0 < q i := hN.isPosProbDist_empOutputDist.pos
  have hgood : P_red_good = P :=
    classicalReducedMatrix_eq_self_of_card_le hp_pos hq_pos P (Or.inl (by simp))
  have hgood_stoch : IsLeftStochastic P_red_good :=
    hgood ▸ hN.isLeftStochastic_empTransitionMatrix
  have hgood_mul : P_red_good.mulVec p = q :=
    hgood ▸ hN.empTransitionMatrix_mulVec_empInputDist
  have htrunc : truncatedSVD 2 (rescaledTransitionMatrix p q P) =
      rescaledTransitionMatrix p q P :=
    truncatedSVD_eq_self_of_rank_le _ (Matrix.rank_le_width _)
  have hq_inv : diagInvSqrt q * diagInvSqrt q = diagInv q := by
    rw [diagInvSqrt_def, diagInv_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [vecInvSqrt_apply, vecInv_apply, ← mul_inv, Real.mul_self_sqrt (le_of_lt (hq_pos i))]
  have hprinted : P_red_printed = densityTransitionMatrix p q P := by
    change diagInvSqrt q * truncatedSVD 2 (rescaledTransitionMatrix p q P) * diagSqrt p = _
    rw [htrunc, rescaledTransitionMatrix_def, densityTransitionMatrix_def]
    calc
      diagInvSqrt q * (diagInvSqrt q * P * diagSqrt p) * diagSqrt p =
          (diagInvSqrt q * diagInvSqrt q) * P * (diagSqrt p * diagSqrt p) := by
        simp only [Matrix.mul_assoc]
      _ = diagInv q * P * Matrix.diagonal p := by
        rw [hq_inv, diagSqrt_mul_diagSqrt fun j ↦ le_of_lt (hp_pos j)]
  have hp0 : p 0 = 3 / 8 := by
    norm_num [p, N, empInputDist_apply, colCount_def, sampleSize_def, Fin.sum_univ_two,
      alg1ErratumCountMatrix_def]
  have hp1 : p 1 = 5 / 8 := by
    norm_num [p, N, empInputDist_apply, colCount_def, sampleSize_def, Fin.sum_univ_two,
      alg1ErratumCountMatrix_def]
  have hq0 : q 0 = 1 / 4 := by
    norm_num [q, N, empOutputDist_apply, rowCount_def, sampleSize_def, Fin.sum_univ_two,
      alg1ErratumCountMatrix_def]
  have hq1 : q 1 = 3 / 4 := by
    norm_num [q, N, empOutputDist_apply, rowCount_def, sampleSize_def, Fin.sum_univ_two,
      alg1ErratumCountMatrix_def]
  have hP00 : P 0 0 = 1 / 3 := by
    norm_num [P, N, empTransitionMatrix_apply, colCount_def, Fin.sum_univ_two,
      alg1ErratumCountMatrix_def]
  have hP10 : P 1 0 = 2 / 3 := by
    norm_num [P, N, empTransitionMatrix_apply, colCount_def, Fin.sum_univ_two,
      alg1ErratumCountMatrix_def]
  have hP01 : P 0 1 = 1 / 5 := by
    norm_num [P, N, empTransitionMatrix_apply, colCount_def, Fin.sum_univ_two,
      alg1ErratumCountMatrix_def]
  have hcol0 : ∑ i : Fin 2, P_red_printed i 0 = 5 / 6 := by
    rw [hprinted, Fin.sum_univ_two, densityTransitionMatrix_apply, densityTransitionMatrix_apply,
      hq0, hq1, hP00, hP10, hp0]
    norm_num
  have hnot_stoch : ¬ IsLeftStochastic P_red_printed := by
    intro hstoch
    linarith [hstoch.col_sum 0]
  have hmul0 : (P_red_printed.mulVec p) 0 = 1 / 2 := by
    rw [hprinted]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, densityTransitionMatrix_apply]
    rw [hq0, hP00, hP01, hp0, hp1]
    norm_num
  have hne : P_red_printed ≠ P := by
    intro heq
    exact hnot_stoch (heq ▸ hN.isLeftStochastic_empTransitionMatrix)
  exact ⟨hN, hgood, hgood_stoch, hgood_mul, hprinted, hcol0, hnot_stoch, hmul0, hq0, hne⟩

end RescalingSignErratum

end Papers.arxiv_2308_07663
