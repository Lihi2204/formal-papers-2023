module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Piccini, Elias August, Sigurdur
   Hafstein, Stefania Andersen, "Sufficient Stability Conditions for a Class of Switched Systems
   with Multiple Steady States", arXiv:2306.09757 (v1), https://arxiv.org/abs/2306.09757, DOI:
   https://doi.org/10.1109/LCSYS.2023.3288735. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Papers.arxiv_2306_09757.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Appendix: Sum of Squares Decomposition, Gram Matrices, and SDP Trace Constraints

This module formalizes the Appendix (*Sum of Squares Decomposition*) of `arXiv:2306.09757v1`
(*Sufficient Stability Conditions for a Class of Switched Systems with Multiple Steady States*),
building directly on `PaperLib.Optimization.SumOfSquares.GramMatrix` and the polynomial
evaluation interface in `Papers.arxiv_2306_09757.Defs`:

1. **Gram-matrix evaluation and nonnegativity**:
   `polyEval_gramPoly_eq_dotProduct` bridges `polyEval (gramPoly R) x` with the quadratic form
   $\chi(x)^\mathrm{T} R \chi(x)$, and `polyEval_gramPoly_nonneg_of_posSemidef` establishes
   pointwise nonnegativity for every positive semidefinite Gram matrix $R \succeq 0$.
2. **Gram-matrix characterization of SOS polynomials**:
   `isBoundedDegreeSOS_iff_exists_posSemidef_gramPoly` and
   `isSumSq_iff_exists_degree_posSemidef_gramPoly` characterize bounded-degree and arbitrary-degree
   SOS polynomials via the existence of a positive semidefinite Gram matrix $R \succeq 0$.
3. **Monomial basis dimension**:
   `card_monomialBasis_eq_choose` proves that the monomial vector $\chi$ of degree at most $d$ in
   $n$ variables has length $\ell = \binom{n + d}{d}$, and `monomialVec_zero_index` confirms that
   the constant monomial $x^0 = 1$ is included.
4. **Semidefinite programming (SDP) trace-constraint characterization**:
   `sdpConstraintMatrix` constructs the symmetric coefficient-matching matrices $A_\alpha$ as
   truncated moment matrices of the coordinate functionals `MvPolynomial.lcoeff ℝ α`.
   `coeff_gramPoly_eq_trace_mul` establishes $\mathrm{coeff}_\alpha(\mathrm{gramPoly}\ R) =
   \mathrm{tr}(A_\alpha R)$, leading to the finite-dimensional SDP feasibility characterizations
   `gramPoly_eq_iff_forall_trace_eq`, `gramPoly_eq_iff_forall_trace_eq_of_totalDegree_le`,
   `isBoundedDegreeSOS_iff_exists_sdp_feasible`, and
   `isBoundedDegreeSOS_iff_exists_symm_sdp_feasible`.
5. **Non-uniqueness of the Gram matrix**:
   `exists_ne_posSemidef_gramPoly_eq` exhibits two distinct positive semidefinite Gram matrices
   $R_1 \neq R_2$ in $n = 2$ variables of degree $d = 2$ representing the same quartic SOS
   polynomial $(x_1^2 + x_2^2)^2$.

## Main declarations

- `Papers.arxiv_2306_09757.polyEval_gramPoly_eq_dotProduct`
- `Papers.arxiv_2306_09757.polyEval_gramPoly_nonneg_of_posSemidef`
- `Papers.arxiv_2306_09757.isBoundedDegreeSOS_iff_exists_posSemidef_gramPoly`
- `Papers.arxiv_2306_09757.isSumSq_iff_exists_degree_posSemidef_gramPoly`
- `Papers.arxiv_2306_09757.card_monomialBasis_eq_choose`
- `Papers.arxiv_2306_09757.monomialVec_zero_index`
- `Papers.arxiv_2306_09757.sdpConstraintMatrix`
- `Papers.arxiv_2306_09757.sdpConstraintMatrix_isSymm`
- `Papers.arxiv_2306_09757.coeff_gramPoly_eq_trace_mul`
- `Papers.arxiv_2306_09757.gramPoly_eq_iff_forall_trace_eq`
- `Papers.arxiv_2306_09757.gramPoly_eq_iff_forall_trace_eq_of_totalDegree_le`
- `Papers.arxiv_2306_09757.isBoundedDegreeSOS_iff_exists_sdp_feasible`
- `Papers.arxiv_2306_09757.isBoundedDegreeSOS_iff_exists_symm_sdp_feasible`
- `Papers.arxiv_2306_09757.exists_ne_posSemidef_gramPoly_eq`

## Source correspondence

- Appendix (*Sum of Squares Decomposition*,
  `Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:411-418`, `arXiv:2306.09757v1`):
  `polyEval_nonneg_of_isSumSq` (in `Defs.lean`), `polyEval_gramPoly_nonneg_of_posSemidef`.
- Appendix, Gram-matrix SOS equivalence
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:420-426`, `arXiv:2306.09757v1`):
  `polyEval_gramPoly_eq_dotProduct`, `isBoundedDegreeSOS_iff_exists_posSemidef_gramPoly`,
  `isSumSq_iff_exists_degree_posSemidef_gramPoly`.
- Appendix, monomial vector $\chi$ and length $\ell = \binom{n+d}{d}$
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:427-428`, `arXiv:2306.09757v1`):
  `card_monomialBasis_eq_choose`, `monomialVec_zero_index`.
- Appendix, non-uniqueness of $R$
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:428-429`, `arXiv:2306.09757v1`):
  `exists_ne_posSemidef_gramPoly_eq`.
- Appendix, trace constraints $\mathrm{tr}(A_j R) = c_j$ and SDP feasibility
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:429-439`, `arXiv:2306.09757v1`):
  `sdpConstraintMatrix`, `sdpConstraintMatrix_isSymm`, `coeff_gramPoly_eq_trace_mul`,
  `gramPoly_eq_iff_forall_trace_eq`, `gramPoly_eq_iff_forall_trace_eq_of_totalDegree_le`,
  `isBoundedDegreeSOS_iff_exists_sdp_feasible`,
  `isBoundedDegreeSOS_iff_exists_symm_sdp_feasible`.
-/

public section

namespace Papers.arxiv_2306_09757

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

/-! ### Gram-Matrix Evaluation and SOS Equivalence -/

/-- Evaluation of the Gram polynomial $\mathrm{gramPoly}(R)$ at $x \in \mathbb{R}^n$ equals the
quadratic form $\chi(x)^\mathrm{T} R \chi(x)$ in the degree-$\le d$ monomial vector $\chi(x)$. -/
theorem polyEval_gramPoly_eq_dotProduct {n d : ℕ}
    (R : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (gramPoly R) x =
      monomialVec d (fun j ↦ x j) ⬝ᵥ R *ᵥ monomialVec d (fun j ↦ x j) := by
  rw [polyEval_def, eval_gramPoly]

/-- Every Gram polynomial associated with a positive semidefinite matrix $R \succeq 0$ evaluates
nonnegatively at every $x \in \mathbb{R}^n$. -/
theorem polyEval_gramPoly_nonneg_of_posSemidef {n d : ℕ}
    {R : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ}
    (hR : R.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ polyEval (gramPoly R) x :=
  polyEval_nonneg_of_isSumSq (isBoundedDegreeSOS_gramPoly_of_posSemidef hR).isSumSq x

/-- A polynomial $F \in \mathbb{R}[x_1, \ldots, x_n]$ admits a degree-bounded SOS decomposition
$F = \sum_i f_i^2$ with $\deg f_i \le d$ if and only if there exists a positive semidefinite Gram
matrix $R \succeq 0$ such that $F = \mathrm{gramPoly}(R)$. -/
theorem isBoundedDegreeSOS_iff_exists_posSemidef_gramPoly {n d : ℕ}
    {F : MvPolynomial (Fin n) ℝ} :
    IsBoundedDegreeSOS d F ↔
      ∃ R : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ,
        R.PosSemidef ∧ gramPoly R = F :=
  isBoundedDegreeSOS_iff_exists_posSemidef

/-- A multivariate polynomial $F \in \mathbb{R}[x_1, \ldots, x_n]$ is a sum of squares
(`IsSumSq F`) if and only if there exist a degree bound $d \in \mathbb{N}$ and a positive
semidefinite Gram matrix $R \succeq 0$ such that $F = \mathrm{gramPoly}(R)$. -/
theorem isSumSq_iff_exists_degree_posSemidef_gramPoly {n : ℕ}
    {F : MvPolynomial (Fin n) ℝ} :
    IsSumSq F ↔
      ∃ (d : ℕ)
        (R : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ),
        R.PosSemidef ∧ gramPoly R = F := by
  rw [isSumSq_iff_exists_isBoundedDegreeSOS]
  exact exists_congr fun _ ↦ isBoundedDegreeSOS_iff_exists_posSemidef

/-! ### Monomial Basis Cardinality -/

/-- The length of the monomial basis vector $\chi$ of all monomials in $n$ variables of total
degree at most $d$ is $\ell = \binom{n + d}{d}$. -/
theorem card_monomialBasis_eq_choose (n d : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin n) d) = (n + d).choose d := by
  rw [card_boundedDegreeIndex, Fintype.card_fin, Nat.add_comm d n]
  exact Nat.choose_symm_add

/-- The zero multi-index belongs to the degree-$\le d$ monomial basis and evaluates to the constant
monomial $1$ in $\chi(x)$. -/
theorem monomialVec_zero_index {n d : ℕ} (x : Fin n → ℝ) :
    monomialVec d x ⟨0, by simp⟩ = 1 := by
  simp

/-! ### Semidefinite Programming (SDP) Trace Constraints -/

/-- The coefficient-matching SDP constraint matrix $A_\alpha$ associated with a monomial
multi-index $\alpha \in \mathbb{N}^n$, defined as the truncated moment matrix of the coefficient
linear functional `MvPolynomial.lcoeff ℝ α`. -/
noncomputable def sdpConstraintMatrix (n d : ℕ) (α : Fin n →₀ ℕ) :
    Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ :=
  momentMatrix d (MvPolynomial.lcoeff ℝ α)

/-- Definitional unfolding lemma for `sdpConstraintMatrix`. -/
lemma sdpConstraintMatrix_def (n d : ℕ) (α : Fin n →₀ ℕ) :
    sdpConstraintMatrix n d α = momentMatrix d (MvPolynomial.lcoeff ℝ α) := by rfl

/-- Entrywise indicator formula for the SDP constraint matrix $A_\alpha$: entry $(\beta, \gamma)$
is $1$ when $\beta + \gamma = \alpha$ and $0$ otherwise. -/
@[simp, grind =]
lemma sdpConstraintMatrix_apply (n d : ℕ) (α : Fin n →₀ ℕ)
    (β γ : BoundedDegreeIndex (Fin n) d) :
    sdpConstraintMatrix n d α β γ = if β.1 + γ.1 = α then 1 else 0 := by
  rw [sdpConstraintMatrix_def, momentMatrix_apply, MvPolynomial.lcoeff_apply,
    MvPolynomial.coeff_monomial]

/-- Every SDP constraint matrix $A_\alpha$ is symmetric ($A_\alpha^\mathrm{T} = A_\alpha$). -/
theorem sdpConstraintMatrix_isSymm (n d : ℕ) (α : Fin n →₀ ℕ) :
    (sdpConstraintMatrix n d α).IsSymm := by
  rw [sdpConstraintMatrix_def]
  exact momentMatrix_isSymm d (MvPolynomial.lcoeff ℝ α)

/-- The $\alpha$-coefficient of the Gram polynomial $\mathrm{gramPoly}(R)$ equals the trace inner
product $\mathrm{tr}(A_\alpha R)$. -/
theorem coeff_gramPoly_eq_trace_mul {n d : ℕ}
    (R : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ)
    (α : Fin n →₀ ℕ) :
    (gramPoly R).coeff α = (sdpConstraintMatrix n d α * R).trace := by
  have h := rieszLinearMap_gramPoly_eq_trace_mul (MvPolynomial.lcoeff ℝ α) R
  rw [MvPolynomial.lcoeff_apply, Matrix.trace_mul_comm] at h
  simpa [sdpConstraintMatrix_def] using h

/-- The polynomial identity $\mathrm{gramPoly}(R) = F$ holds if and only if $R$ satisfies every
trace constraint $\mathrm{tr}(A_\alpha R) = \mathrm{coeff}_\alpha(F)$. -/
theorem gramPoly_eq_iff_forall_trace_eq {n d : ℕ}
    (R : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ)
    (F : MvPolynomial (Fin n) ℝ) :
    gramPoly R = F ↔
      ∀ α : Fin n →₀ ℕ,
        (sdpConstraintMatrix n d α * R).trace = F.coeff α := by
  rw [MvPolynomial.ext_iff]
  refine forall_congr' fun α ↦ ?_
  rw [coeff_gramPoly_eq_trace_mul]

/-- Finite-index SDP constraint equivalence: for a polynomial $F$ of total degree at most $2d$,
$\mathrm{gramPoly}(R) = F$ holds if and only if $\mathrm{tr}(A_\alpha R) =
\mathrm{coeff}_\alpha(F)$ holds for all $\alpha$ of total degree at most $2d$. -/
theorem gramPoly_eq_iff_forall_trace_eq_of_totalDegree_le {n d : ℕ}
    (R : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.totalDegree ≤ 2 * d) :
    gramPoly R = F ↔
      ∀ α : BoundedDegreeIndex (Fin n) (2 * d),
        (sdpConstraintMatrix n d α.1 * R).trace = F.coeff α.1 := by
  rw [gramPoly_eq_iff_forall_trace_eq]
  constructor
  · intro h α
    exact h α.1
  · intro h α
    by_cases hdeg : α.degree ≤ 2 * d
    · exact h ⟨α, hdeg⟩
    · rw [← coeff_gramPoly_eq_trace_mul]
      have hgt : 2 * d < α.degree := lt_of_not_ge hdeg
      have hR_zero : (gramPoly R).coeff α = 0 :=
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt
          (lt_of_le_of_lt (gramPoly_totalDegree_le R) hgt)
      have hF_zero : F.coeff α = 0 :=
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hF hgt)
      rw [hR_zero, hF_zero]

/-- SDP feasibility characterization of bounded-degree SOS: a polynomial $F$ of total degree at
most $2d$ is SOS of degree bound $d$ if and only if there exists a positive semidefinite matrix
$R \succeq 0$ satisfying the finite family of trace constraints
$\mathrm{tr}(A_\alpha R) = \mathrm{coeff}_\alpha(F)$ for all $|\alpha| \le 2d$. -/
theorem isBoundedDegreeSOS_iff_exists_sdp_feasible {n d : ℕ}
    {F : MvPolynomial (Fin n) ℝ} (hF : F.totalDegree ≤ 2 * d) :
    IsBoundedDegreeSOS d F ↔
      ∃ R : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ,
        R.PosSemidef ∧
          ∀ α : BoundedDegreeIndex (Fin n) (2 * d),
            (sdpConstraintMatrix n d α.1 * R).trace = F.coeff α.1 := by
  rw [isBoundedDegreeSOS_iff_exists_posSemidef_gramPoly]
  exact exists_congr fun R ↦ and_congr_right fun _ ↦
    gramPoly_eq_iff_forall_trace_eq_of_totalDegree_le R hF

/-- Explicit symmetric-PSD form of the Appendix SDP feasibility conditions
($R = R^\mathrm{T} \succeq 0$ and $\mathrm{tr}(A_\alpha R) = \mathrm{coeff}_\alpha(F)$ for
all $|\alpha| \le 2d$). -/
theorem isBoundedDegreeSOS_iff_exists_symm_sdp_feasible {n d : ℕ}
    {F : MvPolynomial (Fin n) ℝ} (hF : F.totalDegree ≤ 2 * d) :
    IsBoundedDegreeSOS d F ↔
      ∃ R : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ,
        R = Rᵀ ∧ R.PosSemidef ∧
          ∀ α : BoundedDegreeIndex (Fin n) (2 * d),
            (sdpConstraintMatrix n d α.1 * R).trace = F.coeff α.1 := by
  rw [isBoundedDegreeSOS_iff_exists_sdp_feasible hF]
  constructor
  · rintro ⟨R, hR, htr⟩
    exact ⟨R, (Matrix.isHermitian_iff_isSymm.mp hR.isHermitian).symm, hR, htr⟩
  · rintro ⟨R, _, hR, htr⟩
    exact ⟨R, hR, htr⟩

/-! ### Non-Uniqueness of the Positive Semidefinite Gram Matrix -/

private lemma gramPoly_vecMulVec_single {n d : ℕ} (α : BoundedDegreeIndex (Fin n) d) :
    gramPoly (Matrix.vecMulVec (Pi.single α (1 : ℝ)) (Pi.single α (1 : ℝ))) =
      (monomial α.1 (1 : ℝ)) ^ 2 := by
  rw [gramPoly_vecMulVec]
  congr 1
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    simp [Pi.single_eq_of_ne hβα]
  · intro hα
    exact False.elim (hα (Finset.mem_univ α))

/-- Non-uniqueness of the Gram matrix representation: in $n = 2$ variables at degree $d = 2$, the
quartic SOS polynomial $(x_1^2 + x_2^2)^2$ admits two distinct positive semidefinite Gram
matrices $R_1 \neq R_2$ satisfying $\mathrm{gramPoly}(R_1) = \mathrm{gramPoly}(R_2) =
(x_1^2 + x_2^2)^2$. -/
theorem exists_ne_posSemidef_gramPoly_eq :
    ∃ R₁ R₂ : Matrix (BoundedDegreeIndex (Fin 2) 2) (BoundedDegreeIndex (Fin 2) 2) ℝ,
      R₁ ≠ R₂ ∧ R₁.PosSemidef ∧ R₂.PosSemidef ∧
        gramPoly R₁ = ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2 ∧
        gramPoly R₂ = ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2 := by
  let e₂₀ : BoundedDegreeIndex (Fin 2) 2 := ⟨Finsupp.single (0 : Fin 2) 2, by simp⟩
  let e₀₂ : BoundedDegreeIndex (Fin 2) 2 := ⟨Finsupp.single (1 : Fin 2) 2, by simp⟩
  let e₁₁ : BoundedDegreeIndex (Fin 2) 2 :=
    ⟨Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1, by
      rw [map_add]
      simp⟩
  have hne₁ : e₁₁ ≠ e₂₀ := by
    intro h
    have h0 := congrArg (fun α : BoundedDegreeIndex (Fin 2) 2 ↦ α.1 (0 : Fin 2)) h
    simp [e₁₁, e₂₀] at h0
  have hne₂ : e₁₁ ≠ e₀₂ := by
    intro h
    have h0 := congrArg (fun α : BoundedDegreeIndex (Fin 2) 2 ↦ α.1 (0 : Fin 2)) h
    simp [e₁₁, e₀₂] at h0
  let u₁ : BoundedDegreeIndex (Fin 2) 2 → ℝ := Pi.single e₂₀ 1 + Pi.single e₀₂ 1
  let R₁ : Matrix (BoundedDegreeIndex (Fin 2) 2) (BoundedDegreeIndex (Fin 2) 2) ℝ :=
    Matrix.vecMulVec u₁ u₁
  let R₂ : Matrix (BoundedDegreeIndex (Fin 2) 2) (BoundedDegreeIndex (Fin 2) 2) ℝ :=
    Matrix.vecMulVec (Pi.single e₂₀ 1) (Pi.single e₂₀ 1) +
      (2 : ℝ) • Matrix.vecMulVec (Pi.single e₁₁ 1) (Pi.single e₁₁ 1) +
      Matrix.vecMulVec (Pi.single e₀₂ 1) (Pi.single e₀₂ 1)
  have hpsd : ∀ u : BoundedDegreeIndex (Fin 2) 2 → ℝ, (Matrix.vecMulVec u u).PosSemidef :=
    fun u ↦ by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  have hR₁_psd : R₁.PosSemidef := hpsd u₁
  have hR₂_psd : R₂.PosSemidef :=
    ((hpsd _).add ((hpsd _).smul (by norm_num : (0 : ℝ) ≤ 2))).add (hpsd _)
  have hne : R₁ ≠ R₂ := by
    intro h
    have hentry := congrArg (fun M ↦ M e₁₁ e₁₁) h
    simp [R₁, R₂, u₁, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hne₁,
      Pi.single_eq_of_ne hne₂] at hentry
  have hmon₂₀ : monomial e₂₀.1 (1 : ℝ) = (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 := by
    simp [e₂₀, MvPolynomial.X_pow_eq_monomial]
  have hmon₀₂ : monomial e₀₂.1 (1 : ℝ) = (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 := by
    simp [e₀₂, MvPolynomial.X_pow_eq_monomial]
  have hmon₁₁ : monomial e₁₁.1 (1 : ℝ) =
      (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) * X 1 := by
    simp [e₁₁, MvPolynomial.X]
  have hgram₁ :
      gramPoly R₁ = ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2 := by
    rw [show R₁ = Matrix.vecMulVec u₁ u₁ from rfl, gramPoly_vecMulVec]
    congr 1
    have hsum :
        ∑ α : BoundedDegreeIndex (Fin 2) 2, C (u₁ α) * monomial α.1 (1 : ℝ) =
          monomial e₂₀.1 (1 : ℝ) + monomial e₀₂.1 (1 : ℝ) := by
      simp only [u₁, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single e₂₀]
        · simp
        · intro β _ hβ
          simp [Pi.single_eq_of_ne hβ]
        · intro h
          exact False.elim (h (Finset.mem_univ e₂₀))
      · rw [Finset.sum_eq_single e₀₂]
        · simp
        · intro β _ hβ
          simp [Pi.single_eq_of_ne hβ]
        · intro h
          exact False.elim (h (Finset.mem_univ e₀₂))
    rw [hsum, hmon₂₀, hmon₀₂]
  have hgram₂ :
      gramPoly R₂ = ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2 := by
    change gramPoly (Matrix.vecMulVec (Pi.single e₂₀ 1) (Pi.single e₂₀ 1) +
        (2 : ℝ) • Matrix.vecMulVec (Pi.single e₁₁ 1) (Pi.single e₁₁ 1) +
        Matrix.vecMulVec (Pi.single e₀₂ 1) (Pi.single e₀₂ 1)) = _
    rw [gramPoly_add, gramPoly_add, gramPoly_smul, gramPoly_vecMulVec_single,
      gramPoly_vecMulVec_single, gramPoly_vecMulVec_single, hmon₂₀, hmon₁₁, hmon₀₂,
      Algebra.smul_def, map_ofNat]
    ring
  exact ⟨R₁, R₂, hne, hR₁_psd, hR₂_psd, hgram₁, hgram₂⟩

end Papers.arxiv_2306_09757
