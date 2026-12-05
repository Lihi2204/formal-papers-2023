module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pablo A. Parrilo,
   "Improved Nonnegativity Testing in the Bernstein Basis via Geometric Means",
   arXiv:2309.10675v1, https://arxiv.org/abs/2309.10675. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2309_10675.HigherDegree
public import Papers.arxiv_2309_10675.MatrixGeometricMean
public import Papers.arxiv_2309_10675.MatrixProjection
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Polynomial Matrices, Geometric Bernstein Cones, and Matrix Subdivision
Symmetric polynomial matrices in the Bernstein basis, cones $\mathcal{P}_d^n$ and
$\mathcal{NB}_d^n$, the block Hadamard–Schur certificate, Geometric Bernstein set
$\mathcal{GB}_d^n$, counterexamples and sharp repairs for the matrix inclusion hierarchy,
$1 \times 1$ specialization equivalences, and matrix subdivision and congruence models
(`arXiv:2309.10675v1`), proved under standard Lean axioms.

## Source correspondence
- Section 2 (`sections/preliminaries.tex`, L5–7) and Section 5 (`sections/matrix_positivity.tex`,
  L69, 75): `mem_matrixP_fin_one_iff`, `mem_matrixNB_fin_one_iff`,
  `two_smul_matrixGBChoice_fin_one_apply`, `mem_matrixGB_fin_one_iff`,
  `mem_matrixP_three_fin_one_iff`, `mem_matrixNB_three_fin_one_iff`,
  `mem_matrixGB_three_fin_one_iff`.
- Section 5 (`sections/matrix_positivity.tex`, eq. (18), Definitions 11–12, Lemma 4, Definition 14,
  Theorem 4): `evalPolyMatrix`, `matrixP`, `matrixNB`, `mem_matrixP_of_fromBlocks_posSemidef`,
  `matrixGBChoice`, `matrixGBChoice_of_interior`, `matrixGB`,
  `mem_matrixGB_iff_endpoints_and_interior`, `matrixNB_subset_matrixGB`,
  `exists_mem_matrixGB_not_mem_matrixP`, `matrixGBRepaired`,
  `mem_matrixGBRepaired_iff_endpoints_and_interior`, `matrixGBRepaired_subset_matrixP`,
  `mem_matrixP_of_mem_matrixGB_of_semidef`.
- Section 6.2 (`sections/applications.tex`, eqs. (28)–(29)): `subdivLeftMatrix`,
  `subdivRightMatrix`, `posSemidefOn_Icc_iff_subdivMatrix`, `congruencePolyMatrix_mem_matrixP`.

## Formalization Notes
1. **`\label{lem:gen_matrix_nonnegative_socp}` (Lemma 4)**: Requires $d \ge 3$
   (`exists_counterexample_lemma4_deg_{zero,one,two}`).
2. **`\label{thm:arbitrary_general_inclusions}` (Theorem 4)**: $\mathcal{NB}_d^n \subseteq
   \mathcal{GB}_d^n$ holds (`matrixNB_subset_matrixGB`), whereas $\mathcal{GB}_d^n \subseteq
   \mathcal{P}_d^n$ fails for $n \ge 2, d \ge 3$ (`exists_mem_matrixGB_not_mem_matrixP`,
   $\det P(1 / 5) = -386893 / 1953125 < 0$). It holds for $\mathrm{card}(n) \le 1$ and $d \le 2$,
   and is repaired via `mem_matrixP_of_mem_matrixGB_of_semidef` or `matrixGBRepaired`.
-/

public section
noncomputable section
namespace Papers.arxiv_2309_10675
open Matrix Polynomial
open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Symmetric Polynomial Matrices and Matrix Bernstein Basis API -/

/-- Entrywise evaluation $P(x) \in \mathbb{R}^{n \times n}$ of a polynomial matrix $P$. -/
def evalPolyMatrix {n : Type*} (P : Matrix n n ℝ[X]) (x : ℝ) : Matrix n n ℝ := P.map (·.eval x)
lemma evalPolyMatrix_def {n : Type*} (P : Matrix n n ℝ[X]) (x : ℝ) :
    evalPolyMatrix P x = P.map (·.eval x) := by rfl
@[simp, grind =] theorem evalPolyMatrix_apply {n : Type*} (P : Matrix n n ℝ[X]) (x : ℝ) (r s : n) :
    evalPolyMatrix P x r s = (P r s).eval x := by rfl
private lemma isHermitian_evalPolyMatrix {n : Type*} {P : Matrix n n ℝ[X]} (hP : P.IsSymm) (x : ℝ) :
    (evalPolyMatrix P x).IsHermitian := isHermitian_iff_isSymm.mpr (by ext r s; simp [hP.apply r s])
/-- Predicate that $P \in \mathbb{R}[X]^{n \times n}$ is symmetric with entry degrees $\le d$. -/
def IsPolyMatrixDegreeLE (d : ℕ) {n : Type*} (P : Matrix n n ℝ[X]) : Prop :=
  P.IsSymm ∧ ∀ r s, P r s ∈ Polynomial.degreeLE ℝ d
lemma isPolyMatrixDegreeLE_def (d : ℕ) {n : Type*} (P : Matrix n n ℝ[X]) :
    IsPolyMatrixDegreeLE d P = (P.IsSymm ∧ ∀ r s, P r s ∈ Polynomial.degreeLE ℝ d) := by rfl
@[simp, grind =] theorem isPolyMatrixDegreeLE_iff {d : ℕ} {n : Type*} {P : Matrix n n ℝ[X]} :
    IsPolyMatrixDegreeLE d P ↔ P.IsSymm ∧ ∀ r s, P r s ∈ Polynomial.degreeLE ℝ d := by rfl
/-- The $i$th degree-$d$ Bernstein coefficient matrix $P_i \in \mathbb{R}^{n \times n}$. -/
def matrixBernsteinCoeff (d : ℕ) {n : Type*} (P : Matrix n n ℝ[X]) (i : ℤ) : Matrix n n ℝ :=
  Matrix.of fun r s ↦ bernsteinCoeff d (P r s) i
lemma matrixBernsteinCoeff_def (d : ℕ) {n : Type*} (P : Matrix n n ℝ[X]) (i : ℤ) :
    matrixBernsteinCoeff d P i = Matrix.of fun r s ↦ bernsteinCoeff d (P r s) i := by rfl
@[simp, grind =] theorem matrixBernsteinCoeff_apply (d : ℕ) {n : Type*} (P : Matrix n n ℝ[X])
    (i : ℤ) (r s : n) : matrixBernsteinCoeff d P i r s = bernsteinCoeff d (P r s) i := by rfl
/-- Every Bernstein coefficient matrix of a symmetric polynomial matrix is symmetric. -/
theorem isSymm_matrixBernsteinCoeff (d : ℕ) {n : Type*} {P : Matrix n n ℝ[X]} (hP : P.IsSymm)
    (i : ℤ) : (matrixBernsteinCoeff d P i).IsSymm := by ext r s; simp [hP.apply r s]
/-- Every Bernstein coefficient matrix of a symmetric polynomial matrix is Hermitian. -/
theorem isHermitian_matrixBernsteinCoeff (d : ℕ) {n : Type*} {P : Matrix n n ℝ[X]} (hP : P.IsSymm)
    (i : ℤ) : (matrixBernsteinCoeff d P i).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_matrixBernsteinCoeff d hP i)
@[simp, grind =] theorem matrixBernsteinCoeff_of_neg (d : ℕ) {n : Type*} (P : Matrix n n ℝ[X])
    {i : ℤ} (hi : i < 0) : matrixBernsteinCoeff d P i = 0 := by
  ext r s; simp [bernsteinCoeff_of_neg d _ hi]
@[simp, grind =] theorem matrixBernsteinCoeff_of_gt (d : ℕ) {n : Type*} (P : Matrix n n ℝ[X])
    {i : ℤ} (hi : (d : ℤ) < i) : matrixBernsteinCoeff d P i = 0 := by
  ext r s; simp [bernsteinCoeff_of_gt d _ hi]
/-- Bernstein expansion $P(x) = \sum_{i=0}^d b_{d,i}(x) P_i$ for $P$ of degree at most $d$. -/
theorem evalPolyMatrix_eq_sum_matrixBernsteinCoeff {d : ℕ} {n : Type*} {P : Matrix n n ℝ[X]}
    (hP : IsPolyMatrixDegreeLE d P) (x : ℝ) : evalPolyMatrix P x =
      ∑ i : Fin (d + 1), (bernsteinPolynomial ℝ d i.1).eval x • matrixBernsteinCoeff d P i.1 := by
  ext r s; rw [evalPolyMatrix_apply, eval_eq_sum_bernsteinCoeff (hP.2 r s) x, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
/-- Constructs the polynomial matrix $\sum_{i=0}^d b_{d,i}(X) P_i$ from real matrices $P_i$. -/
def polyMatrixOfBernstein (d : ℕ) {n : Type*} (Pc : Fin (d + 1) → Matrix n n ℝ) :
    Matrix n n ℝ[X] := Matrix.of fun r s ↦ ∑ i : Fin (d + 1), Pc i r s • bernsteinPolynomial ℝ d i.1
@[simp, grind =] theorem polyMatrixOfBernstein_apply (d : ℕ) {n : Type*}
    (Pc : Fin (d + 1) → Matrix n n ℝ) (r s : n) : polyMatrixOfBernstein d Pc r s =
      ∑ i : Fin (d + 1), Pc i r s • bernsteinPolynomial ℝ d i.1 := by rfl
/-- Extracting the $j$th Bernstein coefficient of `polyMatrixOfBernstein d Pc` recovers `Pc j`. -/
@[simp] theorem matrixBernsteinCoeff_polyMatrixOfBernstein (d : ℕ) {n : Type*}
    (Pc : Fin (d + 1) → Matrix n n ℝ) (j : Fin (d + 1)) :
    matrixBernsteinCoeff d (polyMatrixOfBernstein d Pc) j.1 = Pc j := by
  ext r s; simp [bernsteinCoeff_sum_bernsteinPolynomial]
private lemma isPolyMatrixDegreeLE_polyMatrixOfBernstein (d : ℕ) {n : Type*}
    {Pc : Fin (d + 1) → Matrix n n ℝ} (hsymm : ∀ i, (Pc i).IsSymm) :
    IsPolyMatrixDegreeLE d (polyMatrixOfBernstein d Pc) :=
  ⟨by ext r s; simp [(hsymm _).apply r s], fun r s ↦ by
    rw [polyMatrixOfBernstein_apply]; exact (Polynomial.degreeLE ℝ d).sum_mem fun i _ ↦
      (Polynomial.degreeLE ℝ d).smul_mem _ (bernsteinPolynomial_mem_degreeLE d i.1)⟩
private lemma evalPolyMatrix_polyMatrixOfBernstein (d : ℕ) {n : Type*}
    (Pc : Fin (d + 1) → Matrix n n ℝ) (x : ℝ) : evalPolyMatrix (polyMatrixOfBernstein d Pc) x =
      ∑ i : Fin (d + 1), (bernsteinPolynomial ℝ d i.1).eval x • Pc i := by
  ext r s; simp only [evalPolyMatrix_apply, polyMatrixOfBernstein_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### 2. Positive Semidefinite and Nonnegative Bernstein Cones -/

/-- Set $\mathcal{P}_d^n$ of symmetric polynomial matrices of degree $\le d$ PSD on $[0, 1]$. -/
def matrixP (d : ℕ) (n : Type*) : Set (Matrix n n ℝ[X]) :=
  {P | IsPolyMatrixDegreeLE d P ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, (evalPolyMatrix P x).PosSemidef}
lemma matrixP_def (d : ℕ) (n : Type*) : matrixP d n = {P | IsPolyMatrixDegreeLE d P ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, (evalPolyMatrix P x).PosSemidef} := by rfl
@[simp, grind =] theorem mem_matrixP_iff {d : ℕ} {n : Type*} {P : Matrix n n ℝ[X]} :
    P ∈ matrixP d n ↔
      IsPolyMatrixDegreeLE d P ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, (evalPolyMatrix P x).PosSemidef := by rfl
/-- Set $\mathcal{NB}_d^n$ of symmetric polynomial matrices with PSD Bernstein coefficients. -/
def matrixNB (d : ℕ) (n : Type*) : Set (Matrix n n ℝ[X]) :=
  {P | IsPolyMatrixDegreeLE d P ∧ ∀ i : Fin (d + 1), (matrixBernsteinCoeff d P i.1).PosSemidef}
lemma matrixNB_def (d : ℕ) (n : Type*) : matrixNB d n = {P | IsPolyMatrixDegreeLE d P ∧
    ∀ i : Fin (d + 1), (matrixBernsteinCoeff d P i.1).PosSemidef} := by rfl
@[simp, grind =] theorem mem_matrixNB_iff {d : ℕ} {n : Type*} {P : Matrix n n ℝ[X]} :
    P ∈ matrixNB d n ↔ IsPolyMatrixDegreeLE d P ∧
      ∀ i : Fin (d + 1), (matrixBernsteinCoeff d P i.1).PosSemidef := by rfl
/-- Inclusion $\mathcal{NB}_d^n \subseteq \mathcal{P}_d^n$ of nonnegative Bernstein matrices. -/
theorem matrixNB_subset_matrixP (d : ℕ) (n : Type*) : matrixNB d n ⊆ matrixP d n := by
  rintro P ⟨hdeg, hcoeff⟩; refine ⟨hdeg, fun x hx ↦ ?_⟩
  rw [evalPolyMatrix_eq_sum_matrixBernsteinCoeff hdeg x]; exact Matrix.posSemidef_sum Finset.univ
    fun i _ ↦ (hcoeff i).smul (Polynomial.bernsteinPolynomial_eval_nonneg hx.1 hx.2)

/-! ### 3. Block Hadamard–Schur Certificate and Low-Degree Counterexamples -/

private lemma fromBlocks_hadamard {m : Type*} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix m m ℝ) :
    (fromBlocks A₁ B₁ C₁ D₁) ⊙ (fromBlocks A₂ B₂ C₂ D₂) =
      fromBlocks (A₁ ⊙ A₂) (B₁ ⊙ B₂) (C₁ ⊙ C₂) (D₁ ⊙ D₂) := by ext r s; cases r <;> cases s <;> rfl
private lemma sumElim_dotProduct {m : Type*} [Fintype m] (x₁ x₂ y₁ y₂ : m → ℝ) :
    Sum.elim x₁ x₂ ⬝ᵥ Sum.elim y₁ y₂ = x₁ ⬝ᵥ y₁ + x₂ ⬝ᵥ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]
private lemma sumElim_dotProduct_fromBlocks_same {m : Type*} [Fintype m]
    (A B C D : Matrix m m ℝ) (v : m → ℝ) :
    Sum.elim v v ⬝ᵥ (fromBlocks A B C D *ᵥ Sum.elim v v) = v ⬝ᵥ ((A + B + C + D) *ᵥ v) := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct]
  simp only [dotProduct_add, add_mulVec, add_assoc]
private lemma posSemidef_bernstein_ones_fromBlocks {n : Type*} [Finite n] {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : c = Real.sqrt (a * b)) : (fromBlocks (a • Matrix.of (1 : n → n → ℝ))
      (c • Matrix.of (1 : n → n → ℝ)) (c • Matrix.of (1 : n → n → ℝ))
      (b • Matrix.of (1 : n → n → ℝ))).PosSemidef := by
  cases nonempty_fintype n; let ones : Matrix n n ℝ := Matrix.of 1
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext r s; cases r <;> cases s <;> simp) fun z ↦ ?_
  rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) by ext k; cases k <;> rfl]
  simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hones : ∀ u v : n → ℝ, u ⬝ᵥ (ones *ᵥ v) = (∑ r : n, u r) * (∑ s : n, v s) := fun _ _ ↦ by
    simp only [ones, dotProduct, mulVec, of_apply, Pi.one_apply, one_mul, ← Finset.sum_mul]
  rw [sumElim_dotProduct, dotProduct_add, dotProduct_add]; simp only [smul_mulVec, dotProduct_smul,
    smul_eq_mul]; dsimp only [ones] at hones; rw [hones, hones, hones, hones]
  dsimp only [Function.comp_apply]; exact (show a * ((∑ r, z (Sum.inl r)) * ∑ r, z (Sum.inl r)) +
    c * ((∑ r, z (Sum.inl r)) * ∑ r, z (Sum.inr r)) + (c * ((∑ r, z (Sum.inr r)) *
      ∑ r, z (Sum.inl r)) + b * ((∑ r, z (Sum.inr r)) * ∑ r, z (Sum.inr r))) =
    (Real.sqrt a * ∑ r, z (Sum.inl r) + Real.sqrt b * ∑ r, z (Sum.inr r)) ^ 2 by
      rw [hc, Real.sqrt_mul ha]; ring_nf; rw [Real.sq_sqrt ha, Real.sq_sqrt hb]; ring) ▸ sq_nonneg _
private lemma sum_Ico_bernsteinW_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (hd : 3 ≤ d) (f : ℕ → V) : ∑ i ∈ Finset.Ico 1 d, (bernsteinW d ((i : ℤ) - 1) • f (i - 1) +
      bernsteinW d ((i : ℤ) + 1) • f (i + 1)) = ∑ k ∈ Finset.range (d + 1), f k := by
  rw [Finset.sum_add_distrib, show ∑ i ∈ Finset.Ico 1 d, bernsteinW d ((i : ℤ) - 1) • f (i - 1) =
      ∑ k ∈ Finset.range (d + 1), if k < d - 1 then bernsteinW d k • f k else 0 by
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_filter,
      show (Finset.range (d + 1)).filter (· < d - 1) = Finset.range (d - 1) by ext; simp; omega]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel_left]; congr 2; push_cast; ring,
    show ∑ i ∈ Finset.Ico 1 d, bernsteinW d ((i : ℤ) + 1) • f (i + 1) =
      ∑ k ∈ Finset.range (d + 1), if 2 ≤ k then bernsteinW d k • f k else 0 by
    rw [← Finset.sum_filter, show (Finset.range (d + 1)).filter (2 ≤ ·) = Finset.Ico (1 + 1) (d + 1)
      by ext; simp; omega, ← Finset.sum_Ico_add' (fun k : ℕ ↦ bernsteinW d k • f k) 1 d 1]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  by_cases hk2 : 2 ≤ k <;> by_cases hkd : k < d - 1 <;> rw [bernsteinW_def]
  · simp only [hkd, hk2, ↓reduceIte]; split_ifs <;> [ (rw [← add_smul]; norm_num); omega ]
  · simp only [hkd, hk2, ↓reduceIte, zero_add]; split_ifs <;> [ omega; exact one_smul _ _ ]
  · simp only [hkd, hk2, ↓reduceIte, add_zero]; split_ifs <;> [ omega; exact one_smul _ _ ]
  · omega
/-- Sufficient block positivity condition for $P \in \mathcal{P}_d^n$ when $d \ge 3$ via auxiliary
matrices $C_i$ with $C_0 = C_d = 0$ and PSD $2n \times 2n$ consecutive blocks. -/
theorem mem_matrixP_of_fromBlocks_posSemidef {d : ℕ} (hd : 3 ≤ d) {n : Type*} [Finite n]
    {P : Matrix n n ℝ[X]} (hP : IsPolyMatrixDegreeLE d P) (C : ℤ → Matrix n n ℝ)
    (hC0 : C 0 = 0) (hCd : C d = 0) (hblk : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d → (fromBlocks
      (matrixBernsteinCoeff d P ((i : ℤ) - 1) - C ((i : ℤ) - 1) - (C ((i : ℤ) - 1))ᵀ)
      (Real.sqrt (2 * bernsteinM d i / (bernsteinW d ((i : ℤ) - 1) *
        bernsteinW d ((i : ℤ) + 1))) • C i)
      (Real.sqrt (2 * bernsteinM d i / (bernsteinW d ((i : ℤ) - 1) *
        bernsteinW d ((i : ℤ) + 1))) • (C i)ᵀ)
      (matrixBernsteinCoeff d P ((i : ℤ) + 1) - C ((i : ℤ) + 1) -
        (C ((i : ℤ) + 1))ᵀ)).PosSemidef) : P ∈ matrixP d n := by
  cases nonempty_fintype n; refine ⟨hP, fun x hx ↦ ?_⟩
  let b : ℕ → ℝ := fun k ↦ (bernsteinPolynomial ℝ d k).eval x
  let D : ℕ → Matrix n n ℝ := fun k ↦ b k • (matrixBernsteinCoeff d P k - C k - (C k)ᵀ)
  let H : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun i ↦ fromBlocks
    (bernsteinW d ((i : ℤ) - 1) • D (i - 1)) (b i • C i) (b i • (C i)ᵀ)
    (bernsteinW d ((i : ℤ) + 1) • D (i + 1))
  have hH_psd : ∀ i ∈ Finset.Ico 1 d, (H i).PosSemidef := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi; have hm : 0 < bernsteinM d i := bernsteinM_pos hi.1 hi.2
    have hw : 0 < bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) :=
      mul_pos (bernsteinW_pos d _) (bernsteinW_pos d _)
    have hb_nn : ∀ k, 0 ≤ b k := fun _ ↦ Polynomial.bernsteinPolynomial_eval_nonneg hx.1 hx.2
    set a := bernsteinW d ((i : ℤ) - 1) * b (i - 1)
    set b' := bernsteinW d ((i : ℤ) + 1) * b (i + 1)
    set c := Real.sqrt (bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) /
      (2 * bernsteinM d i)) * b i
    have hc : c = Real.sqrt (a * b') := by
      have hpb : b (i - 1) * b (i + 1) = (b i) ^ 2 / (2 * bernsteinM d i) := by
        rw [eq_div_iff (by positivity)]; dsimp [b]
        linarith [two_mul_bernsteinM_mul_bernsteinPolynomial hi.1 hi.2 x]
      rw [show a * b' = (bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) /
        (2 * bernsteinM d i)) * (b i) ^ 2 by dsimp [a, b']; rw [mul_mul_mul_comm, hpb]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (hb_nn i)]
    have hscale : Real.sqrt (2 * bernsteinM d i / (bernsteinW d ((i : ℤ) - 1) *
        bernsteinW d ((i : ℤ) + 1))) * c = b i := by
      dsimp only [c]; rw [← mul_assoc, ← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hw.ne',
        div_self (by positivity : 2 * bernsteinM d i ≠ 0), Real.sqrt_one, one_mul]
    convert (posSemidef_bernstein_ones_fromBlocks (n := n) (mul_nonneg (bernsteinW_pos d _).le
      (hb_nn _)) (mul_nonneg (bernsteinW_pos d _).le (hb_nn _)) hc).hadamard (hblk i hi.1 hi.2)
      using 1
    rw [fromBlocks_hadamard]; simp only [smul_hadamard, hadamard_smul, of_one_hadamard, smul_smul,
      hscale]; dsimp only [H, D, a, b']; rw [show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega,
      show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega, smul_smul, smul_smul]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_evalPolyMatrix hP.1 x) fun v ↦ ?_
  have hquad := (Matrix.posSemidef_sum (Finset.Ico 1 d) hH_psd).dotProduct_mulVec_nonneg
    (Sum.elim v v); simp only [star_trivial] at hquad ⊢
  let S : ℕ → Matrix n n ℝ := fun i ↦ bernsteinW d ((i : ℤ) - 1) • D (i - 1) + b i • C i +
    b i • (C i)ᵀ + bernsteinW d ((i : ℤ) + 1) • D (i + 1)
  have hcontract : evalPolyMatrix P x = ∑ i ∈ Finset.Ico 1 d, S i := by
    rw [show ∑ i ∈ Finset.Ico 1 d, S i = (∑ i ∈ Finset.Ico 1 d, (bernsteinW d ((i : ℤ) - 1) •
        D (i - 1) + bernsteinW d ((i : ℤ) + 1) • D (i + 1))) + ∑ i ∈ Finset.Ico 1 d,
        b i • (C i + (C i)ᵀ) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [S]; rw [smul_add]; abel,
      sum_Ico_bernsteinW_smul hd D, show ∑ i ∈ Finset.Ico 1 d, b i • (C i + (C i)ᵀ) =
        ∑ k ∈ Finset.range (d + 1), b k • (C k + (C k)ᵀ) by
      rw [show Finset.Ico 1 d = (Finset.range (d + 1)).filter (fun k ↦ 1 ≤ k ∧ k < d) by
        ext; simp; omega, Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; split_ifs with hkI; · rfl
      · rcases (by omega : k = 0 ∨ k = d) with rfl | rfl <;> simp [hC0, hCd],
      ← Finset.sum_add_distrib, show ∑ k ∈ Finset.range (d + 1), (D k + b k • (C k + (C k)ᵀ)) =
        ∑ k ∈ Finset.range (d + 1), b k • matrixBernsteinCoeff d P k from
        Finset.sum_congr rfl fun k _ ↦ by dsimp only [D]; rw [← smul_add]; congr 1; abel,
      evalPolyMatrix_eq_sum_matrixBernsteinCoeff hP x,
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ b k • matrixBernsteinCoeff d P k)]
  have hsum_quad : Sum.elim v v ⬝ᵥ ((∑ i ∈ Finset.Ico 1 d, H i) *ᵥ Sum.elim v v) =
      v ⬝ᵥ ((∑ i ∈ Finset.Ico 1 d, S i) *ᵥ v) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ sumElim_dotProduct_fromBlocks_same _ _ _ _ v
  rw [hcontract]; linarith
private lemma not_posSemidef_const_of_neg {n : Type*} [Finite n] [Nonempty n] {c : ℝ} (hc : c < 0) :
    ¬ (Matrix.of fun (_ _ : n) ↦ c).PosSemidef := by
  cases nonempty_fintype n; intro hpsd; have h0 := hpsd.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
  have hsq : (0 : ℝ) < (Fintype.card n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  rw [show star (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ ((Matrix.of fun (_ _ : n) ↦ c) *ᵥ (fun _ ↦ (1 : ℝ))) =
    c * (Fintype.card n : ℝ) ^ 2 by simp [dotProduct, mulVec]; ring] at h0; nlinarith
private lemma neg_ones_not_mem_matrixP (d : ℕ) {n : Type*} [Finite n] [Nonempty n] :
    IsPolyMatrixDegreeLE d (Matrix.of fun (_ _ : n) ↦ (-1 : ℝ[X])) ∧
      (Matrix.of fun (_ _ : n) ↦ (-1 : ℝ[X])) ∉ matrixP d n :=
  ⟨⟨by ext r s; rfl, fun _ _ ↦ by rw [mem_degreeLE_iff_natDegree_le]; simp⟩, fun hmem ↦
    not_posSemidef_const_of_neg (by norm_num) ((by ext r s; simp :
      evalPolyMatrix (Matrix.of fun (_ _ : n) ↦ (-1 : ℝ[X])) 0 = Matrix.of fun _ _ ↦ (-1 : ℝ)) ▸
      hmem.2 0 ⟨le_rfl, zero_le_one⟩)⟩
/-- Degree-$0$ counterexample ($P = -\mathbf{1}_n$) when the block condition is vacuous. -/
theorem exists_counterexample_lemma4_deg_zero {n : Type*} [Finite n] [Nonempty n] :
    ∃ (P : Matrix n n ℝ[X]) (C : ℤ → Matrix n n ℝ), IsPolyMatrixDegreeLE 0 P ∧ C 0 = 0 ∧
      C (0 : ℕ) = 0 ∧ (∀ i : ℕ, 1 ≤ i → i + 1 ≤ 0 → (fromBlocks
        (matrixBernsteinCoeff 0 P ((i : ℤ) - 1) - C ((i : ℤ) - 1) - (C ((i : ℤ) - 1))ᵀ)
        (Real.sqrt (2 * bernsteinM 0 i /
          (bernsteinW 0 ((i : ℤ) - 1) * bernsteinW 0 ((i : ℤ) + 1))) • C i)
        (Real.sqrt (2 * bernsteinM 0 i /
          (bernsteinW 0 ((i : ℤ) - 1) * bernsteinW 0 ((i : ℤ) + 1))) • (C i)ᵀ)
        (matrixBernsteinCoeff 0 P ((i : ℤ) + 1) - C ((i : ℤ) + 1) -
          (C ((i : ℤ) + 1))ᵀ)).PosSemidef) ∧ P ∉ matrixP 0 n :=
  ⟨_, 0, (neg_ones_not_mem_matrixP 0).1, rfl, rfl, fun _ _ _ ↦ by omega,
    (neg_ones_not_mem_matrixP 0).2⟩
/-- Degree-$1$ counterexample ($P = -\mathbf{1}_n$) when the block condition is vacuous. -/
theorem exists_counterexample_lemma4_deg_one {n : Type*} [Finite n] [Nonempty n] :
    ∃ (P : Matrix n n ℝ[X]) (C : ℤ → Matrix n n ℝ), IsPolyMatrixDegreeLE 1 P ∧ C 0 = 0 ∧
      C (1 : ℕ) = 0 ∧ (∀ i : ℕ, 1 ≤ i → i + 1 ≤ 1 → (fromBlocks
        (matrixBernsteinCoeff 1 P ((i : ℤ) - 1) - C ((i : ℤ) - 1) - (C ((i : ℤ) - 1))ᵀ)
        (Real.sqrt (2 * bernsteinM 1 i /
          (bernsteinW 1 ((i : ℤ) - 1) * bernsteinW 1 ((i : ℤ) + 1))) • C i)
        (Real.sqrt (2 * bernsteinM 1 i /
          (bernsteinW 1 ((i : ℤ) - 1) * bernsteinW 1 ((i : ℤ) + 1))) • (C i)ᵀ)
        (matrixBernsteinCoeff 1 P ((i : ℤ) + 1) - C ((i : ℤ) + 1) -
          (C ((i : ℤ) + 1))ᵀ)).PosSemidef) ∧ P ∉ matrixP 1 n :=
  ⟨_, 0, (neg_ones_not_mem_matrixP 1).1, rfl, rfl, fun _ _ _ ↦ by omega,
    (neg_ones_not_mem_matrixP 1).2⟩
/-- Degree-$2$ counterexample ($P_0 = P_2 = \mathbf{1}_n, P_1 = -10\,\mathbf{1}_n, C = 0$). -/
theorem exists_counterexample_lemma4_deg_two {n : Type*} [Finite n] [Nonempty n] :
    ∃ (P : Matrix n n ℝ[X]) (C : ℤ → Matrix n n ℝ), IsPolyMatrixDegreeLE 2 P ∧ C 0 = 0 ∧
      C (2 : ℕ) = 0 ∧ (∀ i : ℕ, 1 ≤ i → i + 1 ≤ 2 → (fromBlocks
        (matrixBernsteinCoeff 2 P ((i : ℤ) - 1) - C ((i : ℤ) - 1) - (C ((i : ℤ) - 1))ᵀ)
        (Real.sqrt (2 * bernsteinM 2 i /
          (bernsteinW 2 ((i : ℤ) - 1) * bernsteinW 2 ((i : ℤ) + 1))) • C i)
        (Real.sqrt (2 * bernsteinM 2 i /
          (bernsteinW 2 ((i : ℤ) - 1) * bernsteinW 2 ((i : ℤ) + 1))) • (C i)ᵀ)
        (matrixBernsteinCoeff 2 P ((i : ℤ) + 1) - C ((i : ℤ) + 1) -
          (C ((i : ℤ) + 1))ᵀ)).PosSemidef) ∧ P ∉ matrixP 2 n := by
  let ones : Matrix n n ℝ := Matrix.of 1; let Pc : Fin 3 → Matrix n n ℝ := ![ones, (-10 : ℝ) • ones,
    ones]; let P : Matrix n n ℝ[X] := polyMatrixOfBernstein 2 Pc
  refine ⟨P, 0, isPolyMatrixDegreeLE_polyMatrixOfBernstein 2
    (fun j ↦ by fin_cases j <;> (ext r s; simp [Pc, ones])), rfl, rfl, ?_, fun hmem ↦ ?_⟩
  · intro i hi1 hid; obtain rfl : i = 1 := by omega
    have h0 : matrixBernsteinCoeff 2 P 0 = ones := matrixBernsteinCoeff_polyMatrixOfBernstein 2 Pc 0
    have h2 : matrixBernsteinCoeff 2 P 2 = ones := matrixBernsteinCoeff_polyMatrixOfBernstein 2 Pc 2
    norm_num; rw [h0, h2]; simpa [ones, fromBlocks_add] using
      (posSemidef_bernstein_ones_fromBlocks (n := n) (c := 0) zero_le_one le_rfl (by simp)).add
      (posSemidef_bernstein_ones_fromBlocks (n := n) (c := 0) le_rfl zero_le_one (by simp))
  · exact not_posSemidef_const_of_neg (by norm_num) ((show evalPolyMatrix P (1 / 2) =
        Matrix.of fun _ _ ↦ (-9 / 2 : ℝ) by
      rw [evalPolyMatrix_polyMatrixOfBernstein, Fin.sum_univ_three]
      ext r s; simp [Pc, ones, bernsteinPolynomial]; norm_num) ▸
      hmem.2 (1 / 2) ⟨by norm_num, by norm_num⟩)

/-! ### 4. Geometric Bernstein Matrix Set $\mathcal{GB}_d^n$ -/

/-- Auxiliary Geometric Bernstein matrix choice $C_i$ in terms of $(P_{i-1})_+ \# (P_{i+1})_+$,
guarded at boundary indices $i = 0$ and $i \ge d$ where $m_i = +\infty$ and $1 / m_i = 0$. -/
def matrixGBChoice (d : ℕ) {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ[X]) (i : ℕ) :
    Matrix n n ℝ :=
  if 1 ≤ i ∧ i + 1 ≤ d then
    -Real.sqrt (bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) /
      (2 * bernsteinM d i)) • matrixGeomMean
        (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) - 1)))
        (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) + 1)))
  else 0
lemma matrixGBChoice_def (d : ℕ) {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ[X])
    (i : ℕ) : matrixGBChoice d P i =
    if 1 ≤ i ∧ i + 1 ≤ d then
      -Real.sqrt (bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) /
        (2 * bernsteinM d i)) • matrixGeomMean
          (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) - 1)))
          (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) + 1)))
    else 0 := by rfl
/-- Interior formula for `matrixGBChoice d P i` when $1 \le i$ and $i + 1 \le d$. -/
theorem matrixGBChoice_of_interior {d i : ℕ} (hi1 : 1 ≤ i) (hid : i + 1 ≤ d) {n : Type*} [Fintype n]
    [DecidableEq n] (P : Matrix n n ℝ[X]) : matrixGBChoice d P i =
    -Real.sqrt (bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) /
      (2 * bernsteinM d i)) • matrixGeomMean
        (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) - 1)))
        (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) + 1))) := by
  simp [matrixGBChoice_def, hi1, hid]
@[simp] theorem matrixGBChoice_zero (d : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ[X]) : matrixGBChoice d P 0 = 0 := by
  simp [matrixGBChoice_def]
@[simp] theorem matrixGBChoice_self (d : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ[X]) : matrixGBChoice d P d = 0 := by
  simp [matrixGBChoice_def]
private lemma isSymm_matrixGBChoice (d : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ[X]) (i : ℕ) : (matrixGBChoice d P i).IsSymm := by
  rw [matrixGBChoice_def]; split_ifs
  · exact (isSymm_matrixGeomMean (posSemidef_matrixPosPart _)
      (posSemidef_matrixPosPart _)).smul _
  · simp
private lemma two_smul_matrixGBChoice_of_interior {d i : ℕ} (hi1 : 1 ≤ i) (hid : i + 1 ≤ d)
    {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ[X]) :
    (2 : ℝ) • matrixGBChoice d P i = -Real.sqrt (2 * bernsteinW d ((i : ℤ) - 1) *
      bernsteinW d ((i : ℤ) + 1) / bernsteinM d i) • matrixGeomMean
        (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) - 1)))
        (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) + 1))) := by
  rw [matrixGBChoice_of_interior hi1 hid, smul_smul]; congr 1
  rw [mul_neg, neg_inj, show (2 : ℝ) * Real.sqrt
      (bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) / (2 * bernsteinM d i)) = Real.sqrt
      (4 * (bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) / (2 * bernsteinM d i))) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
  congr 1; rw [← mul_div_assoc, div_mul_eq_div_div]; ring
private lemma two_smul_matrixGBChoice_nonpos (d : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ[X]) (i : ℕ) : (2 : ℝ) • matrixGBChoice d P i ≤ 0 := by
  rw [matrixGBChoice_def]; split_ifs
  · rw [smul_smul, mul_neg, neg_smul]; exact neg_nonpos.mpr (nonneg_iff_posSemidef.mpr
      ((posSemidef_matrixGeomMean (posSemidef_matrixPosPart _)
        (posSemidef_matrixPosPart _)).smul (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))
  · rw [smul_zero]
/-- Geometric Bernstein polynomial matrix set $\mathcal{GB}_d^n$, guarded at endpoints $i = 0$ and
$i = d$ via `(2 : ℝ) • matrixGBChoice`. -/
def matrixGB (d : ℕ) (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℝ[X]) :=
  {P | IsPolyMatrixDegreeLE d P ∧
    ∀ i : Fin (d + 1), (2 : ℝ) • matrixGBChoice d P i.1 ≤ matrixBernsteinCoeff d P i.1}
lemma matrixGB_def (d : ℕ) (n : Type*) [Fintype n] [DecidableEq n] : matrixGB d n =
    {P | IsPolyMatrixDegreeLE d P ∧
      ∀ i : Fin (d + 1), (2 : ℝ) • matrixGBChoice d P i.1 ≤ matrixBernsteinCoeff d P i.1} := by
  rfl
@[simp, grind =] theorem mem_matrixGB_iff {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ[X]} : P ∈ matrixGB d n ↔ IsPolyMatrixDegreeLE d P ∧
      ∀ i : Fin (d + 1), (2 : ℝ) • matrixGBChoice d P i.1 ≤ matrixBernsteinCoeff d P i.1 := by
  rfl
/-- Endpoint-and-interior characterization of $\mathcal{GB}_d^n$ ($P_0, P_d \succeq 0$ and the
guarded interior geometric-mean Loewner inequalities for $1 \le i \le d - 1$). -/
theorem mem_matrixGB_iff_endpoints_and_interior {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ[X]} : P ∈ matrixGB d n ↔ IsPolyMatrixDegreeLE d P ∧
      (matrixBernsteinCoeff d P 0).PosSemidef ∧ (matrixBernsteinCoeff d P d).PosSemidef ∧
      ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d → -Real.sqrt (2 * bernsteinW d ((i : ℤ) - 1) *
        bernsteinW d ((i : ℤ) + 1) / bernsteinM d i) • matrixGeomMean
          (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) - 1)))
          (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) + 1))) ≤
        matrixBernsteinCoeff d P i := by
  refine ⟨fun ⟨hdeg, hgb⟩ ↦ ⟨hdeg, ?_, ?_, fun i hi1 hid ↦ ?_⟩,
    fun ⟨hdeg, h0, hd, hint⟩ ↦ ⟨hdeg, fun ⟨i, hi⟩ ↦ ?_⟩⟩
  · have h := hgb ⟨0, Nat.succ_pos d⟩; dsimp only at h
    rwa [matrixGBChoice_zero, smul_zero, Int.ofNat_zero, nonneg_iff_posSemidef] at h
  · have h := hgb ⟨d, Nat.lt_succ_self d⟩; dsimp only at h
    rwa [matrixGBChoice_self, smul_zero, nonneg_iff_posSemidef] at h
  · have h := hgb ⟨i, by omega⟩; dsimp only at h
    rwa [two_smul_matrixGBChoice_of_interior hi1 hid] at h
  · dsimp only; rcases (by omega : i = 0 ∨ i = d ∨ (1 ≤ i ∧ i + 1 ≤ d)) with rfl | rfl | ⟨hi1, hid⟩
    · rw [matrixGBChoice_zero, smul_zero, Int.ofNat_zero]; exact nonneg_iff_posSemidef.mpr h0
    · rw [matrixGBChoice_self, smul_zero]; exact nonneg_iff_posSemidef.mpr hd
    · rw [two_smul_matrixGBChoice_of_interior hi1 hid]; exact hint i hi1 hid

/-! ### 5. Inclusion Hierarchy, `Fin 2` Counterexample, Sharp Repairs, and `Fin 1` Bridge -/

/-- Unconditional inclusion $\mathcal{NB}_d^n \subseteq \mathcal{GB}_d^n$. -/
theorem matrixNB_subset_matrixGB (d : ℕ) (n : Type*) [Fintype n] [DecidableEq n] :
    matrixNB d n ⊆ matrixGB d n := fun _ ⟨hdeg, hcoeff⟩ ↦ ⟨hdeg, fun i ↦
  (two_smul_matrixGBChoice_nonpos d _ i.1).trans (nonneg_iff_posSemidef.mpr (hcoeff i))⟩
private lemma bernsteinW_three (k : ℤ) : bernsteinW 3 k = 1 := by
  rw [bernsteinW_def, ite_eq_right_iff]; omega
private lemma posSemidef_fin_two_of_det_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hM) fun v ↦ ?_
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, mulVec]; rw [hM.apply 0 1]
  rcases eq_or_lt_of_le h00 with h0 | hpos
  · rw [← h0, show M 0 1 = 0 by nlinarith [sq_nonneg (M 0 1)]]; nlinarith [sq_nonneg (v 1)]
  · exact nonneg_of_mul_nonneg_right
      (by nlinarith [sq_nonneg (M 0 0 * v 0 + M 0 1 * v 1), mul_nonneg hdet (sq_nonneg (v 1))]) hpos
/-- Counterexample to $\mathcal{GB}_3^2 \subseteq \mathcal{P}_3^2$: a rational cubic polynomial
matrix $P \in \mathcal{GB}_3^2$ over `Fin 2` has $\det P(1 / 5) = -386893 / 1953125 < 0$. -/
theorem exists_mem_matrixGB_not_mem_matrixP :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ[X], P ∈ matrixGB 3 (Fin 2) ∧ P ∉ matrixP 3 (Fin 2) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![1, 1], ![1, 1]]
  let K : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![1, -1], ![-1, 1]]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 16, 3 / 16]
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := (108 : ℝ) • J - (49 / 100 : ℝ) • K
  let P₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, -23 / 10]
  let Pc : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := ![P₀, P₁, P₂, 1]; let P := polyMatrixOfBernstein 3 Pc
  have hsymm : ∀ j : Fin 4, (Pc j).IsSymm := fun j ↦ by
    fin_cases j <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Pc, P₀, P₁, P₂, J, K])
  have hP0_psd : P₀.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP1_herm : P₁.IsHermitian := isHermitian_iff_isSymm.mpr (hsymm 1)
  have hP2_herm : P₂.IsHermitian := isHermitian_iff_isSymm.mpr (hsymm 2)
  have hP1_pos : matrixPosPart P₁ = (108 : ℝ) • J := by
    rw [matrixPosPart_of_isHermitian hP1_herm]
    let e₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    let e₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -1]
    have hp₁ := hP1_herm.toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul (x := e₁) (μ := 108)
      (by ext r; fin_cases r <;> (simp [toEuclideanLin, toLpLin_apply, P₁, J, K, e₁]; norm_num))
    have hp₂ := hP1_herm.toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul (x := e₂)
      (μ := -49 / 100) (by ext r; fin_cases r <;>
        (simp [toEuclideanLin, toLpLin_apply, P₁, J, K, e₂]; norm_num))
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hp₁ hp₂; norm_num at hp₁
    rw [max_eq_right (by change (-49 / 100 : ℝ) ≤ 0; norm_num), zero_smul] at hp₂
    refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    conv_lhs => rw [show v = ((v 0 + v 1) / 2) • e₁ + ((v 0 - v 1) / 2) • e₂ by
      ext r; fin_cases r <;> (simp [e₁, e₂]; ring)]
    rw [map_add, map_smul, map_smul, hp₁, hp₂, smul_zero, add_zero]; ext r; fin_cases r <;>
      (simp [toEuclideanLin, toLpLin_apply, J, e₁, Matrix.vecHead, Matrix.vecTail]; ring)
  have hP2_pos : matrixPosPart P₂ = Matrix.diagonal ![4, 0] := by
    rw [matrixPosPart_of_isHermitian hP2_herm, hP2_herm.posSemidefPart_diagonal ![4, -23 / 10]]
    ext r s; fin_cases r <;> fin_cases s <;> norm_num
  have hsqrt_scale : Real.sqrt (2 * (1 : ℝ) * 1 / (3 / 2)) = 2 / Real.sqrt 3 := by
    rw [show 2 * (1 : ℝ) * 1 / (3 / 2) = 2 ^ 2 / 3 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc0 : matrixBernsteinCoeff 3 P 0 = P₀ := matrixBernsteinCoeff_polyMatrixOfBernstein 3 Pc 0
  have hc1 : matrixBernsteinCoeff 3 P 1 = P₁ := matrixBernsteinCoeff_polyMatrixOfBernstein 3 Pc 1
  have hc2 : matrixBernsteinCoeff 3 P 2 = P₂ := matrixBernsteinCoeff_polyMatrixOfBernstein 3 Pc 2
  have hc3 : matrixBernsteinCoeff 3 P 3 = 1 := matrixBernsteinCoeff_polyMatrixOfBernstein 3 Pc 3
  refine ⟨P, mem_matrixGB_iff_endpoints_and_interior.mpr
    ⟨isPolyMatrixDegreeLE_polyMatrixOfBernstein 3 hsymm, hc0 ▸ hP0_psd,
      by simpa only [Nat.cast_ofNat, hc3] using PosSemidef.one, fun i hi1 hid ↦ ?_⟩, fun hmem ↦ ?_⟩
  · rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · simp only [Nat.cast_one, sub_self, bernsteinW_three, bernsteinM_three_one, hsqrt_scale]
      rw [hc0, hc1, show (1 : ℤ) + 1 = 2 by rfl, hc2, matrixPosPart_of_posSemidef hP0_psd, hP2_pos,
        show matrixGeomMean P₀ (Matrix.diagonal ![4, 0]) = Matrix.diagonal ![Real.sqrt 3 / 2, 0] by
          rw [matrixGeomMean_diag (fun r ↦ by fin_cases r <;> norm_num)
            (fun r ↦ by fin_cases r <;> norm_num)]; congr 1; ext r; fin_cases r
          · simp only [Fin.zero_eta, cons_val_zero]; rw [show (3 / 16 : ℝ) * 4 = 3 / 2 ^ 2 by
              norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
          · simp,
        show -(2 / Real.sqrt 3) • Matrix.diagonal ![Real.sqrt 3 / 2, 0] = Matrix.diagonal ![-1, 0]
          by ext r s; fin_cases r <;> fin_cases s <;> simp [hsqrt3_ne], Matrix.le_iff]
      refine posSemidef_fin_two_of_det_nonneg (by ext r s; fin_cases r <;> fin_cases s <;>
        simp [P₁, J, K]) ?_ ?_ ?_ <;> (simp [P₁, J, K]; norm_num)
    · simp only [Nat.cast_ofNat, bernsteinW_three, bernsteinM_three_two, hsqrt_scale]
      rw [show (2 : ℤ) - 1 = 1 by rfl, show (2 : ℤ) + 1 = 3 by rfl, hc1, hc2, hc3, hP1_pos,
        matrixPosPart_of_posSemidef PosSemidef.one]
      have hJ_psd : J.PosSemidef := posSemidef_fin_two_of_det_nonneg
        (by ext r s; fin_cases r <;> fin_cases s <;> simp [J])
        (by simp [J]) (by simp [J]) (by simp [J]; norm_num)
      have hJ_le : (1 : ℝ) • J ≤ 1 := by
        rw [one_smul, Matrix.le_iff]; refine posSemidef_fin_two_of_det_nonneg
          (by ext r s; fin_cases r <;> fin_cases s <;> simp [J]) ?_ ?_ ?_ <;> (simp [J]; norm_num)
      have hgm_ge : (6 * Real.sqrt 3) • J ≤ matrixGeomMean ((108 : ℝ) • J) 1 := by
        have hmono := matrixGeomMean_mono (hJ_psd.smul (by norm_num : (0 : ℝ) ≤ 108))
          (hJ_psd.smul zero_le_one) le_rfl hJ_le
        rwa [matrixGeomMean_smul hJ_psd hJ_psd (by norm_num) zero_le_one,
          matrixGeomMean_self hJ_psd, show Real.sqrt (108 * 1) = 6 * Real.sqrt 3 by
            rw [show (108 : ℝ) * 1 = 6 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]] at hmono
      have hscale_le : -(2 / Real.sqrt 3) • matrixGeomMean ((108 : ℝ) • J) 1 ≤
          -(2 / Real.sqrt 3) • ((6 * Real.sqrt 3) • J) :=
        Matrix.le_iff.mpr ((show -(2 / Real.sqrt 3) • ((6 * Real.sqrt 3) • J) -
            -(2 / Real.sqrt 3) • matrixGeomMean ((108 : ℝ) • J) 1 =
          (2 / Real.sqrt 3) • (matrixGeomMean ((108 : ℝ) • J) 1 - (6 * Real.sqrt 3) • J) by
            rw [smul_sub, neg_smul, neg_smul]; abel) ▸
          (Matrix.le_iff.mp hgm_ge).smul (a := 2 / Real.sqrt 3) (by positivity))
      refine hscale_le.trans ?_; rw [smul_smul, show -(2 / Real.sqrt 3) * (6 * Real.sqrt 3) = -12 by
        field_simp [hsqrt3_ne]; norm_num, Matrix.le_iff]
      refine posSemidef_fin_two_of_det_nonneg (by ext r s; fin_cases r <;> fin_cases s <;>
        simp [P₂, J]) ?_ ?_ ?_ <;> (simp [P₂, J]; norm_num)
  · have hdet_nn := (hmem.2 (1 / 5) ⟨by norm_num, by norm_num⟩).det_nonneg
    rw [show evalPolyMatrix P (1 / 5) =
        Matrix.of ![![66031 / 3125, 65094 / 3125], ![65094 / 3125, 64141 / 3125]] by
      rw [evalPolyMatrix_polyMatrixOfBernstein, Fin.sum_univ_four]; have hv3 : (3 : Fin 4).1 = 3 :=
        rfl; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, bernsteinPolynomial_three_zero,
        bernsteinPolynomial_three_one, bernsteinPolynomial_three_two,
        bernsteinPolynomial_three_three]
      ext r s; fin_cases r <;> fin_cases s <;> (simp [Pc, P₀, P₁, P₂, J, K]; norm_num),
      det_fin_two_of] at hdet_nn; norm_num at hdet_nn
/-- For degrees $d \le 2$, $\mathcal{GB}_d^n \subseteq \mathcal{P}_d^n$ holds unconditionally. -/
theorem matrixGB_subset_matrixP_of_le_two {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    (hd : d ≤ 2) : matrixGB d n ⊆ matrixP d n := by
  intro P hP; obtain ⟨hdeg, hP0, hPd, hint⟩ := mem_matrixGB_iff_endpoints_and_interior.mp hP
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · exact matrixNB_subset_matrixP 0 n ⟨hdeg, fun i ↦ by fin_cases i; exact hP0⟩
  · exact matrixNB_subset_matrixP 1 n ⟨hdeg, fun i ↦ by fin_cases i; exacts [hP0, hPd]⟩
  · refine ⟨hdeg, fun x hx ↦ ?_⟩
    have hP2 : (matrixBernsteinCoeff 2 P 2).PosSemidef := hPd; have h1 := hint 1 le_rfl le_rfl
    simp only [Nat.cast_one, sub_self, show bernsteinW 2 0 = 1 by simp [bernsteinW_def],
      show (1 : ℤ) + 1 = 2 by rfl, show bernsteinW 2 2 = 1 by simp [bernsteinW_def],
      show bernsteinM 2 1 = 2 by norm_num [bernsteinM_def],
      matrixPosPart_of_posSemidef hP0, matrixPosPart_of_posSemidef hP2] at h1
    rw [show Real.sqrt (2 * (1 : ℝ) * 1 / 2) = 1 by norm_num, neg_one_smul] at h1
    set G := matrixGeomMean (matrixBernsteinCoeff 2 P 0) (matrixBernsteinCoeff 2 P 2)
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_evalPolyMatrix hdeg.1 x) fun v ↦ ?_
    have hz := (fromBlocks_neg_matrixGeomMean_posSemidef hP0 hP2).dotProduct_mulVec_nonneg
      (Sum.elim ((1 - x) • v) (x • v))
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] at hz ⊢
    rw [sumElim_dotProduct, dotProduct_add, dotProduct_add] at hz
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, neg_mulVec, dotProduct_neg,
      smul_eq_mul] at hz
    have hdiff_nn : 0 ≤ v ⬝ᵥ ((matrixBernsteinCoeff 2 P 1 - (-G)) *ᵥ v) := by
      simpa only [star_trivial] using (Matrix.le_iff.mp h1).dotProduct_mulVec_nonneg v
    simp only [sub_neg_eq_add, add_mulVec, dotProduct_add] at hdiff_nn
    rw [evalPolyMatrix_eq_sum_matrixBernsteinCoeff hdeg x, Fin.sum_univ_three]
    have hv2 : (2 : Fin 3).1 = 2 := rfl
    simp only [Fin.val_zero, Fin.val_one, hv2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      show (bernsteinPolynomial ℝ 2 0).eval x = (1 - x) ^ 2 by simp [bernsteinPolynomial],
      show (bernsteinPolynomial ℝ 2 1).eval x = 2 * x * (1 - x) by simp [bernsteinPolynomial],
      show (bernsteinPolynomial ℝ 2 2).eval x = x ^ 2 by simp [bernsteinPolynomial],
      add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_nonneg (show 0 ≤ 2 * x * (1 - x) by nlinarith [hx.1, hx.2]) hdiff_nn]
/-- Repaired Geometric Bernstein set $\mathcal{GB}_{d,\mathrm{rep}}^n$ bounding $P_i - (P_i)_+$,
guarded at endpoints $i = 0$ and $i = d$ via `(2 : ℝ) • matrixGBChoice`. -/
def matrixGBRepaired (d : ℕ) (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℝ[X]) :=
  {P | IsPolyMatrixDegreeLE d P ∧ ∀ i : Fin (d + 1), (2 : ℝ) • matrixGBChoice d P i.1 ≤
    matrixBernsteinCoeff d P i.1 - matrixPosPart (matrixBernsteinCoeff d P i.1)}
lemma matrixGBRepaired_def (d : ℕ) (n : Type*) [Fintype n] [DecidableEq n] :
    matrixGBRepaired d n = {P | IsPolyMatrixDegreeLE d P ∧ ∀ i : Fin (d + 1),
      (2 : ℝ) • matrixGBChoice d P i.1 ≤
        matrixBernsteinCoeff d P i.1 - matrixPosPart (matrixBernsteinCoeff d P i.1)} := by rfl
@[simp, grind =] theorem mem_matrixGBRepaired_iff {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ[X]} : P ∈ matrixGBRepaired d n ↔ IsPolyMatrixDegreeLE d P ∧
      ∀ i : Fin (d + 1), (2 : ℝ) • matrixGBChoice d P i.1 ≤
        matrixBernsteinCoeff d P i.1 - matrixPosPart (matrixBernsteinCoeff d P i.1) := by rfl
/-- Endpoint-and-interior characterization of $\mathcal{GB}_{d,\mathrm{rep}}^n$
($P_0, P_d \succeq 0$ and guarded interior inequalities $1 \le i \le d - 1$). -/
theorem mem_matrixGBRepaired_iff_endpoints_and_interior {d : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] {P : Matrix n n ℝ[X]} : P ∈ matrixGBRepaired d n ↔ IsPolyMatrixDegreeLE d P ∧
      (matrixBernsteinCoeff d P 0).PosSemidef ∧ (matrixBernsteinCoeff d P d).PosSemidef ∧
      ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d → -Real.sqrt (2 * bernsteinW d ((i : ℤ) - 1) *
        bernsteinW d ((i : ℤ) + 1) / bernsteinM d i) • matrixGeomMean
          (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) - 1)))
          (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) + 1))) ≤
        matrixBernsteinCoeff d P i - matrixPosPart (matrixBernsteinCoeff d P i) := by
  have hsub (M : Matrix n n ℝ) (hM : M.IsHermitian) : (0 ≤ M - matrixPosPart M) ↔ M.PosSemidef := by
    refine ⟨fun hle ↦ ?_, fun hpsd ↦ by rw [matrixPosPart_of_posSemidef hpsd, sub_self]⟩
    rw [matrixPosPart_of_isHermitian hM, sub_nonneg] at hle
    have hge : M ≤ hM.posSemidefPart := by
      rw [← sub_nonneg, hM.posSemidefPart_sub_self]
      exact nonneg_iff_posSemidef.mpr hM.neg.posSemidef_posSemidefPart
    exact hM.posSemidefPart_eq_self_iff.mp (le_antisymm hle hge)
  refine ⟨fun ⟨hdeg, hrep⟩ ↦ ⟨hdeg, ?_, ?_, fun i hi1 hid ↦ ?_⟩,
    fun ⟨hdeg, h0, hd, hint⟩ ↦ ⟨hdeg, fun ⟨i, hi⟩ ↦ ?_⟩⟩
  · have h := hrep ⟨0, Nat.succ_pos d⟩; dsimp only at h
    rw [matrixGBChoice_zero, smul_zero, Int.ofNat_zero] at h
    exact (hsub _ (isHermitian_matrixBernsteinCoeff d hdeg.1 0)).mp h
  · have h := hrep ⟨d, Nat.lt_succ_self d⟩; dsimp only at h
    rw [matrixGBChoice_self, smul_zero] at h
    exact (hsub _ (isHermitian_matrixBernsteinCoeff d hdeg.1 d)).mp h
  · have h := hrep ⟨i, by omega⟩; dsimp only at h
    rwa [two_smul_matrixGBChoice_of_interior hi1 hid] at h
  · dsimp only
    rcases (by omega : i = 0 ∨ i = d ∨ (1 ≤ i ∧ i + 1 ≤ d)) with rfl | hid_eq | ⟨hi1, hid⟩
    · rw [matrixGBChoice_zero, smul_zero, Int.ofNat_zero]
      exact (hsub _ (isHermitian_matrixBernsteinCoeff d hdeg.1 0)).mpr h0
    · rw [hid_eq, matrixGBChoice_self, smul_zero]
      exact (hsub _ (isHermitian_matrixBernsteinCoeff d hdeg.1 d)).mpr hd
    · rw [two_smul_matrixGBChoice_of_interior hi1 hid]; exact hint i hi1 hid
/-- Inclusion $\mathcal{NB}_d^n \subseteq \mathcal{GB}_{d,\mathrm{rep}}^n$ for all $d$ and $n$. -/
theorem matrixNB_subset_matrixGBRepaired (d : ℕ) (n : Type*) [Fintype n] [DecidableEq n] :
    matrixNB d n ⊆ matrixGBRepaired d n := by
  rintro P ⟨hdeg, hcoeff⟩; refine ⟨hdeg, fun i ↦ ?_⟩
  rw [matrixPosPart_of_posSemidef (hcoeff i), sub_self]
  exact two_smul_matrixGBChoice_nonpos d P i.1
/-- Inclusion $\mathcal{GB}_{d,\mathrm{rep}}^n \subseteq \mathcal{GB}_d^n$ for all $d$ and $n$. -/
theorem matrixGBRepaired_subset_matrixGB (d : ℕ) (n : Type*) [Fintype n] [DecidableEq n] :
    matrixGBRepaired d n ⊆ matrixGB d n := by
  rintro P ⟨hdeg, hrep⟩; exact ⟨hdeg, fun i ↦ (hrep i).trans
    (sub_le_self _ (nonneg_iff_posSemidef.mpr (posSemidef_matrixPosPart _)))⟩
/-- Inclusion $\mathcal{GB}_{d,\mathrm{rep}}^n \subseteq \mathcal{P}_d^n$ for all $d$ and $n$. -/
theorem matrixGBRepaired_subset_matrixP (d : ℕ) (n : Type*) [Fintype n] [DecidableEq n] :
    matrixGBRepaired d n ⊆ matrixP d n := by
  intro P hP; rcases le_or_gt d 2 with hd2 | hd3
  · exact matrixGB_subset_matrixP_of_le_two hd2 (matrixGBRepaired_subset_matrixGB d n hP)
  · let C : ℤ → Matrix n n ℝ := fun k ↦ if 0 ≤ k ∧ k ≤ d then matrixGBChoice d P k.toNat else 0
    have hC_nat : ∀ k : ℕ, k ≤ d → C (k : ℤ) = matrixGBChoice d P k := fun k hk ↦ by simp [C, hk]
    refine mem_matrixP_of_fromBlocks_posSemidef hd3 hP.1 C
      (by simpa [matrixGBChoice_zero] using hC_nat 0 (Nat.zero_le d))
      (by simpa [matrixGBChoice_self] using hC_nat d le_rfl) fun i hi1 hid ↦ ?_
    have h_diag_ge : ∀ k : Fin (d + 1), matrixPosPart (matrixBernsteinCoeff d P k.1) ≤
        matrixBernsteinCoeff d P k.1 - C k.1 - (C k.1)ᵀ := fun k ↦ by
      rw [hC_nat k.1 (Nat.lt_succ_iff.mp k.2), (isSymm_matrixGBChoice d P k.1).eq,
        show matrixBernsteinCoeff d P k.1 - matrixGBChoice d P k.1 - matrixGBChoice d P k.1 =
          matrixBernsteinCoeff d P k.1 - (2 : ℝ) • matrixGBChoice d P k.1 by rw [two_smul]; abel]
      exact le_sub_comm.mp (hP.2 k)
    have hm : 0 < bernsteinM d i := bernsteinM_pos hi1 hid
    have hw : 0 < bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) :=
      mul_pos (bernsteinW_pos d _) (bernsteinW_pos d _)
    rw [show (C i)ᵀ = C i by rw [hC_nat i (by omega)]; exact (isSymm_matrixGBChoice d P i).eq,
      show Real.sqrt (2 * bernsteinM d i / (bernsteinW d ((i : ℤ) - 1) *
          bernsteinW d ((i : ℤ) + 1))) • C i =
        -matrixGeomMean (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) - 1)))
          (matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) + 1))) by
        rw [hC_nat i (by omega), matrixGBChoice_of_interior hi1 hid, smul_smul, mul_neg, neg_smul,
          ← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hw.ne',
          div_self (by positivity : 2 * bernsteinM d i ≠ 0), Real.sqrt_one, one_smul]]
    set A₁ := matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) - 1))
    set A₂ := matrixPosPart (matrixBernsteinCoeff d P ((i : ℤ) + 1))
    set B₁ := matrixBernsteinCoeff d P ((i : ℤ) - 1) - C ((i : ℤ) - 1) - (C ((i : ℤ) - 1))ᵀ
    set B₂ := matrixBernsteinCoeff d P ((i : ℤ) + 1) - C ((i : ℤ) + 1) - (C ((i : ℤ) + 1))ᵀ
    have hd₁ : (B₁ - A₁).PosSemidef := Matrix.le_iff.mp (by
      simpa [A₁, B₁, show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega] using
        h_diag_ge ⟨i - 1, by omega⟩)
    have hd₂ : (B₂ - A₂).PosSemidef := Matrix.le_iff.mp (by
      simpa [A₂, B₂, show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] using
        h_diag_ge ⟨i + 1, by omega⟩)
    have hrem₁ : (fromBlocks (B₁ - A₁) (0 : Matrix n n ℝ) 0 0).PosSemidef := by
      simpa [matrixGeomMean_zero_right hd₁] using
        fromBlocks_neg_matrixGeomMean_posSemidef hd₁ PosSemidef.zero
    have hrem₂ : (fromBlocks (0 : Matrix n n ℝ) 0 0 (B₂ - A₂)).PosSemidef := by
      simpa [matrixGeomMean_zero_left hd₂] using
        fromBlocks_neg_matrixGeomMean_posSemidef PosSemidef.zero hd₂
    exact (show fromBlocks B₁ (-matrixGeomMean A₁ A₂) (-matrixGeomMean A₁ A₂) B₂ =
        fromBlocks A₁ (-matrixGeomMean A₁ A₂) (-matrixGeomMean A₁ A₂) A₂ +
          (fromBlocks (B₁ - A₁) 0 0 0 + fromBlocks 0 0 0 (B₂ - A₂)) by simp [fromBlocks_add]) ▸
      (fromBlocks_neg_matrixGeomMean_posSemidef (posSemidef_matrixPosPart _)
        (posSemidef_matrixPosPart _)).add (hrem₁.add hrem₂)
private lemma mem_matrixGBRepaired_of_mem_matrixGB_of_semidef {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] {P : Matrix n n ℝ[X]} (hP : P ∈ matrixGB d n) (hsemi :
      ∀ i : Fin (d + 1), (matrixBernsteinCoeff d P i.1).PosSemidef ∨
        (-matrixBernsteinCoeff d P i.1).PosSemidef) : P ∈ matrixGBRepaired d n := by
  refine ⟨hP.1, fun i ↦ ?_⟩; rcases hsemi i with hpos | hneg
  · rw [matrixPosPart_of_posSemidef hpos, sub_self]; exact two_smul_matrixGBChoice_nonpos d P i.1
  · rw [matrixPosPart_eq_zero_of_neg_posSemidef hneg, sub_zero]; exact hP.2 i
/-- Semidefinite-coefficient repair: if $P \in \mathcal{GB}_d^n$ and every $P_i$ is positive or
negative semidefinite, then $P \in \mathcal{P}_d^n$. -/
theorem mem_matrixP_of_mem_matrixGB_of_semidef {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ[X]} (hP : P ∈ matrixGB d n) (hsemi : ∀ i : Fin (d + 1),
      (matrixBernsteinCoeff d P i.1).PosSemidef ∨ (-matrixBernsteinCoeff d P i.1).PosSemidef) :
    P ∈ matrixP d n :=
  matrixGBRepaired_subset_matrixP d n (mem_matrixGBRepaired_of_mem_matrixGB_of_semidef hP hsemi)
private lemma posSemidef_of_subsingleton_nonneg {n : Type*} [Subsingleton n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (hnn : ∀ r, 0 ≤ M r r) : M.PosSemidef := by
  classical cases nonempty_fintype n; rcases isEmpty_or_nonempty n with _ | ⟨⟨r₀⟩⟩
  · exact (Subsingleton.elim M 0) ▸ PosSemidef.zero
  · refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun v ↦ ?_
    simp only [star_trivial, dotProduct, mulVec, show (Finset.univ : Finset n) = {r₀} by
      ext r; simp [Subsingleton.elim r r₀], Finset.sum_singleton]
    nlinarith [hnn r₀, sq_nonneg (v r₀)]
private lemma posSemidef_or_neg_posSemidef_of_subsingleton {n : Type*} [Subsingleton n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : A.PosSemidef ∨ (-A).PosSemidef := by
  have hherm : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rcases isEmpty_or_nonempty n with _ | ⟨⟨r₀⟩⟩
  · exact Or.inl (posSemidef_of_subsingleton_nonneg hherm fun r ↦ isEmptyElim r)
  · rcases le_total 0 (A r₀ r₀) with hge | hle
    · exact Or.inl (posSemidef_of_subsingleton_nonneg hherm fun r ↦ by
        simpa [Subsingleton.elim r r₀] using hge)
    · exact Or.inr (posSemidef_of_subsingleton_nonneg hherm.neg fun r ↦ by
        simpa [Subsingleton.elim r r₀] using hle)
/-- On any subsingleton index type $n$, `matrixGB d n ⊆ matrixP d n`. -/
theorem matrixGB_subset_matrixP_of_subsingleton {n : Type*} [Fintype n] [DecidableEq n]
    [Subsingleton n] (d : ℕ) : matrixGB d n ⊆ matrixP d n :=
  fun _ hP ↦ mem_matrixP_of_mem_matrixGB_of_semidef hP fun i ↦
    posSemidef_or_neg_posSemidef_of_subsingleton (isSymm_matrixBernsteinCoeff d hP.1.1 i.1)
/-- Over `Fin 1`, `matrixGBRepaired d (Fin 1) = matrixGB d (Fin 1)`. -/
theorem matrixGBRepaired_fin_one_eq (d : ℕ) : matrixGBRepaired d (Fin 1) = matrixGB d (Fin 1) :=
  Set.Subset.antisymm (matrixGBRepaired_subset_matrixGB d (Fin 1)) fun _ hP ↦
    mem_matrixGBRepaired_of_mem_matrixGB_of_semidef hP fun i ↦
      posSemidef_or_neg_posSemidef_of_subsingleton (isSymm_matrixBernsteinCoeff d hP.1.1 i.1)
/-- Strict inclusion $\mathcal{NB}_3^2 \subset \mathcal{GB}_{3,\mathrm{rep}}^2$ over `Fin 2`,
witnessed on $P_1 = \mathrm{diag}(1, -1)$ and $P_0 = P_2 = P_3 = I_2$. -/
theorem matrixNB_ssubset_matrixGBRepaired_fin_two :
    matrixNB 3 (Fin 2) ⊂ matrixGBRepaired 3 (Fin 2) := by
  refine ⟨matrixNB_subset_matrixGBRepaired 3 (Fin 2), fun hsub ↦ ?_⟩
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let Pc : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := ![1, P₁, 1, 1]; let P := polyMatrixOfBernstein 3 Pc
  have hsymm : ∀ j : Fin 4, (Pc j).IsSymm := fun j ↦ by
    fin_cases j <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Pc, P₁])
  have hc0 : matrixBernsteinCoeff 3 P 0 = 1 := matrixBernsteinCoeff_polyMatrixOfBernstein 3 Pc 0
  have hc1 : matrixBernsteinCoeff 3 P 1 = P₁ := matrixBernsteinCoeff_polyMatrixOfBernstein 3 Pc 1
  have hc2 : matrixBernsteinCoeff 3 P 2 = 1 := matrixBernsteinCoeff_polyMatrixOfBernstein 3 Pc 2
  have hc3 : matrixBernsteinCoeff 3 P 3 = 1 := matrixBernsteinCoeff_polyMatrixOfBernstein 3 Pc 3
  have hrep : P ∈ matrixGBRepaired 3 (Fin 2) := by
    refine ⟨isPolyMatrixDegreeLE_polyMatrixOfBernstein 3 hsymm, fun i ↦ ?_⟩
    fin_cases i <;> dsimp only
    · rw [matrixGBChoice_zero, smul_zero, Int.ofNat_zero,
        hc0, matrixPosPart_of_posSemidef PosSemidef.one, sub_self]
    · have hP1_herm : P₁.IsHermitian := isHermitian_iff_isSymm.mpr (hsymm 1)
      rw [two_smul_matrixGBChoice_of_interior (d := 3) (i := 1) le_rfl (by omega)]
      simp only [Nat.cast_one, sub_self, show (1 : ℤ) + 1 = 2 by rfl, hc0, hc1, hc2,
        bernsteinW_three, bernsteinM_three_one, matrixPosPart_of_posSemidef PosSemidef.one,
        matrixGeomMean_one_one, show matrixPosPart P₁ = Matrix.diagonal ![1, 0] by
          rw [matrixPosPart_of_isHermitian hP1_herm, hP1_herm.posSemidefPart_diagonal ![1, -1]]
          ext r s; fin_cases r <;> fin_cases s <;> norm_num, Matrix.le_iff]
      set s := Real.sqrt (2 * 1 * 1 / (3 / 2))
      have hge1 : (1 : ℝ) ≤ s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      refine posSemidef_fin_two_of_det_nonneg
        (by ext r t; fin_cases r <;> fin_cases t <;> simp [P₁]) ?_ ?_ ?_ <;> (simp [P₁]; nlinarith)
    · rw [Nat.cast_ofNat, hc2, matrixPosPart_of_posSemidef PosSemidef.one, sub_self]
      exact two_smul_matrixGBChoice_nonpos 3 P 2
    · rw [matrixGBChoice_self, smul_zero, Nat.cast_ofNat,
        hc3, matrixPosPart_of_posSemidef PosSemidef.one, sub_self]
  have h1_psd : P₁.PosSemidef := by
    have h := (hsub hrep).2 1; rwa [matrixBernsteinCoeff_polyMatrixOfBernstein 3 Pc 1] at h
  have hdiag11 : 0 ≤ P₁ 1 1 := h1_psd.diag_nonneg; norm_num [P₁] at hdiag11
private lemma fin_one_posSemidef_iff (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.PosSemidef ↔ 0 ≤ M 0 0 := by
  refine ⟨fun hM ↦ by simpa using hM.diag_nonneg (i := (0 : Fin 1)), fun h0 ↦ ?_⟩
  exact posSemidef_of_subsingleton_nonneg
    (isHermitian_iff_isSymm.mpr (by ext r s; fin_cases r; fin_cases s; rfl))
    fun r ↦ by simpa [Fin.eq_zero r] using h0
private lemma fin_one_le_iff (A B : Matrix (Fin 1) (Fin 1) ℝ) : A ≤ B ↔ A 0 0 ≤ B 0 0 := by
  rw [Matrix.le_iff, fin_one_posSemidef_iff]
  change 0 ≤ B 0 0 - A 0 0 ↔ A 0 0 ≤ B 0 0
  exact sub_nonneg
/-- Specialization $\mathcal{P}_d^1 \leftrightarrow \mathcal{P}_d$ for $1 \times 1$ polynomial
matrices. -/
theorem mem_matrixP_fin_one_iff {d : ℕ} {P : Matrix (Fin 1) (Fin 1) ℝ[X]} :
    P ∈ matrixP d (Fin 1) ↔ P 0 0 ∈ polyP d := by
  rw [mem_matrixP_iff, isPolyMatrixDegreeLE_iff, mem_polyP_iff]
  refine ⟨fun ⟨⟨_, hdeg⟩, hpsd⟩ ↦ ⟨hdeg 0 0, fun x hx ↦ ?_⟩, fun ⟨hdeg, hnn⟩ ↦
    ⟨⟨by ext r s; fin_cases r; fin_cases s; rfl, fun r s ↦ by
      fin_cases r; fin_cases s; exact hdeg⟩, fun x hx ↦ (fin_one_posSemidef_iff _).mpr (hnn x hx)⟩⟩
  simpa using (fin_one_posSemidef_iff _).mp (hpsd x hx)
/-- Specialization $\mathcal{NB}_d^1 \leftrightarrow \mathcal{NB}_d$ for $1 \times 1$ polynomial
matrices. -/
theorem mem_matrixNB_fin_one_iff {d : ℕ} {P : Matrix (Fin 1) (Fin 1) ℝ[X]} :
    P ∈ matrixNB d (Fin 1) ↔ P 0 0 ∈ polyNB d := by
  rw [mem_matrixNB_iff, isPolyMatrixDegreeLE_iff, mem_polyNB_iff]
  refine ⟨fun ⟨⟨_, hdeg⟩, hpsd⟩ ↦ ⟨hdeg 0 0, fun i ↦ ?_⟩, fun ⟨hdeg, hnn⟩ ↦
    ⟨⟨by ext r s; fin_cases r; fin_cases s; rfl, fun r s ↦ by
      fin_cases r; fin_cases s; exact hdeg⟩, fun i ↦ (fin_one_posSemidef_iff _).mpr (hnn i)⟩⟩
  simpa using (fin_one_posSemidef_iff _).mp (hpsd i)
/-- At $n = 1$, $2 C_i(P)_{0,0}$ equals the scalar geometric Bernstein choice `scalarGBChoice`. -/
theorem two_smul_matrixGBChoice_fin_one_apply (d : ℕ) (P : Matrix (Fin 1) (Fin 1) ℝ[X])
    (i : ℕ) : ((2 : ℝ) • matrixGBChoice d P i) 0 0 = scalarGBChoice d (P 0 0) i := by
  by_cases hi : 1 ≤ i ∧ i + 1 ≤ d
  · rw [two_smul_matrixGBChoice_of_interior hi.1 hi.2, scalarGBChoice_of_interior hi.1 hi.2]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [matrixGeomMean_fin_one_apply (posSemidef_matrixPosPart _) (posSemidef_matrixPosPart _),
      matrixPosPart_fin_one_apply, matrixPosPart_fin_one_apply, matrixBernsteinCoeff_apply,
      matrixBernsteinCoeff_apply]
    have hm := bernsteinM_pos hi.1 hi.2
    have hw1 := bernsteinW_pos d ((i : ℤ) - 1)
    have hw2 := bernsteinW_pos d ((i : ℤ) + 1)
    rw [show -Real.sqrt (2 * bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) /
        bernsteinM d i) * Real.sqrt ((bernsteinCoeff d (P 0 0) ((i : ℤ) - 1))⁺ *
          (bernsteinCoeff d (P 0 0) ((i : ℤ) + 1))⁺) =
        -Real.sqrt ((2 * bernsteinW d ((i : ℤ) - 1) * bernsteinW d ((i : ℤ) + 1) /
          bernsteinM d i) * ((bernsteinCoeff d (P 0 0) ((i : ℤ) - 1))⁺ *
            (bernsteinCoeff d (P 0 0) ((i : ℤ) + 1))⁺)) by
      rw [neg_mul, ← Real.sqrt_mul (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw1.le)
        hw2.le) hm.le)]]
  · simp only [matrixGBChoice_def, scalarGBChoice_def, hi, ↓reduceIte, smul_zero, Matrix.zero_apply]
/-- Specialization $\mathcal{GB}_d^1 \leftrightarrow \mathcal{GB}_d$ for $1 \times 1$ polynomial
matrices. -/
theorem mem_matrixGB_fin_one_iff {d : ℕ} {P : Matrix (Fin 1) (Fin 1) ℝ[X]} :
    P ∈ matrixGB d (Fin 1) ↔ P 0 0 ∈ polyGB d := by
  rw [mem_matrixGB_iff, isPolyMatrixDegreeLE_iff, mem_polyGB_iff]
  refine ⟨fun ⟨⟨_, hdeg⟩, hgb⟩ ↦ ⟨hdeg 0 0, fun i ↦ ?_⟩, fun ⟨hdeg, hgb⟩ ↦
    ⟨⟨by ext r s; fin_cases r; fin_cases s; rfl, fun r s ↦ by
      fin_cases r; fin_cases s; exact hdeg⟩, fun i ↦ ?_⟩⟩
  · have hi := (fin_one_le_iff _ _).mp (hgb i)
    rwa [two_smul_matrixGBChoice_fin_one_apply, matrixBernsteinCoeff_apply] at hi
  · rw [fin_one_le_iff, two_smul_matrixGBChoice_fin_one_apply, matrixBernsteinCoeff_apply]
    exact hgb i
/-- Specialization $\mathcal{P}_3^1 \leftrightarrow \mathcal{P}$. -/
theorem mem_matrixP_three_fin_one_iff {P : Matrix (Fin 1) (Fin 1) ℝ[X]} :
    P ∈ matrixP 3 (Fin 1) ↔ P 0 0 ∈ cubicP := by
  rw [mem_matrixP_fin_one_iff, polyP_three_eq_cubicP]
/-- Specialization $\mathcal{NB}_3^1 \leftrightarrow \mathcal{NB}$. -/
theorem mem_matrixNB_three_fin_one_iff {P : Matrix (Fin 1) (Fin 1) ℝ[X]} :
    P ∈ matrixNB 3 (Fin 1) ↔ P 0 0 ∈ cubicNB := by
  rw [mem_matrixNB_fin_one_iff, polyNB_three_eq_cubicNB]
/-- Specialization $\mathcal{GB}_3^1 \leftrightarrow \mathcal{GB}$. -/
theorem mem_matrixGB_three_fin_one_iff {P : Matrix (Fin 1) (Fin 1) ℝ[X]} :
    P ∈ matrixGB 3 (Fin 1) ↔ P 0 0 ∈ cubicGB := by
  rw [mem_matrixGB_fin_one_iff, polyGB_three_eq_cubicGB]

/-! ### 6. Matrix Subdivision and Random Congruence Model -/

/-- Left half-interval subdivided polynomial matrix $P^1(X) = P(X / 2)$. -/
def subdivLeftMatrix {n : Type*} (P : Matrix n n ℝ[X]) : Matrix n n ℝ[X] := P.map subdivLeft
@[simp, grind =] theorem subdivLeftMatrix_apply {n : Type*} (P : Matrix n n ℝ[X]) (r s : n) :
    subdivLeftMatrix P r s = subdivLeft (P r s) := by rfl
/-- Right half-interval subdivided polynomial matrix $P^2(X) = P((X + 1) / 2)$. -/
def subdivRightMatrix {n : Type*} (P : Matrix n n ℝ[X]) : Matrix n n ℝ[X] := P.map subdivRight
@[simp, grind =] theorem subdivRightMatrix_apply {n : Type*} (P : Matrix n n ℝ[X]) (r s : n) :
    subdivRightMatrix P r s = subdivRight (P r s) := by rfl
@[simp, grind =] theorem evalPolyMatrix_subdivLeftMatrix {n : Type*} (P : Matrix n n ℝ[X]) (x : ℝ) :
    evalPolyMatrix (subdivLeftMatrix P) x = evalPolyMatrix P (1 / 2 * x) := by ext r s; simp
@[simp, grind =] theorem evalPolyMatrix_subdivRightMatrix {n : Type*} (P : Matrix n n ℝ[X])
    (x : ℝ) : evalPolyMatrix (subdivRightMatrix P) x = evalPolyMatrix P (1 / 2 * x + 1 / 2) := by
  ext r s; simp
/-- Soundness and completeness of interval bisection for polynomial matrices on $[0, 1]$. -/
theorem posSemidefOn_Icc_iff_subdivMatrix {n : Type*} (P : Matrix n n ℝ[X]) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, (evalPolyMatrix P x).PosSemidef) ↔
      (∀ y ∈ Set.Icc (0 : ℝ) 1, (evalPolyMatrix (subdivLeftMatrix P) y).PosSemidef) ∧
        (∀ y ∈ Set.Icc (0 : ℝ) 1, (evalPolyMatrix (subdivRightMatrix P) y).PosSemidef) := by
  refine ⟨fun hP ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hL, hR⟩ x hx ↦ ?_⟩
  · rw [evalPolyMatrix_subdivLeftMatrix]; exact hP _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rw [evalPolyMatrix_subdivRightMatrix]; exact hP _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rcases le_or_gt x (1 / 2 : ℝ) with hxh | hxh
    · rw [show evalPolyMatrix P x = evalPolyMatrix (subdivLeftMatrix P) (2 * x) by
        ext r s; exact eval_subdivLeft_two_mul (P r s) x]
      exact hL (2 * x) ⟨by linarith [hx.1], by linarith⟩
    · rw [show evalPolyMatrix P x = evalPolyMatrix (subdivRightMatrix P) (2 * x - 1) by
        ext r s; exact eval_subdivRight_two_mul_sub_one (P r s) x]
      exact hR (2 * x - 1) ⟨by linarith, by linarith [hx.2]⟩
/-- Every congruent diagonal polynomial matrix $T^\top \mathrm{diag}(\rho_1(X), \dots, \rho_n(X)) T$
with $\rho_i \in \mathcal{P}_d^1$ belongs to $\mathcal{P}_d^n$. -/
theorem congruencePolyMatrix_mem_matrixP {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℝ) {ρ : n → ℝ[X]} (hρ : ∀ i, ρ i ∈ nonnegPolyOnUnitInterval d) :
    (T.map Polynomial.C)ᵀ * Matrix.diagonal ρ * (T.map Polynomial.C) ∈ matrixP d n := by
  set Q := (T.map Polynomial.C)ᵀ * Matrix.diagonal ρ * (T.map Polynomial.C)
  refine ⟨⟨by simp [Q, IsSymm, transpose_mul, diagonal_transpose, Matrix.mul_assoc], fun r s ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · rw [show Q r s = ∑ k : n, (T k r * T k s) • ρ k by
      simp only [Q, Matrix.mul_apply, diagonal_apply, transpose_apply, map_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Polynomial.smul_eq_C_mul, Polynomial.C_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (Polynomial.degreeLE ℝ d).sum_mem fun k _ ↦
      (Polynomial.degreeLE ℝ d).smul_mem _ (mem_nonnegPolyOnUnitInterval_iff.mp (hρ k)).1
  · rw [show evalPolyMatrix Q x = Tᴴ * Matrix.diagonal (fun i ↦ (ρ i).eval x) * T by
      change Q.map (Polynomial.evalRingHom x) = _; rw [Matrix.map_mul, Matrix.map_mul]
      rw [show ((T.map Polynomial.C)ᵀ).map (Polynomial.evalRingHom x) = Tᴴ by ext r s; simp,
        show (Matrix.diagonal ρ).map (Polynomial.evalRingHom x) =
          Matrix.diagonal (fun i ↦ (ρ i).eval x) by ext r s; by_cases hrs : r = s <;> simp [hrs],
        show (T.map Polynomial.C).map (Polynomial.evalRingHom x) = T by ext r s; simp]]
    exact (PosSemidef.diagonal fun i ↦
      (mem_nonnegPolyOnUnitInterval_iff.mp (hρ i)).2 x hx).conjTranspose_mul_mul_same T

end Papers.arxiv_2309_10675
end
end
