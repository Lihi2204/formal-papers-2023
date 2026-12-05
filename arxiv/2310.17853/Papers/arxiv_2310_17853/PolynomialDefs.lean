module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Rahman polynomials",
   arXiv:2310.17853 (arXiv:2310.17853v1), https://arxiv.org/abs/2310.17853, DOI:
   https://doi.org/10.1007/s11139-024-00966-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2310_17853.Defs

/-!
# Rahman Polynomials: Hypergeometric Polynomials, Generating Function, and System Parameters

Definitions and API lemmas for the terminating $(n+1, 2n+2)$ Aomoto--Gelfand hypergeometric
polynomials, their canonical `MvPolynomial` lift, Mizukawa's generating function, characteristic
matrices, system parameter matrices, and multiplicative spectrum in Ryu Sasaki, *Rahman
polynomials*, `arXiv:2310.17853v1`, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17853.ascPochhammer_eval_eq_prod`: product evaluation of rising Pochhammer
  polynomials.
- `Papers.arxiv_2310_17853.natMatrixSimplex`, `rahmanHypergeom`, `rahmanMvPoly`, `rahmanPolyVec`:
  Aomoto--Gelfand hypergeometric polynomials $P_{\bm{m}}(\bm{x}; \bm{u})$ and their canonical
  multivariate polynomial representation.
- `Papers.arxiv_2310_17853.genCoeffMatrix`, `genLinearFactor`, `rahmanGenFun`: Mizukawa's
  generating function $G(\bm{x}; \bm{u}, \bm{t})$ and linear factors $T_i(\bm{t})$.
- `Papers.arxiv_2310_17853.charMatrix1`, `charMatrix2`, `IsCharRootSeq`, `sysParam1`,
  `sysParam2`, `multSpectrum`: characteristic matrices $F^{(1)}, F^{(2)}$, system parameter
  matrices $u^{(1)}, u^{(2)}$, and multiplicative spectrum $\mathcal{E}(\bm{m})$.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17853v1`):

- `\label{Pm}`, `\label{aurel}` (`main.tex:479-514`, `899-900`):
  `natMatrixSimplex`, `rahmanHypergeom`, `rahmanMvPoly`, `eval_rahmanMvPoly`, `genCoeffMatrix`,
  `genLinearFactor`, `rahmanGenFun`, `rahmanGenFun_eq_mul_prod`.
- `\label{char1eq}`, `\label{emformula}`
  (`main.tex:623-704`, `869`): `charMatrix1`, `charMatrix2`, `IsCharRootSeq`, `sysParam1`,
  `sysParam2`, `multSpectrum`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_17853

open Finset Matrix Polynomial

/-! ### Section 2.2 & Section 3: Aomoto--Gelfand Polynomials and Generating Function -/

/-- Product formula for the rising Pochhammer polynomial:
$(a)_k = \prod_{r=0}^{k-1} (a + r)$. -/
theorem ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (k : ℕ) (a : R) :
    (ascPochhammer R k).eval a = ∏ r ∈ Finset.range k, (a + (r : R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Finset.prod_range_succ]

/-- The finite set of $n \times n$ non-negative integer matrices $c \in M_n(\mathbb{N}_0)$ with
$\sum_{i,j} c_{ij} \le N$. -/
def natMatrixSimplex (n N : ℕ) : Finset (Matrix (Fin n) (Fin n) ℕ) :=
  ((Fintype.piFinset fun _ : Fin n ↦
      Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 1)).map
    ⟨Matrix.of, Matrix.of.injective⟩).filter fun c ↦ ∑ i, ∑ j, c i j ≤ N

@[simp, grind =]
theorem mem_natMatrixSimplex {n N : ℕ} {c : Matrix (Fin n) (Fin n) ℕ} :
    c ∈ natMatrixSimplex n N ↔ ∑ i, ∑ j, c i j ≤ N := by
  simp only [natMatrixSimplex, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
    Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro hc
    refine ⟨⟨fun i j ↦ c i j, fun i j ↦ ?_, rfl⟩, hc⟩
    dsimp only
    have h1 : c i j ≤ ∑ j', c i j' :=
      Finset.single_le_sum (f := fun j' ↦ c i j') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j', c i j' ≤ ∑ i', ∑ j', c i' j' :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j', c i' j') (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    omega

/-- Terminating $(n+1, 2n+2)$ Aomoto--Gelfand hypergeometric polynomial $P_{\bm{m}}(\bm{x}; \bm{u})$
evaluated at $\bm{x} \in \mathbb{R}^n$. -/
def rahmanHypergeom {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ c ∈ natMatrixSimplex n N,
    ((∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-x i)) *
      (∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) /
      (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval (-(N : ℝ))) *
      ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ)))

/-- Definitional unfolding of `rahmanHypergeom`. -/
theorem rahmanHypergeom_def {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℕ) (x : Fin n → ℝ) :
    rahmanHypergeom N u m x =
      ∑ c ∈ natMatrixSimplex n N,
        ((∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-x i)) *
          (∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) /
          (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval (-(N : ℝ))) *
          ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ))) :=
  (rfl)

/-- Canonical lift of $P_{\bm{m}}(\bm{x}; \bm{u})$ to `MvPolynomial (Fin n) ℝ`. -/
def rahmanMvPoly {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ c ∈ natMatrixSimplex n N,
    MvPolynomial.C
      (((∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) /
          (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval (-(N : ℝ))) *
        ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ)))) *
      ∏ i, (ascPochhammer (MvPolynomial (Fin n) ℝ) (∑ j, c i j)).eval (-MvPolynomial.X i)

/-- Definitional unfolding of `rahmanMvPoly`. -/
theorem rahmanMvPoly_def {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℕ) :
    rahmanMvPoly N u m =
      ∑ c ∈ natMatrixSimplex n N,
        MvPolynomial.C
          (((∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) /
              (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval (-(N : ℝ))) *
            ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ)))) *
          ∏ i, (ascPochhammer (MvPolynomial (Fin n) ℝ) (∑ j, c i j)).eval (-MvPolynomial.X i) :=
  (rfl)

/-- Evaluating the multivariate polynomial `rahmanMvPoly N u m` at `x` yields
`rahmanHypergeom N u m x`. -/
@[simp]
theorem eval_rahmanMvPoly {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (rahmanMvPoly N u m) = rahmanHypergeom N u m x := by
  rw [rahmanMvPoly, rahmanHypergeom, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  have hp : ∀ i : Fin n,
      MvPolynomial.eval x
        ((ascPochhammer (MvPolynomial (Fin n) ℝ) (∑ j, c i j)).eval (-MvPolynomial.X i)) =
      (ascPochhammer ℝ (∑ j, c i j)).eval (-x i) := by
    intro i
    rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp
  simp only [hp]
  ring

/-- Restriction of $P_{\bm{m}}(\cdot; \bm{u})$ to the finite state space `simplexLattice n N`. -/
def rahmanPolyVec {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℕ) (x : simplexLattice n N) : ℝ :=
  rahmanHypergeom N u m (fun i ↦ (x.1 i : ℝ))

/-- Unapplied definitional unfolding of `rahmanPolyVec`. -/
theorem rahmanPolyVec_def {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℕ) :
    rahmanPolyVec N u m = fun x ↦ rahmanHypergeom N u m (fun i ↦ (x.1 i : ℝ)) :=
  (rfl)

@[simp, grind =]
theorem rahmanPolyVec_apply {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℕ) (x : simplexLattice n N) :
    rahmanPolyVec N u m x = rahmanHypergeom N u m (fun i ↦ (x.1 i : ℝ)) :=
  (rfl)

/-- The $(n+1) \times (n+1)$ generating-function coefficient matrix $b_{ij}$ defined by
$b_{0j} = b_{i0} = 1$ and $b_{ij} = 1 - u_{ij}$ for $1 \le i, j \le n$. -/
def genCoeffMatrix {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases 1 (fun i' ↦ Fin.cases 1 (fun j' ↦ 1 - u i' j') j) i

/-- Unapplied definitional unfolding of `genCoeffMatrix`. -/
theorem genCoeffMatrix_def {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) :
    genCoeffMatrix u =
      Matrix.of fun i j ↦
        Fin.cases 1 (fun i' ↦ Fin.cases 1 (fun j' ↦ 1 - u i' j') j) i :=
  (rfl)

@[simp, grind =]
theorem genCoeffMatrix_zero_left {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (j : Fin (n + 1)) :
    genCoeffMatrix u 0 j = 1 :=
  (rfl)

@[simp, grind =]
theorem genCoeffMatrix_zero_right {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (i : Fin (n + 1)) :
    genCoeffMatrix u i 0 = 1 := by
  refine Fin.cases rfl (fun _ ↦ rfl) i

@[simp, grind =]
theorem genCoeffMatrix_succ_succ {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    genCoeffMatrix u i.succ j.succ = 1 - u i j :=
  (rfl)

/-- Linear generating-function factor
$T_i(\bm{t}) = 1 + \sum_{j=1}^n (1 - u_{ij}) t_j$. -/
def genLinearFactor {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (t : Fin n → ℝ) : ℝ :=
  1 + ∑ j, (1 - u i j) * t j

/-- Definitional unfolding of `genLinearFactor`. -/
theorem genLinearFactor_def {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (t : Fin n → ℝ) :
    genLinearFactor u i t = 1 + ∑ j, (1 - u i j) * t j :=
  (rfl)

/-- Mizukawa's generating function
$G(\bm{x}; \bm{u}, \bm{t}) = \prod_{i=0}^n (\sum_{j=0}^n b_{ij} t_j)^{x_i}$ with $t_0 = 1$ and
$x_0 = N - |\bm{x}|$. -/
def rahmanGenFun {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) (t : Fin n → ℝ) : ℝ :=
  ∏ i : Fin (n + 1),
    (∑ j : Fin (n + 1), genCoeffMatrix u i j * @Fin.cons n (fun _ ↦ ℝ) 1 t j) ^
      extendSimplex N x i

/-- Definitional unfolding of `rahmanGenFun`. -/
theorem rahmanGenFun_def {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) (t : Fin n → ℝ) :
    rahmanGenFun N u x t =
      ∏ i : Fin (n + 1),
        (∑ j : Fin (n + 1), genCoeffMatrix u i j * @Fin.cons n (fun _ ↦ ℝ) 1 t j) ^
          extendSimplex N x i :=
  (rfl)

/-- Expansion of `rahmanGenFun` in terms of $(1 + |\bm{t}|)^{N - |\bm{x}|}$ and
$T_i(\bm{t})^{x_i}$. -/
theorem rahmanGenFun_eq_mul_prod {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) (t : Fin n → ℝ) :
    rahmanGenFun N u x t =
      (1 + ∑ j, t j) ^ (N - ∑ i, x i) * ∏ i, genLinearFactor u i t ^ x i := by
  rw [rahmanGenFun, Fin.prod_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ, genLinearFactor]
    simp

/-! ### Section 3: Characteristic Matrices, System Parameters, and Spectrum -/

/-- Type (1) $n \times n$ characteristic matrix
$F^{(1)}(\bm{\alpha}, \bm{\beta})_{ij} = -\alpha_i \beta_j + \alpha_i \delta_{ij}$. -/
def charMatrix1 {n : ℕ} (α β : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ -α i * β j + if i = j then α i else 0

/-- Unapplied definitional unfolding of `charMatrix1`. -/
theorem charMatrix1_def {n : ℕ} (α β : Fin n → ℝ) :
    charMatrix1 α β = Matrix.of fun i j ↦ -α i * β j + if i = j then α i else 0 :=
  (rfl)

@[simp, grind =]
theorem charMatrix1_apply {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    charMatrix1 α β i j = -α i * β j + if i = j then α i else 0 :=
  (rfl)

/-- Type (2) $n \times n$ characteristic matrix
$F^{(2)}(\bm{\alpha}, \bm{\beta})_{ij} = -\beta_j + \alpha_i \delta_{ij}$. -/
def charMatrix2 {n : ℕ} (α β : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ -β j + if i = j then α i else 0

/-- Unapplied definitional unfolding of `charMatrix2`. -/
theorem charMatrix2_def {n : ℕ} (α β : Fin n → ℝ) :
    charMatrix2 α β = Matrix.of fun i j ↦ -β j + if i = j then α i else 0 :=
  (rfl)

@[simp, grind =]
theorem charMatrix2_apply {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    charMatrix2 α β i j = -β j + if i = j then α i else 0 :=
  (rfl)

/-- An $n$-tuple $\bm{\lambda} = (\lambda_1, \dots, \lambda_n)$ of pairwise distinct real roots of
the characteristic equation $\det(\lambda I_n - F) = 0$. -/
def IsCharRootSeq {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  Function.Injective lam ∧ ∀ j, (lam j • (1 : Matrix (Fin n) (Fin n) ℝ) - F).det = 0

@[simp, grind =]
theorem isCharRootSeq_iff {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    IsCharRootSeq F lam ↔
      Function.Injective lam ∧ ∀ j, (lam j • (1 : Matrix (Fin n) (Fin n) ℝ) - F).det = 0 :=
  Iff.rfl

/-- Type (1) Rahman system parameter matrix
$u^{(1)}_{ij} = \frac{\alpha_i (\lambda_j - 1)}{\lambda_j - \alpha_i}$. -/
def sysParam1 {n : ℕ} (α lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ α i * (lam j - 1) / (lam j - α i)

/-- Unapplied definitional unfolding of `sysParam1`. -/
theorem sysParam1_def {n : ℕ} (α lam : Fin n → ℝ) :
    sysParam1 α lam = Matrix.of fun i j ↦ α i * (lam j - 1) / (lam j - α i) :=
  (rfl)

@[simp, grind =]
theorem sysParam1_apply {n : ℕ} (α lam : Fin n → ℝ) (i j : Fin n) :
    sysParam1 α lam i j = α i * (lam j - 1) / (lam j - α i) :=
  (rfl)

/-- Type (2) Rahman system parameter matrix
$u^{(2)}_{ij} = \frac{\lambda_j - 1}{\lambda_j - \alpha_i}$. -/
def sysParam2 {n : ℕ} (α lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (lam j - 1) / (lam j - α i)

/-- Unapplied definitional unfolding of `sysParam2`. -/
theorem sysParam2_def {n : ℕ} (α lam : Fin n → ℝ) :
    sysParam2 α lam = Matrix.of fun i j ↦ (lam j - 1) / (lam j - α i) :=
  (rfl)

@[simp, grind =]
theorem sysParam2_apply {n : ℕ} (α lam : Fin n → ℝ) (i j : Fin n) :
    sysParam2 α lam i j = (lam j - 1) / (lam j - α i) :=
  (rfl)

/-- Multiplicative eigenvalue $\mathcal{E}(\bm{m}) = \prod_{i=1}^n \lambda_i^{m_i}$. -/
def multSpectrum {n : ℕ} (lam : Fin n → ℝ) (m : Fin n → ℕ) : ℝ :=
  ∏ i, lam i ^ m i

/-- Definitional unfolding of `multSpectrum`. -/
theorem multSpectrum_def {n : ℕ} (lam : Fin n → ℝ) (m : Fin n → ℕ) :
    multSpectrum lam m = ∏ i, lam i ^ m i :=
  (rfl)

@[simp]
theorem multSpectrum_zero {n : ℕ} (lam : Fin n → ℝ) :
    multSpectrum lam 0 = 1 := by
  simp [multSpectrum]

end Papers.arxiv_2310_17853
