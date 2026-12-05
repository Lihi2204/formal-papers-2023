module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Montoison, Dominique Orban, Michael
   A. Saunders, "M in A res : An Iterative Solver for Symmetric Linear Systems",
   arXiv:2310.01757, https://arxiv.org/abs/2310.01757, DOI: https://doi.org/10.1137/23m1605454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.SymmetricLanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Lanczos-MinAres Subproblems, Matrix Rank Theorems, and Consistency

Formalizes Section 1 (`\eqref{eq:AAx=Ab}`), Section 2.1 (augmented symmetric block singular-value
reformulation), Section `\label{sec:symmetricA}` (`\label{alg:lanczos}` correspondence on
`Matrix.lanczosIter`, `Matrix.lanczosBasis`, `Matrix.lanczosTridiag`, `Matrix.lanczosRectTridiag`,
`Matrix.lanczosGrade`), and Section 4.1 (`Subproblems of MINARES`) of `arXiv:2310.01757`:

- Symmetric normal-equation equivalence $A^2 x = A b \iff x \in \arg\min \|A x - b\|$, unique
  minimum-norm characterization of $x^\star = A^+ b$ solving `\eqref{eq:AAx=Ab}`, and the
  symmetric block reformulation of singular-value pairs $B v = \sigma u,\ B^T u = \sigma v$.
- Residual and $A$-residual identities `\eqref{eq:Ar}`–`\eqref{eq:Ar3}` on Lanczos Krylov bases.
- Full column rank theorems `\label{theorem:TT_full_rank1}` ($k + 2 \le \ell$) and
  `\label{theorem:TT_full_rank2}` ($T_\ell T_{\ell,\ell-1}$), and unconditional consistency
  `\label{theorem:Ar=0}` ($T_\ell^2 y_\ell = T_\ell (\beta_1 e_1)$).
- Variational equivalence between minimizing $\|A (b - A x)\|$ over $\mathcal{K}_k(A, b)$ and the
  tridiagonal least-squares / minimum-norm subproblems `\eqref{eq:sub1}`–`\eqref{eq:sub3}`,
  identifying $y_\ell = T_\ell^+ (\beta_1 e_1)$, $V_\ell y_\ell = A^+ b$, and the consistent
  minimum-length property `\label{theorem:minlength_consistent}` at the subproblem level.

## Main declarations

- `Papers.arxiv_2310_01757.sq_toEuclideanLin_eq_iff_isLeastSquaresSol`,
  `Papers.arxiv_2310_01757.pinv_isUniqueMinNorm_normal_eq`,
  `Papers.arxiv_2310_01757.augmentedSymMatrix`,
  `Papers.arxiv_2310_01757.augmentedSymMatrix_sub_smul_mulVec_eq_zero_iff`.
- `Papers.arxiv_2310_01757.lanczosAbVec`: right-hand side vector $\beta_1 \alpha_1 e_1 +
  \beta_1 \beta_2 e_2$ (and $\beta_1 \alpha_1 e_1$ in dimension `1`).
- `Papers.arxiv_2310_01757.toEuclideanLin_A_residual_eq`,
  `Papers.arxiv_2310_01757.toEuclideanLin_A_residual_pred_grade_eq`,
  `Papers.arxiv_2310_01757.toEuclideanLin_A_residual_grade_eq`, and norm identities.
- `Papers.arxiv_2310_01757.rank_lanczosRectTridiag_mul`,
  `Papers.arxiv_2310_01757.rank_lanczosTridiag_mul_rect`,
  `Papers.arxiv_2310_01757.exists_sq_lanczosTridiag_grade_eq_lanczosAbVec`.
- `Papers.arxiv_2310_01757.minaresSub1Y`, `Papers.arxiv_2310_01757.minaresSub2Y`,
  `Papers.arxiv_2310_01757.minaresSub3Y`, `Papers.arxiv_2310_01757.minaresSub3Y_eq_pinv_single`,
  `Papers.arxiv_2310_01757.lanczosBasis_minaresSub3Y_eq_pinv`, and Krylov optimality theorems.

## Source correspondence

- `minares.tex` (`arXiv:2310.01757`, Sections 1, 2.1, and 4.1):
  - `\eqref{eq:AAx=Ab}` (`minares.tex:250`): `sq_toEuclideanLin_eq_iff_isLeastSquaresSol`,
    `pinv_toEuclideanLin_solves_normal_eq`, `norm_pinv_toEuclideanLin_le_of_normal_eq`,
    `pinv_isUniqueMinNorm_normal_eq`.
  - `\eqref{eq:singularvector}` & singular-value block system (`minares.tex:241, 309–311`):
    `augmentedSymMatrix`, `isSymm_augmentedSymMatrix`, `augmentedSymMatrix_mulVec_eq_smul_iff`,
    `augmentedSymMatrix_sub_smul_mulVec_eq_zero_iff`.
  - `\label{alg:lanczos}` & `\eqref{eq:lanczos1}`–`\eqref{eq:lanczos2}`: bridged directly via
    `Matrix.lanczosIter`, `Matrix.lanczosBasis`, `Matrix.lanczosTridiag`,
    `Matrix.lanczosRectTridiag`, `Matrix.lanczosGrade`.
  - `\eqref{eq:Ar}`–`\eqref{eq:Ar3}`: `toEuclideanLin_A_residual_eq`,
    `norm_toEuclideanLin_A_residual_eq`, `toEuclideanLin_A_residual_pred_grade_eq`,
    `norm_toEuclideanLin_A_residual_pred_grade_eq`, `toEuclideanLin_A_residual_grade_eq`,
    `norm_toEuclideanLin_A_residual_grade_eq`.
  - `\label{theorem:TT_full_rank1}`, `\label{theorem:Ar=0}`:
    `lanczosRectTridiag_mul_mulVec_injective`, `rank_lanczosRectTridiag_mul`,
    `lanczosTridiag_mul_rect_mulVec_injective`, `rank_lanczosTridiag_mul_rect`,
    `exists_sq_lanczosTridiag_grade_eq_lanczosAbVec`, `sq_lanczosTridiag_grade_minaresSub3Y`.
  - `\eqref{eq:sub1}`–`\eqref{eq:sub3}` & subproblem `\label{theorem:minlength_consistent}`:
    `minaresSub1Y`, `minaresSub2Y`, `minaresSub3Y`, `minaresSub3Y_eq_pinv_single`,
    `lanczosBasis_minaresSub3Y_eq_pinv`, `lanczosBasis_minaresSub3Y_consistent_minNorm`.

## Formalization Notes

- In `\label{theorem:Ar=0}` (`minares.tex:480–483`) and `\eqref{eq:Ar3}` (`minares.tex:428`), the
  formula $\beta_1 \alpha_1 e_1 + \beta_1 \beta_2 e_2$ implicitly assumes $\ell \ge 2$ (at grade
  $\ell = 1$, $\beta_2 = 0$ and $\mathbb{R}^1$ has only $e_1$, so the uniform expression is
  $\beta_1 T_\ell e_1$). Both `lanczosAbVec` and the theorems handle all grades $\ell \ge 1$.
- `\label{theorem:TT_full_rank2}` holds unconditionally as stated; in its proof display
  (`minares.tex:475`), the bottom row writes $\varepsilon_{\ell-1} e_{\ell-1}^T +
  \gamma_\ell e_\ell^T$ in place of $\varepsilon_{\ell-2} e_{\ell-2}^T +
  \gamma_{\ell-1} e_{\ell-1}^T$ (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01757

open Matrix
open scoped Matrix InnerProductSpace

section Helpers

private lemma toEuclideanLin_mul_apply {I J K : Type*} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (v : EuclideanSpace ℝ K) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_pow_two_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A ^ 2).toEuclideanLin v = A.toEuclideanLin (A.toEuclideanLin v) := by
  rw [sq, toEuclideanLin_mul_apply]

private lemma conjTranspose_eq_self_of_isSymm {I : Type*} {A : Matrix I I ℝ} (hA : A.IsSymm) :
    Aᴴ = A := by
  rw [conjTranspose_eq_transpose_of_trivial, hA.eq]

private lemma inner_toEuclideanLin_symm {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ I) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, toEuclideanLin, toLpLin_apply]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

private lemma mul_pinv_eq_pinv_mul_of_isSymm {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.IsSymm) : T * T.pinv = T.pinv * T := by
  have hTp : T.pinvᵀ = T.pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hT.eq] using (pinv_conjTranspose T).symm
  have hsym : (T * T.pinv)ᵀ = T * T.pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv T).eq
  calc T * T.pinv = (T * T.pinv)ᵀ := hsym.symm
    _ = T.pinvᵀ * Tᵀ := transpose_mul T T.pinv
    _ = T.pinv * T := by rw [hTp, hT.eq]

private lemma pinv_eq_mul_pinv_sq_of_isSymm {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.IsSymm) : T.pinv = T * (T.pinv * T.pinv) := by
  calc T.pinv = (T.pinv * T) * T.pinv := (pinv_mul_self_mul_pinv T).symm
    _ = (T * T.pinv) * T.pinv := by rw [mul_pinv_eq_pinv_mul_of_isSymm hT]
    _ = T * (T.pinv * T.pinv) := Matrix.mul_assoc T T.pinv T.pinv

private lemma eq_pinv_iff_isLeastSquaresSol_of_mulVec_injective
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (hM : Function.Injective M.mulVec)
    (c : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    y = M.pinv.toEuclideanLin c ↔ M.IsLeastSquaresSol c y := by
  refine ⟨fun hy ↦ hy ▸ isLeastSquaresSol_pinv M c, fun hy ↦ ?_⟩
  have heq : M.toEuclideanLin y = M.toEuclideanLin (M.pinv.toEuclideanLin c) := by
    rw [isLeastSquaresSol_iff_toEuclideanLin_eq.mp hy, toEuclideanLin_mul_apply]
  exact WithLp.ofLp_injective 2 (hM (congrArg WithLp.ofLp heq))

private lemma toEuclideanLin_pinv_of_mem_range
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {c : EuclideanSpace ℝ m} (hc : c ∈ LinearMap.range M.toEuclideanLin) :
    M.toEuclideanLin (M.pinv.toEuclideanLin c) = c := by
  rcases hc with ⟨y₀, rfl⟩
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, mul_pinv_mul_self]

end Helpers

/-! ### 1. Symmetric Problem Equivalences and Block Singular-Value Reformulation -/

section ProblemEquivalences

/-- Symmetric normal-equation equivalence (`\eqref{eq:AAx=Ab}`, `minares.tex:250`): for symmetric
`A`, `(A ^ 2) x = A b` holds if and only if `x` minimizes `‖A x - b‖`. -/
theorem sq_toEuclideanLin_eq_iff_isLeastSquaresSol {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ I) :
    (A ^ 2).toEuclideanLin x = A.toEuclideanLin b ↔ A.IsLeastSquaresSol b x := by
  rw [isLeastSquaresSol_iff_normal_eq, conjTranspose_eq_self_of_isSymm hA, ← sq]

/-- For symmetric `A`, `xstar = A.pinv.toEuclideanLin b` solves `(A ^ 2) x = A b`. -/
theorem pinv_toEuclideanLin_solves_normal_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ I) :
    (A ^ 2).toEuclideanLin (A.pinv.toEuclideanLin b) = A.toEuclideanLin b :=
  (sq_toEuclideanLin_eq_iff_isLeastSquaresSol hA b _).mpr (isLeastSquaresSol_pinv A b)

/-- For symmetric `A`, `A.pinv.toEuclideanLin b` has minimum Euclidean norm among all solutions of
`(A ^ 2) x = A b`. -/
theorem norm_pinv_toEuclideanLin_le_of_normal_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) {b x : EuclideanSpace ℝ I}
    (hx : (A ^ 2).toEuclideanLin x = A.toEuclideanLin b) :
    ‖A.pinv.toEuclideanLin b‖ ≤ ‖x‖ :=
  norm_pinv_toEuclideanLin_le ((sq_toEuclideanLin_eq_iff_isLeastSquaresSol hA b x).mp hx)

/-- Characterization of `A.pinv.toEuclideanLin b` as the minimum-norm solution of
`\eqref{eq:AAx=Ab}` (`(A ^ 2) x = A b`). -/
theorem eq_pinv_toEuclideanLin_iff_normal_eq_and_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ I) :
    x = A.pinv.toEuclideanLin b ↔
      (A ^ 2).toEuclideanLin x = A.toEuclideanLin b ∧
        ∀ z : EuclideanSpace ℝ I, (A ^ 2).toEuclideanLin z = A.toEuclideanLin b → ‖x‖ ≤ ‖z‖ := by
  refine ⟨fun hx ↦ hx ▸ ⟨pinv_toEuclideanLin_solves_normal_eq hA b,
    fun _ hz ↦ norm_pinv_toEuclideanLin_le_of_normal_eq hA hz⟩, fun ⟨hx, hmin⟩ ↦ ?_⟩
  have hls : A.IsLeastSquaresSol b x := (sq_toEuclideanLin_eq_iff_isLeastSquaresSol hA b x).mp hx
  exact (norm_eq_norm_pinv_iff_eq hls).mp
    (le_antisymm (hmin _ (pinv_toEuclideanLin_solves_normal_eq hA b))
      (norm_pinv_toEuclideanLin_le hls))

/-- Unique solvability of `\eqref{eq:AAx=Ab}` (`minares.tex:250`): for symmetric `A`, there exists a
unique minimum-norm vector `xstar` satisfying `(A ^ 2) xstar = A b`, namely `A⁺ b`. -/
theorem pinv_isUniqueMinNorm_normal_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ I) :
    ∃! xstar : EuclideanSpace ℝ I,
      (A ^ 2).toEuclideanLin xstar = A.toEuclideanLin b ∧
        ∀ x : EuclideanSpace ℝ I, (A ^ 2).toEuclideanLin x = A.toEuclideanLin b →
          ‖xstar‖ ≤ ‖x‖ :=
  ⟨A.pinv.toEuclideanLin b,
    ⟨pinv_toEuclideanLin_solves_normal_eq hA b,
      fun _ hx ↦ norm_pinv_toEuclideanLin_le_of_normal_eq hA hx⟩,
    fun x hx ↦ (eq_pinv_toEuclideanLin_iff_normal_eq_and_norm_le hA b x).mpr hx⟩

/-- Augmented symmetric `2 × 2` block matrix `[[0, B], [Bᵀ, 0]]` associated to a rectangular matrix
`B : Matrix m n ℝ` (`\eqref{eq:singularvector}`, `minares.tex:241, 309–311`). -/
def augmentedSymMatrix {m n : Type*} (B : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks 0 B Bᵀ 0

/-- Definitional expansion of `augmentedSymMatrix`. -/
theorem augmentedSymMatrix_def {m n : Type*} (B : Matrix m n ℝ) :
    augmentedSymMatrix B = Matrix.fromBlocks 0 B Bᵀ 0 := by rfl

/-- For every rectangular `B : Matrix m n ℝ`, `augmentedSymMatrix B` is symmetric. -/
@[simp] theorem isSymm_augmentedSymMatrix {m n : Type*} (B : Matrix m n ℝ) :
    (augmentedSymMatrix B).IsSymm := by
  rw [Matrix.IsSymm, augmentedSymMatrix_def, fromBlocks_transpose, transpose_zero,
    transpose_transpose, transpose_zero]

/-- Action of `augmentedSymMatrix B` on a block vector `Sum.elim u v`. -/
@[simp] theorem augmentedSymMatrix_mulVec_sumElim {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    augmentedSymMatrix B *ᵥ Sum.elim u v = Sum.elim (B *ᵥ v) (Bᵀ *ᵥ u) := by
  rw [augmentedSymMatrix_def, fromBlocks_mulVec]; simp

/-- Eigenvalue form of the singular-value block system (`\eqref{eq:singularvector}`,
`minares.tex:241, 311`): `augmentedSymMatrix B *ᵥ [u; v] = σ • [u; v]` iff `B v = σ u` and
`Bᵀ u = σ v`. -/
theorem augmentedSymMatrix_mulVec_eq_smul_iff {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (σ : ℝ) (u : m → ℝ) (v : n → ℝ) :
    augmentedSymMatrix B *ᵥ Sum.elim u v = σ • Sum.elim u v ↔
      B *ᵥ v = σ • u ∧ Bᵀ *ᵥ u = σ • v := by
  rw [augmentedSymMatrix_mulVec_sumElim]
  refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨hu, hv⟩ ↦ ?_⟩
  ext (i | j)
  · exact congrFun hu i
  · exact congrFun hv j

/-- Shifted nullvector reformulation of the singular-value problem (`minares.tex:309–311`):
`((augmentedSymMatrix B - σ • 1) *ᵥ Sum.elim u v = 0) ↔ (B *ᵥ v = σ • u ∧ Bᵀ *ᵥ u = σ • v)`. -/
theorem augmentedSymMatrix_sub_smul_mulVec_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) (σ : ℝ) (u : m → ℝ) (v : n → ℝ) :
    (augmentedSymMatrix B - σ • 1) *ᵥ Sum.elim u v = 0 ↔
      B *ᵥ v = σ • u ∧ Bᵀ *ᵥ u = σ • v := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, augmentedSymMatrix_mulVec_eq_smul_iff]

end ProblemEquivalences

/-! ### 2. Right-Hand Side Vector $\beta_1 \alpha_1 e_1 + \beta_1 \beta_2 e_2$ -/

section LanczosAbVec

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The $m$-dimensional coordinate vector of $A b$ in the Lanczos basis:
$\beta_1 \alpha_1 e_1 + \beta_1 \beta_2 e_2$ when $m \ge 2$, and $\beta_1 \alpha_1 e_1$ when
$m = 1$ (in $0$-based indexing, entries $\beta_0 \alpha_0$ at `0` and $\beta_0 \beta_1$ at `1`). -/
def lanczosAbVec (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦
    if (i : ℕ) = 0 then lanczosBeta A b 0 * lanczosAlpha A b 0
    else if (i : ℕ) = 1 then lanczosBeta A b 0 * lanczosBeta A b 1
    else 0

/-- Definitional expansion of `lanczosAbVec`. -/
theorem lanczosAbVec_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    lanczosAbVec A b m = WithLp.toLp 2 fun i : Fin m ↦
      if (i : ℕ) = 0 then lanczosBeta A b 0 * lanczosAlpha A b 0
      else if (i : ℕ) = 1 then lanczosBeta A b 0 * lanczosBeta A b 1
      else 0 := by rfl

@[simp, grind =] theorem lanczosAbVec_apply (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (m : ℕ) (i : Fin m) :
    (lanczosAbVec A b m).ofLp i =
      if (i : ℕ) = 0 then lanczosBeta A b 0 * lanczosAlpha A b 0
      else if (i : ℕ) = 1 then lanczosBeta A b 0 * lanczosBeta A b 1
      else 0 := by rfl

/-- When `2 ≤ m`, `lanczosAbVec A b m` equals `(β₀ α₀) e₀ + (β₀ β₁) e₁`. -/
theorem lanczosAbVec_eq_single_add_single (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    {m : ℕ} (hm : 2 ≤ m) :
    lanczosAbVec A b m =
      EuclideanSpace.single ⟨0, by omega⟩ (lanczosBeta A b 0 * lanczosAlpha A b 0) +
        EuclideanSpace.single ⟨1, by omega⟩ (lanczosBeta A b 0 * lanczosBeta A b 1) := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [lanczosAbVec_apply, WithLp.ofLp_add, Pi.add_apply, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_apply]
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi]; simp
  · rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi]; simp
    · have h0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
      have h1 : i ≠ ⟨1, by omega⟩ := fun h ↦ hi1 (congrArg Fin.val h)
      simp [hi0, hi1, h0, h1]

/-- At `m = 1`, `lanczosAbVec A b 1` equals `(β₀ α₀) e₀`. -/
theorem lanczosAbVec_one (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    lanczosAbVec A b 1 =
      EuclideanSpace.single ⟨0, Nat.zero_lt_one⟩ (lanczosBeta A b 0 * lanczosAlpha A b 0) := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i
  simp [EuclideanSpace.single]

/-- Uniform identity at grade `ℓ = lanczosGrade A b`:
`lanczosAbVec A b ℓ = (lanczosTridiag A b ℓ).toEuclideanLin (β₀ e₀)`. -/
theorem lanczosAbVec_grade_eq_tridiag (A : Matrix I I ℝ) (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    lanczosAbVec A b (lanczosGrade A b) =
      (lanczosTridiag A b (lanczosGrade A b)).toEuclideanLin
        (EuclideanSpace.single ⟨0, lanczosGrade_pos hA hb⟩ (lanczosBeta A b 0)) := by
  set ℓ := lanczosGrade A b
  have hℓ := lanczosGrade_pos hA hb
  apply WithLp.ofLp_injective 2; ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, lanczosAbVec_apply]
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · have hi : i = ⟨0, hℓ⟩ := Fin.ext hi0
    rw [hi]; simp [mul_comm]
  · rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
    · have h1_lt : 1 < ℓ := by omega
      have hi : i = ⟨1, h1_lt⟩ := Fin.ext hi1
      rw [hi]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      rw [lanczosTridiag_apply_subdiag A b ℓ (by dsimp), zero_add, mul_comm]
    · simp only [hi0, hi1, ↓reduceIte]
      rw [lanczosTridiag_apply_of_off_tridiag A b ℓ (Or.inl (by dsimp; omega)), zero_mul]

/-- When `2 ≤ m`, `(lanczosBasis A b m).toEuclideanLin (lanczosAbVec A b m) = A b`. -/
theorem lanczosBasis_toEuclideanLin_lanczosAbVec (A : Matrix I I ℝ) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    (lanczosBasis A b m).toEuclideanLin (lanczosAbVec A b m) = A.toEuclideanLin b := by
  rw [lanczosAbVec_eq_single_add_single A b hm]
  exact (toEuclideanLin_b_eq_lanczosBasis hb hm).symm

/-- At grade `ℓ = lanczosGrade A b`,
`(lanczosBasis A b ℓ).toEuclideanLin (lanczosAbVec A b ℓ) = A b`. -/
theorem lanczosBasis_toEuclideanLin_lanczosAbVec_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    (lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (lanczosAbVec A b (lanczosGrade A b)) =
      A.toEuclideanLin b := by
  set ℓ := lanczosGrade A b
  rcases Nat.lt_or_eq_of_le (lanczosGrade_pos hA hb) with hlt | heq
  · exact lanczosBasis_toEuclideanLin_lanczosAbVec A hb hlt
  · have h1 : ℓ = 1 := heq.symm
    rw [h1, lanczosAbVec_one]
    exact (toEuclideanLin_b_eq_lanczosBasis_one hA hb h1).symm

end LanczosAbVec

/-! ### 3. $A$-Residual Representations `\eqref{eq:Ar}`–`\eqref{eq:Ar3}` -/

section ResidualIdentities

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Representation `\eqref{eq:Ar}`: for any `k` and `y : EuclideanSpace ℝ (Fin k)`,
$A(b - A V_k y) = V_{k+2}(\beta_1 \alpha_1 e_1 + \beta_1 \beta_2 e_2 -
T_{k+2,k+1} T_{k+1,k} y)$. -/
theorem toEuclideanLin_A_residual_eq (A : Matrix I I ℝ) {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) :
    A.toEuclideanLin (b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin y)) =
      (lanczosBasis A b (k + 2)).toEuclideanLin
        (lanczosAbVec A b (k + 2) -
          (lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k).toEuclideanLin y) := by
  have hAVk := congrArg (fun M : Matrix I (Fin k) ℝ ↦ M.toEuclideanLin y)
    (mul_lanczosBasis_eq_rect A b k)
  have hAVk1 := congrArg (fun M : Matrix I (Fin (k + 1)) ℝ ↦
      M.toEuclideanLin ((lanczosRectTridiag A b k).toEuclideanLin y))
    (mul_lanczosBasis_eq_rect A b (k + 1))
  simp only [toEuclideanLin_mul_apply] at hAVk hAVk1
  rw [map_sub, map_sub, lanczosBasis_toEuclideanLin_lanczosAbVec A hb (by omega), hAVk, hAVk1,
    toEuclideanLin_mul_apply]

/-- Norm identity for `\eqref{eq:Ar}` when `k + 2 ≤ lanczosGrade A b`. -/
theorem norm_toEuclideanLin_A_residual_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b)
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin (b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin y))‖ =
      ‖(lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k).toEuclideanLin y -
        lanczosAbVec A b (k + 2)‖ := by
  rw [toEuclideanLin_A_residual_eq A hb k y, norm_lanczosBasis_toEuclideanLin hA hb hk,
    norm_sub_rev]

/-- Representation `\eqref{eq:Ar2}` at $m + 1 = \ell = \mathrm{lanczosGrade}(A, b)$:
$A(b - A V_m y) = V_{m+1}(\beta_1 T_{m+1} e_1 - T_{m+1} T_{m+1,m} y)$. -/
theorem toEuclideanLin_A_residual_pred_grade_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b)
    (y : EuclideanSpace ℝ (Fin m)) :
    A.toEuclideanLin (b - A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin y)) =
      (lanczosBasis A b (m + 1)).toEuclideanLin
        (lanczosAbVec A b (m + 1) -
          (lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).toEuclideanLin y) := by
  have hAVm := congrArg (fun M : Matrix I (Fin m) ℝ ↦ M.toEuclideanLin y)
    (mul_lanczosBasis_eq_rect A b m)
  have hgrade : A * lanczosBasis A b (m + 1) =
      lanczosBasis A b (m + 1) * lanczosTridiag A b (m + 1) := by
    rw [hm]; exact mul_lanczosBasis_grade hA hb
  have hAVm1 := congrArg (fun M : Matrix I (Fin (m + 1)) ℝ ↦
      M.toEuclideanLin ((lanczosRectTridiag A b m).toEuclideanLin y)) hgrade
  have hAb : (lanczosBasis A b (m + 1)).toEuclideanLin (lanczosAbVec A b (m + 1)) =
      A.toEuclideanLin b := by
    rw [hm]; exact lanczosBasis_toEuclideanLin_lanczosAbVec_grade hA hb
  simp only [toEuclideanLin_mul_apply] at hAVm hAVm1
  rw [map_sub, map_sub, hAb, hAVm, hAVm1, toEuclideanLin_mul_apply]

/-- Norm identity for `\eqref{eq:Ar2}` when `m + 1 = lanczosGrade A b`. -/
theorem norm_toEuclideanLin_A_residual_pred_grade_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖A.toEuclideanLin (b - A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin y))‖ =
      ‖(lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).toEuclideanLin y -
        lanczosAbVec A b (m + 1)‖ := by
  rw [toEuclideanLin_A_residual_pred_grade_eq hA hb hm y,
    norm_lanczosBasis_toEuclideanLin hA hb hm.le, norm_sub_rev]

/-- Representation `\eqref{eq:Ar3}` at grade $\ell = \mathrm{lanczosGrade}(A, b)$:
$A(b - A V_\ell y) = V_\ell(\beta_1 T_\ell e_1 - T_\ell^2 y)$. -/
theorem toEuclideanLin_A_residual_grade_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    (y : EuclideanSpace ℝ (Fin (lanczosGrade A b))) :
    A.toEuclideanLin
        (b - A.toEuclideanLin ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin y)) =
      (lanczosBasis A b (lanczosGrade A b)).toEuclideanLin
        (lanczosAbVec A b (lanczosGrade A b) -
          (lanczosTridiag A b (lanczosGrade A b) ^ 2).toEuclideanLin y) := by
  let ℓ := lanczosGrade A b
  have hAV1 := congrArg (fun M : Matrix I (Fin ℓ) ℝ ↦ M.toEuclideanLin y)
    (mul_lanczosBasis_grade hA hb)
  have hAV2 := congrArg (fun M : Matrix I (Fin ℓ) ℝ ↦
      M.toEuclideanLin ((lanczosTridiag A b ℓ).toEuclideanLin y))
    (mul_lanczosBasis_grade hA hb)
  simp only [toEuclideanLin_mul_apply] at hAV1 hAV2
  rw [map_sub, map_sub, lanczosBasis_toEuclideanLin_lanczosAbVec_grade hA hb, hAV1, hAV2,
    toEuclideanLin_pow_two_apply]

/-- Norm identity for `\eqref{eq:Ar3}` at grade $\ell = \mathrm{lanczosGrade}(A, b)$. -/
theorem norm_toEuclideanLin_A_residual_grade_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    (y : EuclideanSpace ℝ (Fin (lanczosGrade A b))) :
    ‖A.toEuclideanLin
        (b - A.toEuclideanLin ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin y))‖ =
      ‖(lanczosTridiag A b (lanczosGrade A b) ^ 2).toEuclideanLin y -
        lanczosAbVec A b (lanczosGrade A b)‖ := by
  rw [toEuclideanLin_A_residual_grade_eq hA hb y,
    norm_lanczosBasis_toEuclideanLin hA hb le_rfl, norm_sub_rev]

end ResidualIdentities

/-! ### 4. Full Column Rank and Consistency Theorems -/

section RankAndConsistency

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Injectivity of `T_{k+2,k+1} T_{k+1,k}` when `k + 2 ≤ lanczosGrade A b`
(`\label{theorem:TT_full_rank1}`, `minares.tex:454–457`). -/
theorem lanczosRectTridiag_mul_mulVec_injective {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b) :
    Function.Injective (lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k).mulVec := by
  intro x y hxy
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy
  exact lanczosRectTridiag_mulVec_injective hA hb (by omega)
    (lanczosRectTridiag_mulVec_injective hA hb (by omega) hxy)

/-- Full column rank of `T_{k+2,k+1} T_{k+1,k}` for `k + 2 ≤ lanczosGrade A b`
(`\label{theorem:TT_full_rank1}`, `minares.tex:454–457`). -/
theorem rank_lanczosRectTridiag_mul {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b) :
    (lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k).rank = k := by
  rw [Matrix.rank,
    LinearMap.finrank_range_of_inj (lanczosRectTridiag_mul_mulVec_injective hA hb hk),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Injectivity of `T_{m+1} T_{m+1,m}` when `m + 1 = lanczosGrade A b`
(`\label{theorem:TT_full_rank2}`, `minares.tex:467–470`). -/
theorem lanczosTridiag_mul_rect_mulVec_injective {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    Function.Injective (lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).mulVec := by
  intro x y hxy
  let z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (x - y)
  have hz0 : (lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).toEuclideanLin z = 0 := by
    apply WithLp.ofLp_injective 2
    simpa only [toEuclideanLin, toLpLin_apply, z, WithLp.ofLp_zero, mulVec_sub, sub_eq_zero]
      using hxy
  have hAVm : A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin z) =
      (lanczosBasis A b (m + 1)).toEuclideanLin ((lanczosRectTridiag A b m).toEuclideanLin z) := by
    simpa only [toEuclideanLin_mul_apply] using
      congrArg (fun M : Matrix I (Fin m) ℝ ↦ M.toEuclideanLin z) (mul_lanczosBasis_eq_rect A b m)
  have hgrade : A * lanczosBasis A b (m + 1) =
      lanczosBasis A b (m + 1) * lanczosTridiag A b (m + 1) := by
    rw [hm]; exact mul_lanczosBasis_grade hA hb
  have hAAVm : A.toEuclideanLin (A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin z)) = 0 := by
    have hstep := congrArg (fun M : Matrix I (Fin (m + 1)) ℝ ↦
        M.toEuclideanLin ((lanczosRectTridiag A b m).toEuclideanLin z)) hgrade
    simp only [toEuclideanLin_mul_apply] at hstep
    rw [hAVm, hstep,
      ← toEuclideanLin_mul_apply (lanczosTridiag A b (m + 1)) (lanczosRectTridiag A b m), hz0,
      map_zero]
  have hAVm_zero : A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin z) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← inner_toEuclideanLin_symm hA, hAAVm, inner_zero_right]
  have hrect_zero : (lanczosRectTridiag A b m).toEuclideanLin z = 0 := by
    rw [hAVm] at hAVm_zero
    have hnorm := norm_lanczosBasis_toEuclideanLin hA hb hm.le
      ((lanczosRectTridiag A b m).toEuclideanLin z)
    rw [hAVm_zero, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm.symm
  have hmul_zero : lanczosRectTridiag A b m *ᵥ (x - y) = lanczosRectTridiag A b m *ᵥ 0 := by
    rw [mulVec_zero]; exact congrArg WithLp.ofLp hrect_zero
  exact sub_eq_zero.mp (lanczosRectTridiag_mulVec_injective hA hb (by omega) hmul_zero)

/-- Full column rank `m = ℓ - 1` of `T_{m+1} T_{m+1,m}` when `m + 1 = lanczosGrade A b`
(`\label{theorem:TT_full_rank2}`, `minares.tex:467–470`). -/
theorem rank_lanczosTridiag_mul_rect {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    (lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).rank = m := by
  rw [Matrix.rank,
    LinearMap.finrank_range_of_inj (lanczosTridiag_mul_rect_mulVec_injective hA hb hm),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Unconditional consistency of `T_ℓ^2 y_ℓ = lanczosAbVec A b ℓ` at grade `ℓ = lanczosGrade A b`,
even when `T_ℓ` is singular (`\label{theorem:Ar=0}`, `minares.tex:480–483`). -/
theorem exists_sq_lanczosTridiag_grade_eq_lanczosAbVec {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    ∃ y : EuclideanSpace ℝ (Fin (lanczosGrade A b)),
      (lanczosTridiag A b (lanczosGrade A b) ^ 2).toEuclideanLin y =
        lanczosAbVec A b (lanczosGrade A b) := by
  set ℓ := lanczosGrade A b
  set T := lanczosTridiag A b ℓ
  let e0 : EuclideanSpace ℝ (Fin ℓ) := EuclideanSpace.single ⟨0, lanczosGrade_pos hA hb⟩
    (lanczosBeta A b 0)
  refine ⟨T.pinv.toEuclideanLin e0, ?_⟩
  have hTH : Tᴴ = T := conjTranspose_eq_self_of_isSymm (isSymm_lanczosTridiag A b ℓ)
  have hmul : T ^ 2 * T.pinv = T := by
    calc T ^ 2 * T.pinv = Tᴴ * T * T.pinv := by rw [sq, hTH]
      _ = Tᴴ := conjTranspose_mul_self_mul_pinv T
      _ = T := hTH
  rw [← toEuclideanLin_mul_apply, hmul, lanczosAbVec_grade_eq_tridiag A hA hb]

end RankAndConsistency

/-! ### 5. MinAres Subproblems `\eqref{eq:sub1}`–`\eqref{eq:sub3}` and Krylov Optimality -/

section Subproblems

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Solution vector `y_k` of the first MinAres subproblem `\eqref{eq:sub1}` (`k + 2 ≤ ℓ`):
`(T_{k+2,k+1} T_{k+1,k})⁺ (lanczosAbVec A b (k + 2))`. -/
def minaresSub1Y (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    EuclideanSpace ℝ (Fin k) :=
  (lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k).pinv.toEuclideanLin
    (lanczosAbVec A b (k + 2))

/-- Definitional expansion of `minaresSub1Y`. -/
theorem minaresSub1Y_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    minaresSub1Y A b k =
      (lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k).pinv.toEuclideanLin
        (lanczosAbVec A b (k + 2)) := by rfl

/-- Solution vector `y_m` of the penultimate MinAres subproblem `\eqref{eq:sub2}` (`m + 1 = ℓ`):
`(T_{m+1} T_{m+1,m})⁺ (lanczosAbVec A b (m + 1))`. -/
def minaresSub2Y (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  (lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).pinv.toEuclideanLin
    (lanczosAbVec A b (m + 1))

/-- Definitional expansion of `minaresSub2Y`. -/
theorem minaresSub2Y_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    minaresSub2Y A b m =
      (lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).pinv.toEuclideanLin
        (lanczosAbVec A b (m + 1)) := by rfl

/-- Minimum-norm solution vector `y_ℓ` of the final MinAres subproblem `\eqref{eq:sub3}` at grade
`ℓ = lanczosGrade A b`: `(T_ℓ ^ 2)⁺ (lanczosAbVec A b ℓ)`. -/
def minaresSub3Y (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ (Fin (lanczosGrade A b)) :=
  (lanczosTridiag A b (lanczosGrade A b) ^ 2).pinv.toEuclideanLin
    (lanczosAbVec A b (lanczosGrade A b))

/-- Definitional expansion of `minaresSub3Y`. -/
theorem minaresSub3Y_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    minaresSub3Y A b =
      (lanczosTridiag A b (lanczosGrade A b) ^ 2).pinv.toEuclideanLin
        (lanczosAbVec A b (lanczosGrade A b)) := by rfl

/-- `minaresSub1Y A b k` is a least-squares solution of `\eqref{eq:sub1}`. -/
theorem isLeastSquaresSol_minaresSub1Y (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    (lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k).IsLeastSquaresSol
      (lanczosAbVec A b (k + 2)) (minaresSub1Y A b k) := by
  exact isLeastSquaresSol_pinv _ _

/-- Unique least-squares characterization of `minaresSub1Y A b k` for `k + 2 ≤ lanczosGrade A b`
(`\eqref{eq:sub1}`). -/
theorem eq_minaresSub1Y_iff_isLeastSquaresSol {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b)
    (y : EuclideanSpace ℝ (Fin k)) :
    y = minaresSub1Y A b k ↔
      (lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k).IsLeastSquaresSol
        (lanczosAbVec A b (k + 2)) y := by
  exact eq_pinv_iff_isLeastSquaresSol_of_mulVec_injective
    (lanczosRectTridiag_mul_mulVec_injective hA hb hk) _ y

/-- Unique solvability of subproblem `\eqref{eq:sub1}` when `k + 2 ≤ lanczosGrade A b`. -/
theorem existsUnique_isLeastSquaresSol_sub1 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b) :
    ∃! y : EuclideanSpace ℝ (Fin k),
      (lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k).IsLeastSquaresSol
        (lanczosAbVec A b (k + 2)) y :=
  ⟨minaresSub1Y A b k, isLeastSquaresSol_minaresSub1Y A b k,
    fun y hy ↦ (eq_minaresSub1Y_iff_isLeastSquaresSol hA hb hk y).mpr hy⟩

/-- For `k + 2 ≤ lanczosGrade A b`, `x_k = V_k (minaresSub1Y A b k)` lies in $\mathcal{K}_k(A, b)$.
-/
theorem lanczosBasis_minaresSub1Y_mem_krylovSubspace {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b) :
    (lanczosBasis A b k).toEuclideanLin (minaresSub1Y A b k) ∈
      Module.End.krylovSubspace A.toEuclideanLin b k := by
  rw [← range_lanczosBasis_toEuclideanLin hA hb (by omega)]
  exact ⟨minaresSub1Y A b k, rfl⟩

/-- Krylov optimality of `x_k = V_k (minaresSub1Y A b k)` for `k + 2 ≤ lanczosGrade A b`:
`x_k` minimizes `‖A(b - A x)‖` over `x ∈ Module.End.krylovSubspace A.toEuclideanLin b k`. -/
theorem norm_A_residual_lanczosBasis_minaresSub1Y_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b)
    {x : EuclideanSpace ℝ I} (hx : x ∈ Module.End.krylovSubspace A.toEuclideanLin b k) :
    ‖A.toEuclideanLin
        (b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin (minaresSub1Y A b k)))‖ ≤
      ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ := by
  rw [← range_lanczosBasis_toEuclideanLin hA hb (by omega)] at hx
  rcases hx with ⟨y, rfl⟩
  rw [norm_toEuclideanLin_A_residual_eq hA hb hk, norm_toEuclideanLin_A_residual_eq hA hb hk]
  exact isLeastSquaresSol_minaresSub1Y A b k y

/-- For `k + 2 ≤ lanczosGrade A b`, `V_k (minaresSub1Y A b k)` is the unique minimizer of
`‖A(b - A x)‖` over `Module.End.krylovSubspace A.toEuclideanLin b k`. -/
theorem eq_lanczosBasis_minaresSub1Y_iff_krylov_min {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b)
    (x : EuclideanSpace ℝ I) :
    x = (lanczosBasis A b k).toEuclideanLin (minaresSub1Y A b k) ↔
      x ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
        ∀ z ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
          ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ≤
            ‖A.toEuclideanLin (b - A.toEuclideanLin z)‖ := by
  refine ⟨fun hx ↦ hx ▸ ⟨lanczosBasis_minaresSub1Y_mem_krylovSubspace hA hb hk,
    fun _ hz ↦ norm_A_residual_lanczosBasis_minaresSub1Y_le hA hb hk hz⟩, fun ⟨hx, hmin⟩ ↦ ?_⟩
  rw [← range_lanczosBasis_toEuclideanLin hA hb (by omega)] at hx
  rcases hx with ⟨y, rfl⟩
  refine congrArg (lanczosBasis A b k).toEuclideanLin
    ((eq_minaresSub1Y_iff_isLeastSquaresSol hA hb hk y).mpr fun w ↦ ?_)
  have hw : (lanczosBasis A b k).toEuclideanLin w ∈
      Module.End.krylovSubspace A.toEuclideanLin b k := by
    rw [← range_lanczosBasis_toEuclideanLin hA hb (by omega)]; exact ⟨w, rfl⟩
  simpa only [norm_toEuclideanLin_A_residual_eq hA hb hk] using hmin _ hw

/-- Existence and uniqueness of the Krylov $A$-residual minimizer for `k + 2 ≤ lanczosGrade A b`. -/
theorem existsUnique_krylov_min_A_residual_sub1 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b) :
    ∃! x : EuclideanSpace ℝ I,
      x ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
        ∀ z ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
          ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ≤
            ‖A.toEuclideanLin (b - A.toEuclideanLin z)‖ :=
  ⟨(lanczosBasis A b k).toEuclideanLin (minaresSub1Y A b k),
    ⟨lanczosBasis_minaresSub1Y_mem_krylovSubspace hA hb hk,
      fun _ hz ↦ norm_A_residual_lanczosBasis_minaresSub1Y_le hA hb hk hz⟩,
    fun x hx ↦ (eq_lanczosBasis_minaresSub1Y_iff_krylov_min hA hb hk x).mpr hx⟩

/-- `minaresSub2Y A b m` is a least-squares solution of `\eqref{eq:sub2}`. -/
theorem isLeastSquaresSol_minaresSub2Y (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    (lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).IsLeastSquaresSol
      (lanczosAbVec A b (m + 1)) (minaresSub2Y A b m) := by
  exact isLeastSquaresSol_pinv _ _

/-- Unique least-squares characterization of `minaresSub2Y A b m` when `m + 1 = lanczosGrade A b`
(`\eqref{eq:sub2}`). -/
theorem eq_minaresSub2Y_iff_isLeastSquaresSol {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b)
    (y : EuclideanSpace ℝ (Fin m)) :
    y = minaresSub2Y A b m ↔
      (lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).IsLeastSquaresSol
        (lanczosAbVec A b (m + 1)) y := by
  exact eq_pinv_iff_isLeastSquaresSol_of_mulVec_injective
    (lanczosTridiag_mul_rect_mulVec_injective hA hb hm) _ y

/-- Unique solvability of subproblem `\eqref{eq:sub2}` when `m + 1 = lanczosGrade A b`. -/
theorem existsUnique_isLeastSquaresSol_sub2 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    ∃! y : EuclideanSpace ℝ (Fin m),
      (lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m).IsLeastSquaresSol
        (lanczosAbVec A b (m + 1)) y :=
  ⟨minaresSub2Y A b m, isLeastSquaresSol_minaresSub2Y A b m,
    fun y hy ↦ (eq_minaresSub2Y_iff_isLeastSquaresSol hA hb hm y).mpr hy⟩

/-- When `m + 1 = lanczosGrade A b`, `V_m (minaresSub2Y A b m)` lies in $\mathcal{K}_m(A, b)$. -/
theorem lanczosBasis_minaresSub2Y_mem_krylovSubspace {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    (lanczosBasis A b m).toEuclideanLin (minaresSub2Y A b m) ∈
      Module.End.krylovSubspace A.toEuclideanLin b m := by
  rw [← range_lanczosBasis_toEuclideanLin hA hb (by omega)]
  exact ⟨minaresSub2Y A b m, rfl⟩

/-- Krylov optimality of `V_m (minaresSub2Y A b m)` when `m + 1 = lanczosGrade A b`:
`V_m (minaresSub2Y A b m)` minimizes `‖A(b - A x)‖` over `Module.End.krylovSubspace A b m`. -/
theorem norm_A_residual_lanczosBasis_minaresSub2Y_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b)
    {x : EuclideanSpace ℝ I} (hx : x ∈ Module.End.krylovSubspace A.toEuclideanLin b m) :
    ‖A.toEuclideanLin
        (b - A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin (minaresSub2Y A b m)))‖ ≤
      ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ := by
  rw [← range_lanczosBasis_toEuclideanLin hA hb (by omega)] at hx
  rcases hx with ⟨y, rfl⟩
  rw [norm_toEuclideanLin_A_residual_pred_grade_eq hA hb hm,
    norm_toEuclideanLin_A_residual_pred_grade_eq hA hb hm]
  exact isLeastSquaresSol_minaresSub2Y A b m y

/-- When `m + 1 = lanczosGrade A b`, `V_m (minaresSub2Y A b m)` is the unique minimizer of
`‖A(b - A x)‖` over `Module.End.krylovSubspace A.toEuclideanLin b m`. -/
theorem eq_lanczosBasis_minaresSub2Y_iff_krylov_min {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b)
    (x : EuclideanSpace ℝ I) :
    x = (lanczosBasis A b m).toEuclideanLin (minaresSub2Y A b m) ↔
      x ∈ Module.End.krylovSubspace A.toEuclideanLin b m ∧
        ∀ z ∈ Module.End.krylovSubspace A.toEuclideanLin b m,
          ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ≤
            ‖A.toEuclideanLin (b - A.toEuclideanLin z)‖ := by
  refine ⟨fun hx ↦ hx ▸ ⟨lanczosBasis_minaresSub2Y_mem_krylovSubspace hA hb hm,
    fun _ hz ↦ norm_A_residual_lanczosBasis_minaresSub2Y_le hA hb hm hz⟩, fun ⟨hx, hmin⟩ ↦ ?_⟩
  rw [← range_lanczosBasis_toEuclideanLin hA hb (by omega)] at hx
  rcases hx with ⟨y, rfl⟩
  refine congrArg (lanczosBasis A b m).toEuclideanLin
    ((eq_minaresSub2Y_iff_isLeastSquaresSol hA hb hm y).mpr fun w ↦ ?_)
  have hw : (lanczosBasis A b m).toEuclideanLin w ∈
      Module.End.krylovSubspace A.toEuclideanLin b m := by
    rw [← range_lanczosBasis_toEuclideanLin hA hb (by omega)]; exact ⟨w, rfl⟩
  simpa only [norm_toEuclideanLin_A_residual_pred_grade_eq hA hb hm] using hmin _ hw

/-- Existence and uniqueness of the Krylov $A$-residual minimizer when `m + 1 = lanczosGrade A b`.
-/
theorem existsUnique_krylov_min_A_residual_sub2 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    ∃! x : EuclideanSpace ℝ I,
      x ∈ Module.End.krylovSubspace A.toEuclideanLin b m ∧
        ∀ z ∈ Module.End.krylovSubspace A.toEuclideanLin b m,
          ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ≤
            ‖A.toEuclideanLin (b - A.toEuclideanLin z)‖ :=
  ⟨(lanczosBasis A b m).toEuclideanLin (minaresSub2Y A b m),
    ⟨lanczosBasis_minaresSub2Y_mem_krylovSubspace hA hb hm,
      fun _ hz ↦ norm_A_residual_lanczosBasis_minaresSub2Y_le hA hb hm hz⟩,
    fun x hx ↦ (eq_lanczosBasis_minaresSub2Y_iff_krylov_min hA hb hm x).mpr hx⟩

/-- At grade `ℓ = lanczosGrade A b`, `minaresSub3Y A b` exactly solves the consistent linear system
`T_ℓ^2 y = lanczosAbVec A b ℓ` (`\eqref{eq:sub3}`). -/
theorem sq_lanczosTridiag_grade_minaresSub3Y {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    (lanczosTridiag A b (lanczosGrade A b) ^ 2).toEuclideanLin (minaresSub3Y A b) =
      lanczosAbVec A b (lanczosGrade A b) := by
  exact toEuclideanLin_pinv_of_mem_range _ (exists_sq_lanczosTridiag_grade_eq_lanczosAbVec hA hb)

/-- `minaresSub3Y A b` has minimal Euclidean norm among all solutions of
`T_ℓ^2 y = lanczosAbVec A b ℓ` (`\eqref{eq:sub3}`). -/
theorem norm_minaresSub3Y_le_of_sq_eq {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I}
    {y : EuclideanSpace ℝ (Fin (lanczosGrade A b))}
    (hy : (lanczosTridiag A b (lanczosGrade A b) ^ 2).toEuclideanLin y =
      lanczosAbVec A b (lanczosGrade A b)) :
    ‖minaresSub3Y A b‖ ≤ ‖y‖ := by
  exact norm_pinv_toEuclideanLin_le (isLeastSquaresSol_of_toEuclideanLin_eq hy)

/-- Characterization of `minaresSub3Y A b` as the unique minimum-norm solution of `\eqref{eq:sub3}`.
-/
theorem eq_minaresSub3Y_iff {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    (y : EuclideanSpace ℝ (Fin (lanczosGrade A b))) :
    y = minaresSub3Y A b ↔
      (lanczosTridiag A b (lanczosGrade A b) ^ 2).toEuclideanLin y =
          lanczosAbVec A b (lanczosGrade A b) ∧
        ∀ z : EuclideanSpace ℝ (Fin (lanczosGrade A b)),
          (lanczosTridiag A b (lanczosGrade A b) ^ 2).toEuclideanLin z =
              lanczosAbVec A b (lanczosGrade A b) →
            ‖y‖ ≤ ‖z‖ := by
  refine ⟨fun hy ↦ hy ▸ ⟨sq_lanczosTridiag_grade_minaresSub3Y hA hb,
    fun _ hz ↦ norm_minaresSub3Y_le_of_sq_eq hz⟩, fun ⟨hy, hmin⟩ ↦ ?_⟩
  have hls : (lanczosTridiag A b (lanczosGrade A b) ^ 2).IsLeastSquaresSol
      (lanczosAbVec A b (lanczosGrade A b)) y :=
    isLeastSquaresSol_of_toEuclideanLin_eq hy
  rw [minaresSub3Y_def]
  exact (norm_eq_norm_pinv_iff_eq hls).mp
    (le_antisymm (hmin _ (sq_lanczosTridiag_grade_minaresSub3Y hA hb))
      (norm_pinv_toEuclideanLin_le hls))

/-- Unique solvability of the final minimum-norm subproblem `\eqref{eq:sub3}`. -/
theorem existsUnique_sq_lanczosTridiag_grade_minNorm {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    ∃! y : EuclideanSpace ℝ (Fin (lanczosGrade A b)),
      (lanczosTridiag A b (lanczosGrade A b) ^ 2).toEuclideanLin y =
          lanczosAbVec A b (lanczosGrade A b) ∧
        ∀ z : EuclideanSpace ℝ (Fin (lanczosGrade A b)),
          (lanczosTridiag A b (lanczosGrade A b) ^ 2).toEuclideanLin z =
              lanczosAbVec A b (lanczosGrade A b) →
            ‖y‖ ≤ ‖z‖ :=
  ⟨minaresSub3Y A b,
    ⟨sq_lanczosTridiag_grade_minaresSub3Y hA hb, fun _ hz ↦ norm_minaresSub3Y_le_of_sq_eq hz⟩,
    fun y hy ↦ (eq_minaresSub3Y_iff hA hb y).mpr hy⟩

/-- Exact pseudoinverse reduction at grade `ℓ = lanczosGrade A b`:
`minaresSub3Y A b = T_ℓ⁺ (β₀ e₀)`. -/
theorem minaresSub3Y_eq_pinv_single {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    minaresSub3Y A b =
      (lanczosTridiag A b (lanczosGrade A b)).pinv.toEuclideanLin
        (EuclideanSpace.single ⟨0, lanczosGrade_pos hA hb⟩ (lanczosBeta A b 0)) := by
  set ℓ := lanczosGrade A b
  set T := lanczosTridiag A b ℓ
  let e0 : EuclideanSpace ℝ (Fin ℓ) := EuclideanSpace.single ⟨0, lanczosGrade_pos hA hb⟩
    (lanczosBeta A b 0)
  have hT : T.IsSymm := isSymm_lanczosTridiag A b ℓ
  have hTH : Tᴴ = T := conjTranspose_eq_self_of_isSymm hT
  refine ((eq_minaresSub3Y_iff hA hb (T.pinv.toEuclideanLin e0)).mpr ⟨?_, fun z hz ↦ ?_⟩).symm
  · have hmul : T ^ 2 * T.pinv = T := by
      calc T ^ 2 * T.pinv = Tᴴ * T * T.pinv := by rw [sq, hTH]
        _ = Tᴴ := conjTranspose_mul_self_mul_pinv T
        _ = T := hTH
    rw [← toEuclideanLin_mul_apply, hmul, lanczosAbVec_grade_eq_tridiag A hA hb]
  · rw [lanczosAbVec_grade_eq_tridiag A hA hb] at hz
    exact norm_pinv_toEuclideanLin_le ((sq_toEuclideanLin_eq_iff_isLeastSquaresSol hT e0 z).mp hz)

/-- At grade `ℓ = lanczosGrade A b`, the $A$-residual of `x_ℓ = V_ℓ (minaresSub3Y A b)` vanishes
(`minares.tex:510`: $A r_\ell = 0$). -/
theorem toEuclideanLin_A_residual_minaresSub3Y_eq_zero {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    A.toEuclideanLin
        (b - A.toEuclideanLin
          ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b))) = 0 := by
  rw [toEuclideanLin_A_residual_grade_eq hA hb (minaresSub3Y A b),
    sq_lanczosTridiag_grade_minaresSub3Y hA hb, sub_self, map_zero]

/-- At grade `ℓ = lanczosGrade A b`, `x_ℓ = V_ℓ (minaresSub3Y A b)` solves `(A ^ 2) x_ℓ = A b`
(`minares.tex:510–511`). -/
theorem lanczosBasis_minaresSub3Y_solves_normal_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    (A ^ 2).toEuclideanLin
        ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b)) =
      A.toEuclideanLin b := by
  have hres := toEuclideanLin_A_residual_minaresSub3Y_eq_zero hA hb
  rw [map_sub, ← toEuclideanLin_pow_two_apply, sub_eq_zero] at hres
  exact hres.symm

/-- Exact pseudoinverse identification at grade `ℓ = lanczosGrade A b` (`minares.tex:511`):
`V_ℓ (minaresSub3Y A b) = A⁺ b`, the unique minimum-norm solution of `\eqref{eq:AAx=Ab}`. -/
theorem lanczosBasis_minaresSub3Y_eq_pinv {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    (lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b) =
      A.pinv.toEuclideanLin b := by
  set ℓ := lanczosGrade A b
  set V := lanczosBasis A b ℓ
  set T := lanczosTridiag A b ℓ
  let e0 : EuclideanSpace ℝ (Fin ℓ) := EuclideanSpace.single ⟨0, lanczosGrade_pos hA hb⟩
    (lanczosBeta A b 0)
  let xℓ := V.toEuclideanLin (minaresSub3Y A b)
  have hxℓ_sol : (A ^ 2).toEuclideanLin xℓ = A.toEuclideanLin b :=
    lanczosBasis_minaresSub3Y_solves_normal_eq hA hb
  have hxℓ_ls : A.IsLeastSquaresSol b xℓ :=
    (sq_toEuclideanLin_eq_iff_isLeastSquaresSol hA b xℓ).mp hxℓ_sol
  let w : EuclideanSpace ℝ I := V.toEuclideanLin ((T.pinv * T.pinv).toEuclideanLin e0)
  have hxℓ_range : xℓ = A.toEuclideanLin w := by
    change V.toEuclideanLin (minaresSub3Y A b) = A.toEuclideanLin w
    rw [minaresSub3Y_eq_pinv_single hA hb,
      pinv_eq_mul_pinv_sq_of_isSymm (isSymm_lanczosTridiag A b ℓ), toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply, ← mul_lanczosBasis_grade hA hb, toEuclideanLin_mul_apply]
  refine (eq_pinv_toEuclideanLin_iff_normal_eq_and_norm_le hA b xℓ).mpr ⟨hxℓ_sol, fun z hz ↦ ?_⟩
  have hz_ls : A.IsLeastSquaresSol b z :=
    (sq_toEuclideanLin_eq_iff_isLeastSquaresSol hA b z).mp hz
  have hAz : A.toEuclideanLin (z - xℓ) = 0 := by
    rw [map_sub, isLeastSquaresSol_iff_toEuclideanLin_eq.mp hz_ls,
      isLeastSquaresSol_iff_toEuclideanLin_eq.mp hxℓ_ls, sub_self]
  have horth : ⟪xℓ, z - xℓ⟫_ℝ = 0 := by
    calc ⟪xℓ, z - xℓ⟫_ℝ = ⟪A.toEuclideanLin w, z - xℓ⟫_ℝ :=
          congrArg (fun u ↦ ⟪u, z - xℓ⟫_ℝ) hxℓ_range
      _ = ⟪w, A.toEuclideanLin (z - xℓ)⟫_ℝ := (inner_toEuclideanLin_symm hA w (z - xℓ)).symm
      _ = 0 := by rw [hAz, inner_zero_right]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hpyth : ‖z‖ ^ 2 = ‖xℓ‖ ^ 2 + ‖z - xℓ‖ ^ 2 := by
    conv_lhs => rw [(add_sub_cancel xℓ z).symm]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth, ← sq, ← sq]
  linarith [sq_nonneg ‖z - xℓ‖]

/-- When `b ∈ range(A)`, `T_ℓ` is invertible and `minaresSub3Y A b = T_ℓ⁻¹ (β₀ e₀)`
(proof of `\label{theorem:minlength_consistent}`, `minares.tex:899`). -/
theorem minaresSub3Y_eq_inv_single_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hb_range : b ∈ LinearMap.range A.toEuclideanLin) :
    minaresSub3Y A b =
      (lanczosTridiag A b (lanczosGrade A b))⁻¹.toEuclideanLin
        (EuclideanSpace.single ⟨0, lanczosGrade_pos hA hb⟩ (lanczosBeta A b 0)) := by
  have hunit : IsUnit (lanczosTridiag A b (lanczosGrade A b)) :=
    (isUnit_lanczosTridiag_grade_iff_mem_range hA hb).mpr hb_range
  rw [minaresSub3Y_eq_pinv_single hA hb, hunit.pinv_eq_inv]

/-- When `b ∈ range(A)`, `minaresSub3Y A b` solves the MINRES tridiagonal system
`T_ℓ y_ℓ = β₀ e₀` (`minares.tex:899`). -/
theorem lanczosTridiag_grade_minaresSub3Y_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hb_range : b ∈ LinearMap.range A.toEuclideanLin) :
    (lanczosTridiag A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b) =
      EuclideanSpace.single ⟨0, lanczosGrade_pos hA hb⟩ (lanczosBeta A b 0) := by
  set T := lanczosTridiag A b (lanczosGrade A b)
  have hdet : IsUnit T.det :=
    (Matrix.isUnit_iff_isUnit_det T).mp
      ((isUnit_lanczosTridiag_grade_iff_mem_range hA hb).mpr hb_range)
  rw [minaresSub3Y_eq_inv_single_of_mem_range hA hb hb_range, ← toEuclideanLin_mul_apply,
    mul_nonsing_inv T hdet]
  simp [toEuclideanLin, toLpLin_one]

/-- When `b ∈ range(A)`, `x_ℓ = V_ℓ (minaresSub3Y A b)` solves `A x_ℓ = b`
(`\label{theorem:minlength_consistent}`, `minares.tex:894–896`). -/
theorem toEuclideanLin_lanczosBasis_minaresSub3Y_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hb_range : b ∈ LinearMap.range A.toEuclideanLin) :
    A.toEuclideanLin
        ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b)) = b := by
  rw [lanczosBasis_minaresSub3Y_eq_pinv hA hb]
  exact toEuclideanLin_pinv_of_mem_range A hb_range

/-- For any solution `x` of `A x = b`, `‖V_ℓ (minaresSub3Y A b)‖ ≤ ‖x‖`
(`\label{theorem:minlength_consistent}`, `minares.tex:894–896`). -/
theorem norm_lanczosBasis_minaresSub3Y_le_of_toEuclideanLin_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {x : EuclideanSpace ℝ I}
    (hx : A.toEuclideanLin x = b) :
    ‖(lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b)‖ ≤ ‖x‖ := by
  rw [lanczosBasis_minaresSub3Y_eq_pinv hA hb]
  exact norm_pinv_toEuclideanLin_le (isLeastSquaresSol_of_toEuclideanLin_eq hx)

/-- Subproblem-level consistent minimum-length theorem (`\label{theorem:minlength_consistent}`,
`minares.tex:894–896`): when `b ∈ range(A)`, `x_ℓ = V_ℓ (minaresSub3Y A b)` satisfies `A x_ℓ = b`
and minimizes `‖x‖` among all solutions of `A x = b`. -/
theorem lanczosBasis_minaresSub3Y_consistent_minNorm {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hb_range : b ∈ LinearMap.range A.toEuclideanLin) :
    A.toEuclideanLin
        ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b)) = b ∧
      ∀ x : EuclideanSpace ℝ I, A.toEuclideanLin x = b →
        ‖(lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b)‖ ≤ ‖x‖ :=
  ⟨toEuclideanLin_lanczosBasis_minaresSub3Y_of_mem_range hA hb hb_range,
    fun _ hx ↦ norm_lanczosBasis_minaresSub3Y_le_of_toEuclideanLin_eq hA hb hx⟩

/-- When `b ∈ range(A)`, `x_ℓ = V_ℓ (minaresSub3Y A b)` is the unique minimum-norm solution of
`A x = b`. -/
theorem existsUnique_consistent_minNorm_eq_lanczosBasis_minaresSub3Y {A : Matrix I I ℝ}
    (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    (hb_range : b ∈ LinearMap.range A.toEuclideanLin) :
    ∃! x : EuclideanSpace ℝ I,
      A.toEuclideanLin x = b ∧
        ∀ z : EuclideanSpace ℝ I, A.toEuclideanLin z = b → ‖x‖ ≤ ‖z‖ := by
  refine ⟨(lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b),
    lanczosBasis_minaresSub3Y_consistent_minNorm hA hb hb_range, ?_⟩
  rintro x ⟨hx, hmin⟩
  have hls : A.IsLeastSquaresSol b x := isLeastSquaresSol_of_toEuclideanLin_eq hx
  have hxℓ_eq : A.toEuclideanLin
      ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b)) = b :=
    toEuclideanLin_lanczosBasis_minaresSub3Y_of_mem_range hA hb hb_range
  rw [lanczosBasis_minaresSub3Y_eq_pinv hA hb]
  refine (norm_eq_norm_pinv_iff_eq hls).mp (le_antisymm ?_ (norm_pinv_toEuclideanLin_le hls))
  rw [← lanczosBasis_minaresSub3Y_eq_pinv hA hb]
  exact hmin _ hxℓ_eq

end Subproblems

end Papers.arxiv_2310_01757

end
