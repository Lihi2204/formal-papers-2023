module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningshan Wang, Reza Hamrah, Amit K. Sanyal,
   Mark N. Glauser, "Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$
   with Fast Finite-Time Stability", arXiv:2306.08090, https://arxiv.org/abs/2306.08090v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2306_08090.HolderMaps
public import Papers.arxiv_2306_08090.LyapunovStability

/-!
# Hurwitz Companion Matrices, Augmented Block Lyapunov Equations, and Schur Dissipation

Under standard Lean axioms, this module formalizes the $2 \times 2$ Hurwitz companion matrix
$\mathcal{A}^*$, its continuous-time Lyapunov equation $(\mathcal{A}^*)^\top \mathcal{P}^* +
\mathcal{P}^* \mathcal{A}^* = -\mathcal{Q}^*$, the Kronecker-style block augmentation
`augmentMatrix2` to $\mathbb{R}^{2n \times 2n}$, the quadratic Hölder Lyapunov candidate
$V(e_1, e_2) = \zeta^\top \mathcal{P} \zeta$, the commuting symmetric product factorization
$\bar{\mathcal{Q}}(e_1) = \mathcal{Q} \mathcal{D}(e_1)$, and the algebraic FFTS dissipation bound
from Section III of Wang, Hamrah, Sanyal, and Glauser (`arXiv:2306.08090v1`).

## Main declarations

* `Papers.arxiv_2306_08090.companionMatrix2`,
  `Papers.arxiv_2306_08090.isHurwitzStable_companionMatrix2_iff`,
  `Papers.arxiv_2306_08090.lyapunovSol2`,
  `Papers.arxiv_2306_08090.existsUnique_posDef_lyapunovEq2`:
  $2 \times 2$ Hurwitz companion matrix $\mathcal{A}^*$ and unique positive-definite Lyapunov
  solution $\mathcal{P}^*$.
* `Papers.arxiv_2306_08090.augmentMatrix2`, `Papers.arxiv_2306_08090.augmentedLyapunovEq`,
  `Papers.arxiv_2306_08090.minEigenvalue_augmentMatrix2`,
  `Papers.arxiv_2306_08090.maxEigenvalue_augmentMatrix2`:
  block augmentation from $\mathbb{R}^{2 \times 2}$ to $\mathbb{R}^{2n \times 2n}$ and eigenvalue
  preservation.
* `Papers.arxiv_2306_08090.diffZeta`, `Papers.arxiv_2306_08090.diffDiagJacobian`,
  `Papers.arxiv_2306_08090.diffLyapunov`, `Papers.arxiv_2306_08090.diffQBar`,
  `Papers.arxiv_2306_08090.diffGamma1`, `Papers.arxiv_2306_08090.diffGamma2`:
  augmented state $\zeta$, Jacobian block $\mathcal{D}(e_1)$, Lyapunov candidate $V(e_1, e_2)$,
  dissipation matrix $\bar{\mathcal{Q}}(e_1)$, and decay rates $\gamma_1, \gamma_2$.
* `Papers.arxiv_2306_08090.dotProduct_mul_diffDiagJacobian_ge`,
  `Papers.arxiv_2306_08090.minEigenvalue_mul_diffDiagJacobian_ge`,
  `Papers.arxiv_2306_08090.neg_dotProduct_mul_diffDiagJacobian_le`:
  product minimum-eigenvalue inequality and algebraic FFTS dissipation bound.

## Source correspondence

* `IEEE_TCST_FFTSESO.tex`, Section III
  (`\eqref{eqn:A}`–`\eqref{eqn:gamma1 gamma2}`, lines 255–419).

## Formalization Notes

None.
-/

public section

open Set Filter Topology Real Matrix

namespace Papers.arxiv_2306_08090

/-! ### `2 × 2` Hurwitz companion matrix `𝒜*` and continuous-time Lyapunov equation -/

section CompanionAndLyapunov

/-- Companion matrix $\mathcal{A}^* = \begin{bmatrix} -k_1 & 1 \\ -k_2 & 0 \end{bmatrix}$ from
equation `\eqref{eqn:A}`. -/
def companionMatrix2 (k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-k₁, 1; -k₂, 0]

/-- Definitional unfolding of `companionMatrix2`. -/
theorem companionMatrix2_def (k₁ k₂ : ℝ) :
    companionMatrix2 k₁ k₂ = !![-k₁, 1; -k₂, 0] := by rfl

/-- Exact Hurwitz stability characterization: $\mathcal{A}^*$ is Hurwitz stable if and only if
$0 < k_1$ and $0 < k_2$. -/
@[simp]
theorem isHurwitzStable_companionMatrix2_iff (k₁ k₂ : ℝ) :
    (companionMatrix2 k₁ k₂).IsHurwitzStable ↔ 0 < k₁ ∧ 0 < k₂ := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  have heig_poly : ∀ (z : ℂ) (v : Fin 2 → ℂ),
      v ≠ 0 → (companionMatrix2 k₁ k₂).map (algebraMap ℝ ℂ) *ᵥ v = z • v →
        z ^ 2 + (k₁ : ℂ) * z + (k₂ : ℂ) = 0 := by
    intro z v hv hmv
    have h0 : -((k₁ : ℂ) * v 0) + v 1 = z * v 0 := by
      simpa [companionMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmv 0
    have h1 : -((k₂ : ℂ) * v 0) = z * v 1 := by
      simpa [companionMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmv 1
    have hv0 : v 0 ≠ 0 := by
      intro hz0
      apply hv; ext i; fin_cases i
      · exact hz0
      · simp only [hz0, mul_zero, neg_zero, zero_add] at h0; exact h0
    have hv1 : v 1 = (z + k₁) * v 0 := by linear_combination h0
    have hquad : (z ^ 2 + (k₁ : ℂ) * z + (k₂ : ℂ)) * v 0 = 0 := by
      linear_combination -h1 - z * hv1
    exact (mul_eq_zero.1 hquad).resolve_right hv0
  have hmk_eig : ∀ z : ℂ, z ^ 2 + (k₁ : ℂ) * z + (k₂ : ℂ) = 0 →
      (companionMatrix2 k₁ k₂).map (algebraMap ℝ ℂ) *ᵥ ![1, z + k₁] = z • ![1, z + k₁] := by
    intro z hz
    ext i; fin_cases i <;>
      simp [companionMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -hz
  constructor
  · intro hH
    have hk₂ : 0 < k₂ := by
      by_contra hk₂_nlt
      have hk₂_le : k₂ ≤ 0 := le_of_not_gt hk₂_nlt
      let d : ℝ := k₁ ^ 2 - 4 * k₂
      have hd : k₁ ^ 2 ≤ d := by dsimp [d]; linarith
      let r : ℝ := (-k₁ + Real.sqrt d) / 2
      have hsqrt_ge : |k₁| ≤ Real.sqrt d := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hd
      have hr_nn : 0 ≤ r := by dsimp [r]; linarith [le_abs_self k₁]
      have hr_eq : (r : ℂ) ^ 2 + (k₁ : ℂ) * (r : ℂ) + (k₂ : ℂ) = 0 := by
        norm_cast
        have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (le_trans (sq_nonneg k₁) hd)
        dsimp [r]; nlinarith [hsq]
      have hv_ne : (![1, (r : ℂ) + k₁] : Fin 2 → ℂ) ≠ 0 := by
        intro h; have := congrFun h 0; norm_num at this
      have hlt := hH r ![1, (r : ℂ) + k₁] hv_ne (hmk_eig r hr_eq)
      simp at hlt; linarith
    refine ⟨?_, hk₂⟩
    by_contra hk₁_nlt
    have hk₁_le : k₁ ≤ 0 := le_of_not_gt hk₁_nlt
    by_cases hdisc : 0 ≤ k₁ ^ 2 - 4 * k₂
    · let r : ℝ := (-k₁ + Real.sqrt (k₁ ^ 2 - 4 * k₂)) / 2
      have hr_nn : 0 ≤ r := by dsimp [r]; linarith [Real.sqrt_nonneg (k₁ ^ 2 - 4 * k₂)]
      have hr_eq : (r : ℂ) ^ 2 + (k₁ : ℂ) * (r : ℂ) + (k₂ : ℂ) = 0 := by
        norm_cast
        have hsq := Real.sq_sqrt hdisc
        dsimp [r]; nlinarith [hsq]
      have hv_ne : (![1, (r : ℂ) + k₁] : Fin 2 → ℂ) ≠ 0 := by
        intro h; have := congrFun h 0; norm_num at this
      have hlt := hH r ![1, (r : ℂ) + k₁] hv_ne (hmk_eig r hr_eq)
      simp at hlt; linarith
    · have hdisc_lt : k₁ ^ 2 - 4 * k₂ < 0 := lt_of_not_ge hdisc
      let s : ℝ := Real.sqrt (4 * k₂ - k₁ ^ 2) / 2
      let z : ℂ := ⟨-k₁ / 2, s⟩
      have hz_eq : z ^ 2 + (k₁ : ℂ) * z + (k₂ : ℂ) = 0 := by
        rw [Complex.ext_iff]
        have hsq : s ^ 2 = (4 * k₂ - k₁ ^ 2) / 4 := by
          dsimp [s]
          rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
        simp only [z, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im]
        exact ⟨by nlinarith [hsq], by ring⟩
      have hv_ne : (![1, z + k₁] : Fin 2 → ℂ) ≠ 0 := by
        intro h; have := congrFun h 0; norm_num at this
      have hlt := hH z ![1, z + k₁] hv_ne (hmk_eig z hz_eq)
      dsimp [z] at hlt; linarith
  · rintro ⟨hk₁, hk₂⟩ z v hv hmv
    have hpoly := heig_poly z v hv hmv
    have hre := congrArg Complex.re hpoly
    have him := congrArg Complex.im hpoly
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
    have him_fac : z.im * (2 * z.re + k₁) = 0 := by linarith
    rcases mul_eq_zero.1 him_fac with him0 | hre_eq
    · rw [him0] at hre
      by_contra hge
      have hre_nn : 0 ≤ z.re := le_of_not_gt hge
      nlinarith
    · linarith

/-- Explicit closed-form solution $\mathcal{P}^*$ of the $2 \times 2$ Lyapunov equation
$(\mathcal{A}^*)^\top \mathcal{P}^* + \mathcal{P}^* \mathcal{A}^* = -\mathcal{Q}^*$. -/
noncomputable def lyapunovSol2 (k₁ k₂ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Q 0 0 + k₂ * Q 1 1) / (2 * k₁), -Q 1 1 / 2;
     -Q 1 1 / 2, (Q 0 0 + (k₂ + k₁ ^ 2) * Q 1 1 + 2 * k₁ * Q 0 1) / (2 * k₁ * k₂)]

/-- Definitional unfolding of `lyapunovSol2`. -/
theorem lyapunovSol2_def (k₁ k₂ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    lyapunovSol2 k₁ k₂ Q =
      !![(Q 0 0 + k₂ * Q 1 1) / (2 * k₁), -Q 1 1 / 2;
         -Q 1 1 / 2,
         (Q 0 0 + (k₂ + k₁ ^ 2) * Q 1 1 + 2 * k₁ * Q 0 1) / (2 * k₁ * k₂)] := by rfl

/-- Symmetry of `lyapunovSol2 k₁ k₂ Q`. -/
theorem isSymm_lyapunovSol2 (k₁ k₂ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (lyapunovSol2 k₁ k₂ Q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lyapunovSol2]

/-- Exact characterization of symmetric solutions of
$(\mathcal{A}^*)^\top \mathcal{P}^* + \mathcal{P}^* \mathcal{A}^* = -\mathcal{Q}^*$ when
$k_1, k_2 \ne 0$ and $\mathcal{Q}^*$ is symmetric. -/
theorem lyapunovEq2_iff_eq_lyapunovSol2 {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    {Q P : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (companionMatrix2 k₁ k₂)ᵀ * P + P * companionMatrix2 k₁ k₂ = -Q ↔
      P = lyapunovSol2 k₁ k₂ Q := by
  have hQ10 : Q 1 0 = Q 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hQ 0) 1
  have hP10 : P 1 0 = P 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hP 0) 1
  constructor
  · intro heq
    have h00 : -(k₁ * P 0 0) + -(k₂ * P 0 1) + (-(P 0 0 * k₁) + -(P 0 1 * k₂)) = -Q 0 0 := by
      simpa [companionMatrix2, Matrix.mul_apply, Fin.sum_univ_two, hP10] using
        congrFun (congrFun heq 0) 0
    have h01 : -(k₁ * P 0 1) + -(k₂ * P 1 1) + P 0 0 = -Q 0 1 := by
      simpa [companionMatrix2, Matrix.mul_apply, Fin.sum_univ_two, hP10] using
        congrFun (congrFun heq 0) 1
    have h11 : P 0 1 + P 0 1 = -Q 1 1 := by
      simpa [companionMatrix2, Matrix.mul_apply, Fin.sum_univ_two, hP10] using
        congrFun (congrFun heq 1) 1
    have hp01 : P 0 1 = -Q 1 1 / 2 := by linarith
    have hp00 : P 0 0 = (Q 0 0 + k₂ * Q 1 1) / (2 * k₁) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hk₁)]
      linear_combination -h00 - k₂ * h11
    have hp11 : P 1 1 = (Q 0 0 + (k₂ + k₁ ^ 2) * Q 1 1 + 2 * k₁ * Q 0 1) / (2 * k₁ * k₂) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hk₁) hk₂)]
      linear_combination -h00 - 2 * k₁ * h01 - (k₂ + k₁ ^ 2) * h11
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lyapunovSol2, hp00, hp01, hp11, hP10]
  · rintro rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [companionMatrix2, lyapunovSol2, Matrix.mul_apply, Fin.sum_univ_two, hQ10] <;>
      field_simp [hk₁, hk₂] <;> ring

/-- Positive definiteness of `lyapunovSol2 k₁ k₂ Q` when `0 < k₁`, `0 < k₂`, and `Q.PosDef`. -/
theorem posDef_lyapunovSol2 {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    (lyapunovSol2 k₁ k₂ Q).PosDef := by
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.1 hQ.isHermitian
  have hQ10 : Q 1 0 = Q 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hQ_symm 0) 1
  obtain ⟨hQ_tr, hQ_det⟩ := hQ.isHermitian.posDef_fin_two_iff_trace_pos_and_det_pos.1 hQ
  have hQ00 : 0 < Q 0 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      dotProduct_pos_of_posDef hQ (x := ![1, 0])
        (by intro h; have := congrFun h 0; norm_num at this)
  have hQ11 : 0 < Q 1 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      dotProduct_pos_of_posDef hQ (x := ![0, 1])
        (by intro h; have := congrFun h 1; norm_num at this)
  rw [Matrix.trace_fin_two] at hQ_tr
  rw [Matrix.det_fin_two, hQ10, ← sq] at hQ_det
  have hP_herm : (lyapunovSol2 k₁ k₂ Q).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.2 (isSymm_lyapunovSol2 k₁ k₂ Q)
  rw [hP_herm.posDef_fin_two_iff_trace_pos_and_det_pos, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [lyapunovSol2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdet_id :
      4 * k₁ ^ 2 * k₂ *
        ((Q 0 0 + k₂ * Q 1 1) / (2 * k₁) *
          ((Q 0 0 + (k₂ + k₁ ^ 2) * Q 1 1 + 2 * k₁ * Q 0 1) / (2 * k₁ * k₂)) -
            (-Q 1 1 / 2) * (-Q 1 1 / 2)) =
        (Q 0 0 + k₂ * Q 1 1 + k₁ * Q 0 1) ^ 2 + k₁ ^ 2 * (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) := by
    field_simp [hk₁.ne', hk₂.ne']; ring
  have hdet_pos :
      0 < (Q 0 0 + k₂ * Q 1 1) / (2 * k₁) *
        ((Q 0 0 + (k₂ + k₁ ^ 2) * Q 1 1 + 2 * k₁ * Q 0 1) / (2 * k₁ * k₂)) -
          (-Q 1 1 / 2) * (-Q 1 1 / 2) := by
    have hpos_rhs :
        0 < (Q 0 0 + k₂ * Q 1 1 + k₁ * Q 0 1) ^ 2 + k₁ ^ 2 * (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos hk₁) hQ_det)
    rw [← hdet_id] at hpos_rhs
    exact pos_of_mul_pos_right hpos_rhs (by positivity)
  have hp00_pos : 0 < (Q 0 0 + k₂ * Q 1 1) / (2 * k₁) := by positivity
  have hp11_pos :
      0 < (Q 0 0 + (k₂ + k₁ ^ 2) * Q 1 1 + 2 * k₁ * Q 0 1) / (2 * k₁ * k₂) := by
    nlinarith
  exact ⟨add_pos hp00_pos hp11_pos, hdet_pos⟩

/-- **Lyapunov equation existence & uniqueness (`\eqref{eqn:Lyapunov Equation}`)**: for Hurwitz
gains $k_1, k_2 > 0$ and symmetric positive-definite $\mathcal{Q}^* \succ 0$, there exists a unique
positive-definite matrix $\mathcal{P}^* \succ 0$ satisfying
$(\mathcal{A}^*)^\top \mathcal{P}^* + \mathcal{P}^* \mathcal{A}^* = -\mathcal{Q}^*$. -/
theorem existsUnique_posDef_lyapunovEq2 {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    ∃! P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧ (companionMatrix2 k₁ k₂)ᵀ * P + P * companionMatrix2 k₁ k₂ = -Q := by
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.1 hQ.isHermitian
  refine ⟨lyapunovSol2 k₁ k₂ Q, ⟨posDef_lyapunovSol2 hk₁ hk₂ hQ,
    (lyapunovEq2_iff_eq_lyapunovSol2 hk₁.ne' hk₂.ne' hQ_symm
      (isSymm_lyapunovSol2 k₁ k₂ Q)).2 rfl⟩, ?_⟩
  rintro P ⟨hP_pd, hP_eq⟩
  exact (lyapunovEq2_iff_eq_lyapunovSol2 hk₁.ne' hk₂.ne' hQ_symm
    (Matrix.isHermitian_iff_isSymm.1 hP_pd.isHermitian)).1 hP_eq

end CompanionAndLyapunov

/-! ### Augmented `2n × 2n` block matrices, Lyapunov candidate `V`, and Schur dissipation -/

section AugmentedLyapunov

/-- Block augmentation $M \mapsto \begin{bmatrix} M_{00} I_n & M_{01} I_n \\ M_{10} I_n &
M_{11} I_n \end{bmatrix}$ from $\mathbb{R}^{2 \times 2}$ to $\mathbb{R}^{2n \times 2n}$. -/
def augmentMatrix2 (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (M 0 0 • 1) (M 0 1 • 1) (M 1 0 • 1) (M 1 1 • 1)

/-- Definitional unfolding of `augmentMatrix2`. -/
theorem augmentMatrix2_def (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    augmentMatrix2 n M =
      Matrix.fromBlocks (M 0 0 • 1) (M 0 1 • 1) (M 1 0 • 1) (M 1 1 • 1) := by rfl

/-- Transpose compatibility `(augmentMatrix2 n M)ᵀ = augmentMatrix2 n Mᵀ`. -/
theorem augmentMatrix2_transpose (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (augmentMatrix2 n M)ᵀ = augmentMatrix2 n Mᵀ := by
  simp [augmentMatrix2_def, Matrix.fromBlocks_transpose]

/-- Addition compatibility of `augmentMatrix2`. -/
theorem augmentMatrix2_add (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    augmentMatrix2 n (M + N) = augmentMatrix2 n M + augmentMatrix2 n N := by
  simp [augmentMatrix2_def, Matrix.fromBlocks_add, add_smul]

/-- Negation compatibility of `augmentMatrix2`. -/
theorem augmentMatrix2_neg (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    augmentMatrix2 n (-M) = -augmentMatrix2 n M := by
  simp [augmentMatrix2_def, Matrix.fromBlocks_neg, neg_smul]

/-- Multiplication compatibility `augmentMatrix2 n (M * N) = augmentMatrix2 n M *
augmentMatrix2 n N`. -/
theorem augmentMatrix2_mul (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    augmentMatrix2 n (M * N) = augmentMatrix2 n M * augmentMatrix2 n N := by
  simp [augmentMatrix2_def, Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two,
    add_smul, smul_smul, mul_comm]

/-- **Augmented Lyapunov equation (`\eqref{eqn:Augmented Lyapunov Equation}`)**: if
$(\mathcal{A}^*)^\top \mathcal{P}^* + \mathcal{P}^* \mathcal{A}^* = -\mathcal{Q}^*$, then
$\mathcal{A}^\top \mathcal{P} + \mathcal{P} \mathcal{A} = -\mathcal{Q}$. -/
theorem augmentedLyapunovEq (n : ℕ) {A P Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hEq : Aᵀ * P + P * A = -Q) :
    (augmentMatrix2 n A)ᵀ * augmentMatrix2 n P +
      augmentMatrix2 n P * augmentMatrix2 n A = -augmentMatrix2 n Q := by
  rw [augmentMatrix2_transpose, ← augmentMatrix2_mul, ← augmentMatrix2_mul,
    ← augmentMatrix2_add, hEq, augmentMatrix2_neg]

/-- Symmetry of `augmentMatrix2 n M` when `M.IsSymm`. -/
theorem isSymm_augmentMatrix2 (n : ℕ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    (augmentMatrix2 n M).IsSymm := by
  rw [Matrix.IsSymm, augmentMatrix2_transpose, hM.eq]

/-- Hermitianness of `augmentMatrix2 n M` when `M.IsHermitian`. -/
theorem isHermitian_augmentMatrix2 (n : ℕ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    (augmentMatrix2 n M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_augmentMatrix2 n (Matrix.isHermitian_iff_isSymm.1 hM))

private theorem dotProduct_sum_elim_self {n : ℕ} (u v : Fin n → ℝ) :
    dotProduct (Sum.elim u v) (Sum.elim u v) =
      ∑ i : Fin n, dotProduct ![u i, v i] ![u i, v i] := by
  simp only [Fintype.sum_sum_type, dotProduct, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.sum_add_distrib]

/-- Coordinate decomposition of `ζ ⬝ᵥ augmentMatrix2 n M *ᵥ ζ` into a sum of `2 × 2` quadratic
forms. -/
theorem dotProduct_augmentMatrix2_sum_elim {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : Fin n → ℝ) :
    dotProduct (Sum.elim u v) (augmentMatrix2 n M *ᵥ Sum.elim u v) =
      ∑ i : Fin n, dotProduct ![u i, v i] (M *ᵥ ![u i, v i]) := by
  simp only [augmentMatrix2_def, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change dotProduct (Sum.elim u v)
      (Sum.elim (M 0 0 • u + M 0 1 • v) (M 1 0 • u + M 1 1 • v)) = _
  simp only [Fintype.sum_sum_type, dotProduct, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← Finset.sum_add_distrib]

/-- Positive definiteness of `augmentMatrix2 n M` when `M.PosDef`. -/
theorem posDef_augmentMatrix2 (n : ℕ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    (augmentMatrix2 n M).PosDef := by
  cases n with
  | zero =>
      exact ⟨isHermitian_augmentMatrix2 0 hM.isHermitian,
        fun w hw => (hw (Subsingleton.elim w 0)).elim⟩
  | succ m =>
      refine posDef_of_rayleigh_pos (isHermitian_augmentMatrix2 (m + 1) hM.isHermitian)
        hM.minEigenvalue_pos fun z => ?_
      have hdecomp : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext x; cases x <;> rfl
      rw [hdecomp, dotProduct_sum_elim_self, dotProduct_augmentMatrix2_sum_elim, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hM.isHermitian.minEigenvalue_mul_dotProduct_le _

/-- Spectral preservation $\lambda_{\min}(\mathcal{P}) = \lambda_{\min}(\mathcal{P}^*)$ for
$n \ge 1$. -/
theorem minEigenvalue_augmentMatrix2 (n : ℕ) [NeZero n] {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) :
    (isHermitian_augmentMatrix2 n hM).minEigenvalue = hM.minEigenvalue := by
  refine minEigenvalue_eq_of_rayleigh (isHermitian_augmentMatrix2 n hM) (fun z => ?_) ?_
  · have hdecomp : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext x; cases x <;> rfl
    rw [hdecomp, dotProduct_sum_elim_self, dotProduct_augmentMatrix2_sum_elim, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hM.minEigenvalue_mul_dotProduct_le _
  · obtain ⟨k, hk⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    let w : Fin 2 → ℝ := (hM.eigenvectorBasis k).ofLp
    have hw_norm : dotProduct w w = 1 := by
      rw [← euclidNorm_sq, euclidNorm_def]
      have hb : WithLp.toLp 2 w = hM.eigenvectorBasis k := rfl
      rw [hb, hM.eigenvectorBasis.norm_eq_one k, one_pow]
    have hw_eig : M *ᵥ w = hM.minEigenvalue • w := by
      simpa [w, hk] using hM.mulVec_eigenvectorBasis k
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    let u₀ : Fin n → ℝ := Pi.single i₀ (w 0)
    let v₀ : Fin n → ℝ := Pi.single i₀ (w 1)
    let z : Fin n ⊕ Fin n → ℝ := Sum.elim u₀ v₀
    have hz_norm : dotProduct z z = 1 := by
      have hw2 : w 0 * w 0 + w 1 * w 1 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hw_norm
      dsimp [z, u₀, v₀]
      rw [dotProduct_sum_elim_self,
        Finset.sum_eq_single i₀
          (fun i _ hi => by simp [Pi.single_eq_of_ne hi, dotProduct])
          (fun hi => (hi (Finset.mem_univ i₀)).elim)]
      simpa [dotProduct, Fin.sum_univ_two] using hw2
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, dotProduct_zero] at hz_norm; norm_num at hz_norm
    refine ⟨z, hz_ne, ?_⟩
    rw [hz_norm, mul_one]
    dsimp [z]
    rw [dotProduct_augmentMatrix2_sum_elim,
      Finset.sum_eq_single i₀
        (fun i _ hi => by simp [u₀, v₀, Pi.single_eq_of_ne hi, Matrix.mulVec, dotProduct])
        (fun hi => (hi (Finset.mem_univ i₀)).elim)]
    have hvec : ![u₀ i₀, v₀ i₀] = w := by
      ext j; fin_cases j <;> simp [u₀, v₀]
    rw [hvec, hw_eig, dotProduct_smul, smul_eq_mul, hw_norm, mul_one]

/-- Spectral preservation $\lambda_{\max}(\mathcal{P}) = \lambda_{\max}(\mathcal{P}^*)$ for
$n \ge 1$. -/
theorem maxEigenvalue_augmentMatrix2 (n : ℕ) [NeZero n] {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) :
    (isHermitian_augmentMatrix2 n hM).maxEigenvalue = hM.maxEigenvalue := by
  have h := minEigenvalue_augmentMatrix2 n hM.neg
  have hcongr : (isHermitian_augmentMatrix2 n hM.neg).minEigenvalue =
      (isHermitian_augmentMatrix2 n hM).neg.minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (augmentMatrix2_neg n M) _ _
  rw [hcongr, (isHermitian_augmentMatrix2 n hM).minEigenvalue_neg, hM.minEigenvalue_neg] at h
  linarith

/-- Augmented state vector $\zeta = [\phi_1(e_1)^\top, e_2^\top]^\top \in \mathbb{R}^{2n}$. -/
noncomputable def diffZeta {n : ℕ} (p k₃ : ℝ) (e₁ e₂ : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (holderPhi1 p k₃ e₁) e₂

/-- Definitional unfolding of `diffZeta`. -/
theorem diffZeta_def {n : ℕ} (p k₃ : ℝ) (e₁ e₂ : Fin n → ℝ) :
    diffZeta p k₃ e₁ e₂ = Sum.elim (holderPhi1 p k₃ e₁) e₂ := by rfl

/-- Zero characterization `diffZeta p k₃ e₁ e₂ = 0 ↔ e₁ = 0 ∧ e₂ = 0` when `0 < k₃`. -/
theorem diffZeta_eq_zero_iff {n : ℕ} {p k₃ : ℝ} (hk₃ : 0 < k₃) {e₁ e₂ : Fin n → ℝ} :
    diffZeta p k₃ e₁ e₂ = 0 ↔ e₁ = 0 ∧ e₂ = 0 := by
  constructor
  · intro h
    refine ⟨(holderPhi1_eq_zero_iff hk₃).1 (funext fun i => congrFun h (Sum.inl i)),
      funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩
    ext x; cases x <;> simp [diffZeta]

/-- Block-diagonal Jacobian matrix $\mathcal{D}(e_1) = \mathrm{diag}(\phi_1'(e_1), \phi_1'(e_1))$
from equation `\eqref{eqn:D}`. -/
noncomputable def diffDiagJacobian {n : ℕ} (p k₃ : ℝ) (e₁ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (holderPhi1Jacobian p k₃ e₁) 0 0 (holderPhi1Jacobian p k₃ e₁)

/-- Definitional unfolding of `diffDiagJacobian`. -/
theorem diffDiagJacobian_def {n : ℕ} (p k₃ : ℝ) (e₁ : Fin n → ℝ) :
    diffDiagJacobian p k₃ e₁ =
      Matrix.fromBlocks (holderPhi1Jacobian p k₃ e₁) 0 0 (holderPhi1Jacobian p k₃ e₁) := by rfl

/-- Symmetry of `diffDiagJacobian p k₃ e₁`. -/
theorem isSymm_diffDiagJacobian {n : ℕ} (p k₃ : ℝ) (e₁ : Fin n → ℝ) :
    (diffDiagJacobian p k₃ e₁).IsSymm := by
  rw [Matrix.IsSymm, diffDiagJacobian_def, Matrix.fromBlocks_transpose,
    (isSymm_holderPhi1Jacobian p k₃ e₁).eq, Matrix.transpose_zero]

/-- Hermitianness of `diffDiagJacobian p k₃ e₁`. -/
theorem isHermitian_diffDiagJacobian {n : ℕ} (p k₃ : ℝ) (e₁ : Fin n → ℝ) :
    (diffDiagJacobian p k₃ e₁).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_diffDiagJacobian p k₃ e₁)

/-- Spectral identity $\lambda_{\min}\{\mathcal{D}(e_1)\} = \lambda_{\min}\{\phi_1'(e_1)\}$
from equation `\eqref{eqn:D}`. -/
theorem minEigenvalue_diffDiagJacobian {n : ℕ} [NeZero n] (p k₃ : ℝ) (e₁ : Fin n → ℝ) :
    (isHermitian_diffDiagJacobian p k₃ e₁).minEigenvalue =
      (isHermitian_holderPhi1Jacobian p k₃ e₁).minEigenvalue := by
  let hΦ := isHermitian_holderPhi1Jacobian p k₃ e₁
  refine minEigenvalue_eq_of_rayleigh (isHermitian_diffDiagJacobian p k₃ e₁) (fun z => ?_) ?_
  · have hdecomp : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext x; cases x <;> rfl
    rw [hdecomp]
    simp only [diffDiagJacobian_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
      zero_add, Fintype.sum_sum_type, dotProduct, Sum.elim_inl, Sum.elim_inr]
    change hΦ.minEigenvalue * (dotProduct (z ∘ Sum.inl) (z ∘ Sum.inl) +
        dotProduct (z ∘ Sum.inr) (z ∘ Sum.inr)) ≤
      dotProduct (z ∘ Sum.inl) (holderPhi1Jacobian p k₃ e₁ *ᵥ (z ∘ Sum.inl)) +
        dotProduct (z ∘ Sum.inr) (holderPhi1Jacobian p k₃ e₁ *ᵥ (z ∘ Sum.inr))
    linarith [hΦ.minEigenvalue_mul_dotProduct_le (z ∘ Sum.inl),
      hΦ.minEigenvalue_mul_dotProduct_le (z ∘ Sum.inr)]
  · obtain ⟨i, hi⟩ := hΦ.isLeast_range_eigenvalues_minEigenvalue.1
    let v : Fin n → ℝ := (hΦ.eigenvectorBasis i).ofLp
    have hv_norm : dotProduct v v = 1 := by
      rw [← euclidNorm_sq, euclidNorm_def]
      have hb : WithLp.toLp 2 v = hΦ.eigenvectorBasis i := rfl
      rw [hb, hΦ.eigenvectorBasis.norm_eq_one i, one_pow]
    have hv_eig : holderPhi1Jacobian p k₃ e₁ *ᵥ v = hΦ.minEigenvalue • v := by
      simpa [v, hi] using hΦ.mulVec_eigenvectorBasis i
    let z : Fin n ⊕ Fin n → ℝ := Sum.elim v 0
    have hz_ne : z ≠ 0 := by
      intro h0
      have hv0 : v = 0 := funext fun j => congrFun h0 (Sum.inl j)
      rw [hv0, dotProduct_zero] at hv_norm; norm_num at hv_norm
    refine ⟨z, hz_ne, ?_⟩
    simp [z, diffDiagJacobian_def, Matrix.fromBlocks_mulVec, hv_eig, dotProduct_smul, smul_eq_mul]

/-- Differentiator Lyapunov candidate $V(e_1, e_2) = \zeta^\top \mathcal{P} \zeta$ from equation
`\eqref{eqn:Lyapunov FTS Differentiator}`. -/
noncomputable def diffLyapunov {n : ℕ} (p k₃ : ℝ) (Pstar : Matrix (Fin 2) (Fin 2) ℝ)
    (e₁ e₂ : Fin n → ℝ) : ℝ :=
  dotProduct (diffZeta p k₃ e₁ e₂) (augmentMatrix2 n Pstar *ᵥ diffZeta p k₃ e₁ e₂)

/-- Definitional unfolding of `diffLyapunov`. -/
theorem diffLyapunov_def {n : ℕ} (p k₃ : ℝ) (Pstar : Matrix (Fin 2) (Fin 2) ℝ)
    (e₁ e₂ : Fin n → ℝ) :
    diffLyapunov p k₃ Pstar e₁ e₂ =
      dotProduct (diffZeta p k₃ e₁ e₂) (augmentMatrix2 n Pstar *ᵥ diffZeta p k₃ e₁ e₂) := by rfl

/-- `diffLyapunov` vanishes at `(0, 0)`. -/
@[simp]
theorem diffLyapunov_zero {n : ℕ} (p k₃ : ℝ) (Pstar : Matrix (Fin 2) (Fin 2) ℝ) :
    diffLyapunov p k₃ Pstar (0 : Fin n → ℝ) 0 = 0 := by
  simp [diffLyapunov_def, diffZeta_def]

/-- Continuity of `(e₁, e₂) ↦ diffLyapunov p k₃ Pstar e₁ e₂` on `ℝⁿ × ℝⁿ` for `1 < p`. -/
theorem continuous_diffLyapunov {n : ℕ} {p : ℝ} (hp₁ : 1 < p) (k₃ : ℝ)
    (Pstar : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => diffLyapunov p k₃ Pstar z.1 z.2) := by
  have hc_zeta : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => diffZeta p k₃ z.1 z.2) := by
    refine continuous_pi fun idx => ?_
    cases idx with
    | inl i => exact (continuous_apply i).comp ((continuous_holderPhi1 hp₁ k₃).comp continuous_fst)
    | inr i => exact (continuous_apply i).comp continuous_snd
  have hc_quad : Continuous (fun w : Fin n ⊕ Fin n → ℝ =>
      dotProduct w (augmentMatrix2 n Pstar *ᵥ w)) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  exact hc_quad.comp hc_zeta

/-- **Two-sided quadratic bounds (`\eqref{eqn:Lyapunov Bound 1}`)**:
$\lambda_{\min}(\mathcal{P}^*) \|\zeta\|^2 \le V(e_1, e_2) \le
\lambda_{\max}(\mathcal{P}^*) \|\zeta\|^2$. -/
theorem diffLyapunov_bounds {n : ℕ} [NeZero n] (p k₃ : ℝ) {Pstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Pstar.IsHermitian) (e₁ e₂ : Fin n → ℝ) :
    hP.minEigenvalue * euclidNorm (diffZeta p k₃ e₁ e₂) ^ 2 ≤ diffLyapunov p k₃ Pstar e₁ e₂ ∧
      diffLyapunov p k₃ Pstar e₁ e₂ ≤ hP.maxEigenvalue * euclidNorm (diffZeta p k₃ e₁ e₂) ^ 2 := by
  rw [euclidNorm_sq, diffLyapunov_def, ← minEigenvalue_augmentMatrix2 n hP,
    ← maxEigenvalue_augmentMatrix2 n hP]
  exact ⟨(isHermitian_augmentMatrix2 n hP).minEigenvalue_mul_dotProduct_le _,
    (isHermitian_augmentMatrix2 n hP).dotProduct_le_maxEigenvalue_mul _⟩

/-- **Fractional-power lower bound (`\eqref{eqn:Lyapunov Bound 2}`)**:
$\lambda_{\min}(\mathcal{P}^*) (e_1^\top e_1)^{\frac{p}{3p-2}} \le V(e_1, e_2)$. -/
theorem rpow_dotProduct_le_diffLyapunov {n : ℕ} [NeZero n] {p k₃ : ℝ} (hp₁ : 1 < p) (hk₃ : 0 ≤ k₃)
    {Pstar : Matrix (Fin 2) (Fin 2) ℝ} (hP : Pstar.PosDef) (e₁ e₂ : Fin n → ℝ) :
    hP.isHermitian.minEigenvalue * (dotProduct e₁ e₁) ^ (p / (3 * p - 2)) ≤
      diffLyapunov p k₃ Pstar e₁ e₂ := by
  have hmin_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hlo := (diffLyapunov_bounds p k₃ hP.isHermitian e₁ e₂).1
  rw [diffZeta_def, euclidNorm_sum_elim_sq, euclidNorm_sq, euclidNorm_sq] at hlo
  have hphi := rpow_dotProduct_le_holderPhi1 hp₁ hk₃ e₁
  have he₂ : 0 ≤ dotProduct e₂ e₂ := Finset.sum_nonneg fun i _ => mul_self_nonneg (e₂ i)
  nlinarith

/-- **Quadratic lower bound (`\eqref{eqn:Lyapunov Bound 3}`)**:
$k_3^2 \lambda_{\min}(\mathcal{P}^*) (e_1^\top e_1) \le V(e_1, e_2)$. -/
theorem sq_mul_dotProduct_le_diffLyapunov {n : ℕ} [NeZero n] {p k₃ : ℝ} (hp₁ : 1 < p)
    (hk₃ : 0 ≤ k₃) {Pstar : Matrix (Fin 2) (Fin 2) ℝ} (hP : Pstar.PosDef) (e₁ e₂ : Fin n → ℝ) :
    k₃ ^ 2 * hP.isHermitian.minEigenvalue * dotProduct e₁ e₁ ≤
      diffLyapunov p k₃ Pstar e₁ e₂ := by
  have hmin_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hlo := (diffLyapunov_bounds p k₃ hP.isHermitian e₁ e₂).1
  rw [diffZeta_def, euclidNorm_sum_elim_sq, euclidNorm_sq, euclidNorm_sq] at hlo
  have hphi := sq_mul_dotProduct_le_holderPhi1 hp₁ hk₃ e₁
  have he₂ : 0 ≤ dotProduct e₂ e₂ := Finset.sum_nonneg fun i _ => mul_self_nonneg (e₂ i)
  nlinarith

/-- Positive definiteness `IsPosDefOn` of `(e₁, e₂) ↦ diffLyapunov p k₃ Pstar e₁ e₂` on
`ℝⁿ × ℝⁿ`. -/
theorem isPosDefOn_diffLyapunov {n : ℕ} [NeZero n] {p k₃ : ℝ} (hp₁ : 1 < p) (hk₃ : 0 < k₃)
    {Pstar : Matrix (Fin 2) (Fin 2) ℝ} (hP : Pstar.PosDef) :
    IsPosDefOn (fun z : (Fin n → ℝ) × (Fin n → ℝ) => diffLyapunov p k₃ Pstar z.1 z.2) univ := by
  refine ⟨(continuous_diffLyapunov hp₁ k₃ Pstar).continuousOn, diffLyapunov_zero p k₃ Pstar,
    fun z _ hz => ?_⟩
  have hzeta_ne : diffZeta p k₃ z.1 z.2 ≠ 0 := by
    intro h0
    rcases (diffZeta_eq_zero_iff hk₃).1 h0 with ⟨hz1, hz2⟩
    exact hz (Prod.ext hz1 hz2)
  exact dotProduct_pos_of_posDef (posDef_augmentMatrix2 n hP) hzeta_ne

/-- Commutativity `augmentMatrix2 n M * diffDiagJacobian p k₃ e₁ = diffDiagJacobian p k₃ e₁ *
augmentMatrix2 n M`. -/
theorem augmentMatrix2_mul_diffDiagJacobian {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ)
    (p k₃ : ℝ) (e₁ : Fin n → ℝ) :
    augmentMatrix2 n M * diffDiagJacobian p k₃ e₁ =
      diffDiagJacobian p k₃ e₁ * augmentMatrix2 n M := by
  simp [augmentMatrix2_def, diffDiagJacobian_def, Matrix.fromBlocks_multiply]

/-- Dissipation matrix $\bar{\mathcal{Q}}(e_1) = -((\mathcal{D}(e_1)\mathcal{A})^\top \mathcal{P} +
\mathcal{P} \mathcal{D}(e_1) \mathcal{A})$ from equations `\eqref{eqn:Lyapunov Derivative 1}`–
`\eqref{eqn:bar Q}`. -/
noncomputable def diffQBar {n : ℕ} (p k₁ k₂ k₃ : ℝ) (Pstar : Matrix (Fin 2) (Fin 2) ℝ)
    (e₁ : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  -((diffDiagJacobian p k₃ e₁ * augmentMatrix2 n (companionMatrix2 k₁ k₂))ᵀ *
      augmentMatrix2 n Pstar +
    augmentMatrix2 n Pstar *
      (diffDiagJacobian p k₃ e₁ * augmentMatrix2 n (companionMatrix2 k₁ k₂)))

/-- Definitional unfolding of `diffQBar`. -/
theorem diffQBar_def {n : ℕ} (p k₁ k₂ k₃ : ℝ) (Pstar : Matrix (Fin 2) (Fin 2) ℝ)
    (e₁ : Fin n → ℝ) :
    diffQBar p k₁ k₂ k₃ Pstar e₁ =
      -((diffDiagJacobian p k₃ e₁ * augmentMatrix2 n (companionMatrix2 k₁ k₂))ᵀ *
          augmentMatrix2 n Pstar +
        augmentMatrix2 n Pstar *
          (diffDiagJacobian p k₃ e₁ * augmentMatrix2 n (companionMatrix2 k₁ k₂))) := by rfl

/-- **Dissipation factorization (`\eqref{eqn:bar Q}`)**: when
$(\mathcal{A}^*)^\top \mathcal{P}^* + \mathcal{P}^* \mathcal{A}^* = -\mathcal{Q}^*$,
$\bar{\mathcal{Q}}(e_1) = \mathcal{Q} \mathcal{D}(e_1)$. -/
theorem diffQBar_eq_mul {n : ℕ} (p k₁ k₂ k₃ : ℝ) {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hLyap : (companionMatrix2 k₁ k₂)ᵀ * Pstar + Pstar * companionMatrix2 k₁ k₂ = -Qstar)
    (e₁ : Fin n → ℝ) :
    diffQBar p k₁ k₂ k₃ Pstar e₁ =
      augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁ := by
  have hAug := augmentedLyapunovEq n hLyap
  have hcommP := augmentMatrix2_mul_diffDiagJacobian Pstar p k₃ e₁
  have hcommA := augmentMatrix2_mul_diffDiagJacobian (companionMatrix2 k₁ k₂) p k₃ e₁
  rw [diffQBar_def, Matrix.transpose_mul, (isSymm_diffDiagJacobian p k₃ e₁).eq, ← hcommA,
    Matrix.mul_assoc, ← hcommP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul,
    hAug, Matrix.neg_mul, neg_neg]

/-- Hermitianness of `augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁` when `Qstar.IsHermitian`
(commuting real symmetric matrices). -/
theorem isHermitian_mul_diffDiagJacobian {n : ℕ} (p k₃ : ℝ) {Qstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Qstar.IsHermitian) (e₁ : Fin n → ℝ) :
    (augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
    (isSymm_diffDiagJacobian p k₃ e₁).eq,
    (isSymm_augmentMatrix2 n (Matrix.isHermitian_iff_isSymm.1 hQ)).eq,
    ← augmentMatrix2_mul_diffDiagJacobian]

private theorem nonneg_det_of_binForm_nonneg {r₀₀ r₀₁ r₁₁ : ℝ}
    (hq : ∀ x y : ℝ, 0 ≤ r₀₀ * x ^ 2 + 2 * r₀₁ * x * y + r₁₁ * y ^ 2) :
    0 ≤ r₀₀ ∧ 0 ≤ r₁₁ ∧ 0 ≤ r₀₀ * r₁₁ - r₀₁ ^ 2 := by
  have hr₀₀ : 0 ≤ r₀₀ := by simpa using hq 1 0
  have hr₁₁ : 0 ≤ r₁₁ := by simpa using hq 0 1
  refine ⟨hr₀₀, hr₁₁, ?_⟩
  rcases hr₁₁.eq_or_lt with hr₁₁_eq | hr₁₁_pos
  · rw [← hr₁₁_eq] at hq ⊢
    have htest := hq (2 * r₀₁) (-(r₀₀ + 1))
    have hsimp : r₀₀ * (2 * r₀₁) ^ 2 + 2 * r₀₁ * (2 * r₀₁) * -(r₀₀ + 1) + 0 * (-(r₀₀ + 1)) ^ 2 =
        -4 * r₀₁ ^ 2 := by ring
    rw [hsimp] at htest
    nlinarith
  · have htest := hq r₁₁ (-r₀₁)
    have hsimp : r₀₀ * r₁₁ ^ 2 + 2 * r₀₁ * r₁₁ * -r₀₁ + r₁₁ * (-r₀₁) ^ 2 =
        r₁₁ * (r₀₀ * r₁₁ - r₀₁ ^ 2) := by ring
    rw [hsimp] at htest
    exact nonneg_of_mul_nonneg_right htest hr₁₁_pos

/-- **Quadratic dissipation bound (`\eqref{eqn:Lyapunov Derivative 2}`)**: for $1 < p$, $0 < k_3$,
and $\mathcal{Q}^* \succ 0$,
$\zeta^\top (\mathcal{Q} \mathcal{D}(e_1)) \zeta \ge
\lambda_{\min}(\mathcal{Q}^*) \lambda_{\min}(\phi_1'(e_1)) (\zeta^\top \zeta)$. -/
theorem dotProduct_mul_diffDiagJacobian_ge {n : ℕ} [NeZero n] {p k₃ : ℝ} (hp₁ : 1 < p)
    (hk₃ : 0 < k₃) {Qstar : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Qstar.PosDef) (e₁ : Fin n → ℝ)
    (z : Fin n ⊕ Fin n → ℝ) :
    hQ.isHermitian.minEigenvalue * (isHermitian_holderPhi1Jacobian p k₃ e₁).minEigenvalue *
        dotProduct z z ≤
      dotProduct z ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁) *ᵥ z) := by
  let u : Fin n → ℝ := z ∘ Sum.inl
  let v : Fin n → ℝ := z ∘ Sum.inr
  have hz : z = Sum.elim u v := by ext x; cases x <;> rfl
  let Φ := holderPhi1Jacobian p k₃ e₁
  have hΦ_symm : Φᵀ = Φ := (isSymm_holderPhi1Jacobian p k₃ e₁).eq
  have hΦ_pd := posDef_holderPhi1Jacobian hp₁ hk₃ e₁
  have hQ_symm : Qstar.IsSymm := Matrix.isHermitian_iff_isSymm.1 hQ.isHermitian
  have hQ10 : Qstar 1 0 = Qstar 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hQ_symm 0) 1
  let μQ := hQ.isHermitian.minEigenvalue
  have hμQ_pos : 0 < μQ := hQ.minEigenvalue_pos
  let a : ℝ := dotProduct u (Φ *ᵥ u)
  let b : ℝ := dotProduct u (Φ *ᵥ v)
  let c : ℝ := dotProduct v (Φ *ᵥ v)
  have hvu : dotProduct v (Φ *ᵥ u) = b := by
    rw [Matrix.dotProduct_mulVec, ← hΦ_symm, Matrix.vecMul_transpose, dotProduct_comm]
  have hQD_form :
      dotProduct z ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁) *ᵥ z) =
        Qstar 0 0 * a + 2 * Qstar 0 1 * b + Qstar 1 1 * c := by
    have hmulVec : (augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁) *ᵥ Sum.elim u v =
        Sum.elim (Qstar 0 0 • (Φ *ᵥ u) + Qstar 0 1 • (Φ *ᵥ v))
          (Qstar 1 0 • (Φ *ᵥ u) + Qstar 1 1 • (Φ *ᵥ v)) := by
      simp [augmentMatrix2_def, diffDiagJacobian_def, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Φ]
    rw [hz, hmulVec]
    have hsum : dotProduct (Sum.elim u v)
        (Sum.elim (Qstar 0 0 • (Φ *ᵥ u) + Qstar 0 1 • (Φ *ᵥ v))
          (Qstar 1 0 • (Φ *ᵥ u) + Qstar 1 1 • (Φ *ᵥ v))) =
        dotProduct u (Qstar 0 0 • (Φ *ᵥ u) + Qstar 0 1 • (Φ *ᵥ v)) +
          dotProduct v (Qstar 1 0 • (Φ *ᵥ u) + Qstar 1 1 • (Φ *ᵥ v)) := by
      simp [Fintype.sum_sum_type, dotProduct]
    rw [hsum, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hQ10, hvu]
    dsimp [a, b, c]; ring
  let r₀₀ : ℝ := Qstar 0 0 - μQ
  let r₀₁ : ℝ := Qstar 0 1
  let r₁₁ : ℝ := Qstar 1 1 - μQ
  have hR_quad : ∀ x y : ℝ, 0 ≤ r₀₀ * x ^ 2 + 2 * r₀₁ * x * y + r₁₁ * y ^ 2 := by
    intro x y
    have hq := hQ.isHermitian.minEigenvalue_mul_dotProduct_le ![x, y]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hQ10] at hq
    dsimp [r₀₀, r₀₁, r₁₁, μQ]; nlinarith
  obtain ⟨hr₀₀, hr₁₁, hdetR⟩ := nonneg_det_of_binForm_nonneg hR_quad
  have hΦ_quad : ∀ s t : ℝ, 0 ≤ a * s ^ 2 + 2 * b * s * t + c * t ^ 2 := by
    intro s t
    let w := s • u + t • v
    have hnn : 0 ≤ dotProduct w (Φ *ᵥ w) := by
      by_cases hw : w = 0
      · rw [hw, Matrix.mulVec_zero, dotProduct_zero]
      · exact (dotProduct_pos_of_posDef hΦ_pd hw).le
    have hexp : dotProduct w (Φ *ᵥ w) = a * s ^ 2 + 2 * b * s * t + c * t ^ 2 := by
      dsimp [w]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hvu]; dsimp [a, b, c]; ring
    rwa [← hexp]
  obtain ⟨ha, hc, hdetΦ⟩ := nonneg_det_of_binForm_nonneg hΦ_quad
  have hschur : 0 ≤ r₀₀ * a + 2 * r₀₁ * b + r₁₁ * c := by
    have hprod : 0 ≤ (r₀₀ * a + 2 * r₀₁ * b + r₁₁ * c) *
        (r₀₀ * a - 2 * r₀₁ * b + r₁₁ * c) := by
      have hid : (r₀₀ * a + 2 * r₀₁ * b + r₁₁ * c) * (r₀₀ * a - 2 * r₀₁ * b + r₁₁ * c) =
          (r₀₀ * a - r₁₁ * c) ^ 2 + 4 * (r₀₀ * r₁₁ - r₀₁ ^ 2) * (a * c) +
            4 * r₀₁ ^ 2 * (a * c - b ^ 2) := by ring
      rw [hid]
      positivity
    have hsum : 0 ≤ (r₀₀ * a + 2 * r₀₁ * b + r₁₁ * c) + (r₀₀ * a - 2 * r₀₁ * b + r₁₁ * c) := by
      have : (r₀₀ * a + 2 * r₀₁ * b + r₁₁ * c) + (r₀₀ * a - 2 * r₀₁ * b + r₁₁ * c) =
          2 * (r₀₀ * a + r₁₁ * c) := by ring
      rw [this]; positivity
    by_contra hlt
    have hneg : r₀₀ * a + 2 * r₀₁ * b + r₁₁ * c < 0 := lt_of_not_ge hlt
    nlinarith
  have hac_ge : (isHermitian_holderPhi1Jacobian p k₃ e₁).minEigenvalue * dotProduct z z ≤
      a + c := by
    have hnorm : dotProduct z z = dotProduct u u + dotProduct v v := by
      rw [hz]; simp [Fintype.sum_sum_type, dotProduct]
    rw [hnorm, mul_add]
    exact add_le_add ((isHermitian_holderPhi1Jacobian p k₃ e₁).minEigenvalue_mul_dotProduct_le u)
      ((isHermitian_holderPhi1Jacobian p k₃ e₁).minEigenvalue_mul_dotProduct_le v)
  rw [hQD_form]
  have hsplit : Qstar 0 0 * a + 2 * Qstar 0 1 * b + Qstar 1 1 * c =
      μQ * (a + c) + (r₀₀ * a + 2 * r₀₁ * b + r₁₁ * c) := by
    dsimp [r₀₀, r₀₁, r₁₁]; ring
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hac_ge hμQ_pos.le]

/-- **Product minimum-eigenvalue inequality (`\eqref{eqn:Eigen Inequality 1}`)**:
$0 < \lambda_{\min}(\mathcal{Q}) \lambda_{\min}(\mathcal{D}(e_1)) \le
\lambda_{\min}(\mathcal{Q} \mathcal{D}(e_1))$ for $1 < p$, $0 < k_3$, and $\mathcal{Q}^* \succ 0$.
-/
theorem minEigenvalue_mul_diffDiagJacobian_ge {n : ℕ} [NeZero n] {p k₃ : ℝ} (hp₁ : 1 < p)
    (hk₃ : 0 < k₃) {Qstar : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Qstar.PosDef) (e₁ : Fin n → ℝ) :
    0 < (isHermitian_augmentMatrix2 n hQ.isHermitian).minEigenvalue *
        (isHermitian_diffDiagJacobian p k₃ e₁).minEigenvalue ∧
      (isHermitian_augmentMatrix2 n hQ.isHermitian).minEigenvalue *
          (isHermitian_diffDiagJacobian p k₃ e₁).minEigenvalue ≤
        (isHermitian_mul_diffDiagJacobian p k₃ hQ.isHermitian e₁).minEigenvalue := by
  rw [minEigenvalue_augmentMatrix2 n hQ.isHermitian, minEigenvalue_diffDiagJacobian p k₃ e₁]
  refine ⟨mul_pos hQ.minEigenvalue_pos (posDef_holderPhi1Jacobian hp₁ hk₃ e₁).minEigenvalue_pos,
    le_minEigenvalue_of_rayleigh (isHermitian_mul_diffDiagJacobian p k₃ hQ.isHermitian e₁)
      (dotProduct_mul_diffDiagJacobian_ge hp₁ hk₃ hQ e₁)⟩

/-- Linear decay coefficient
$\gamma_1 = k_3 \frac{\lambda_{\min}(\mathcal{Q}^*)}{\lambda_{\max}(\mathcal{P}^*)}$ from equation
`\eqref{eqn:gamma1 gamma2}`. -/
noncomputable def diffGamma1 (k₃ : ℝ) {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Pstar.IsHermitian) (hQ : Qstar.IsHermitian) : ℝ :=
  k₃ * (hQ.minEigenvalue / hP.maxEigenvalue)

/-- Fractional-power decay coefficient
$\gamma_2 = \frac{\lambda_{\min}(\mathcal{Q}^*) \lambda_{\min}(\mathcal{P}^*)^{\frac{p-1}{p}}}
{\lambda_{\max}(\mathcal{P}^*)} \frac{p}{3p-2}$ from equation `\eqref{eqn:gamma1 gamma2}`. -/
noncomputable def diffGamma2 (p : ℝ) {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Pstar.IsHermitian) (hQ : Qstar.IsHermitian) : ℝ :=
  (hQ.minEigenvalue * hP.minEigenvalue ^ ((p - 1) / p) / hP.maxEigenvalue) * (p / (3 * p - 2))

/-- Definitional unfolding of `diffGamma1`. -/
theorem diffGamma1_def (k₃ : ℝ) {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Pstar.IsHermitian) (hQ : Qstar.IsHermitian) :
    diffGamma1 k₃ hP hQ = k₃ * (hQ.minEigenvalue / hP.maxEigenvalue) := by rfl

/-- Definitional unfolding of `diffGamma2`. -/
theorem diffGamma2_def (p : ℝ) {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Pstar.IsHermitian) (hQ : Qstar.IsHermitian) :
    diffGamma2 p hP hQ =
      (hQ.minEigenvalue * hP.minEigenvalue ^ ((p - 1) / p) / hP.maxEigenvalue) *
        (p / (3 * p - 2)) := by rfl

/-- Strict positivity `0 < diffGamma1` when `0 < k₃`, `Pstar.PosDef`, and `Qstar.PosDef`. -/
theorem diffGamma1_pos {k₃ : ℝ} (hk₃ : 0 < k₃) {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Pstar.PosDef) (hQ : Qstar.PosDef) :
    0 < diffGamma1 k₃ hP.isHermitian hQ.isHermitian := by
  have hPmax : 0 < hP.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue
  exact mul_pos hk₃ (div_pos hQ.minEigenvalue_pos hPmax)

/-- Strict positivity `0 < diffGamma2` when `1 < p`, `Pstar.PosDef`, and `Qstar.PosDef`. -/
theorem diffGamma2_pos {p : ℝ} (hp₁ : 1 < p) {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Pstar.PosDef) (hQ : Qstar.PosDef) :
    0 < diffGamma2 p hP.isHermitian hQ.isHermitian := by
  have hPmin : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hPmax : 0 < hP.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hPmin hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hden : 0 < 3 * p - 2 := by linarith
  exact mul_pos
    (div_pos (mul_pos hQ.minEigenvalue_pos (Real.rpow_pos_of_pos hPmin _)) hPmax)
    (div_pos (by linarith) hden)

/-- **Algebraic Lyapunov dissipation inequality (`\eqref{eqn:Lyapunov Derivative 3}`)**: for
$e_1 \ne 0$, $p \in (1, 2)$, $k_3 > 0$, $\mathcal{P}^* \succ 0$, and $\mathcal{Q}^* \succ 0$,
$-\zeta^\top (\mathcal{Q} \mathcal{D}(e_1)) \zeta \le -\gamma_1 V(e_1, e_2) -
\gamma_2 V(e_1, e_2)^{1/p}$. -/
theorem neg_dotProduct_mul_diffDiagJacobian_le {n : ℕ} [NeZero n] {p k₃ : ℝ} (hp₁ : 1 < p)
    (hk₃ : 0 < k₃) {Pstar Qstar : Matrix (Fin 2) (Fin 2) ℝ} (hP : Pstar.PosDef)
    (hQ : Qstar.PosDef) {e₁ : Fin n → ℝ} (he₁ : e₁ ≠ 0) (e₂ : Fin n → ℝ) :
    -dotProduct (diffZeta p k₃ e₁ e₂)
        ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁) *ᵥ diffZeta p k₃ e₁ e₂) ≤
      -diffGamma1 k₃ hP.isHermitian hQ.isHermitian * diffLyapunov p k₃ Pstar e₁ e₂ -
        diffGamma2 p hP.isHermitian hQ.isHermitian *
          diffLyapunov p k₃ Pstar e₁ e₂ ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hden : 0 < 3 * p - 2 := by linarith
  let V := diffLyapunov p k₃ Pstar e₁ e₂
  let ζ := diffZeta p k₃ e₁ e₂
  have hζ_ne : ζ ≠ 0 := by
    intro h0; exact he₁ ((diffZeta_eq_zero_iff hk₃).1 h0).1
  have hV_pos : 0 < V := dotProduct_pos_of_posDef (posDef_augmentMatrix2 n hP) hζ_ne
  have hPmin : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hPmax : 0 < hP.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hPmin hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hQmin : 0 < hQ.isHermitian.minEigenvalue := hQ.minEigenvalue_pos
  have hV_div_le : V / hP.isHermitian.maxEigenvalue ≤ dotProduct ζ ζ := by
    rw [div_le_iff₀ hPmax, mul_comm, ← euclidNorm_sq]
    exact (diffLyapunov_bounds p k₃ hP.isHermitian e₁ e₂).2
  have hs_pos : 0 < dotProduct e₁ e₁ := dotProduct_self_pos_iff.2 he₁
  have hrpow_le_V : (dotProduct e₁ e₁) ^ (p / (3 * p - 2)) ≤ V / hP.isHermitian.minEigenvalue := by
    rw [le_div_iff₀ hPmin, mul_comm]
    exact rpow_dotProduct_le_diffLyapunov hp₁ hk₃.le hP e₁ e₂
  have hexp_pos : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp_pos.le
  have hrpow_ge : (V / hP.isHermitian.minEigenvalue) ^ ((1 - p) / p) ≤
      (dotProduct e₁ e₁) ^ ((1 - p) / (3 * p - 2)) := by
    have hbase_pos : 0 < (dotProduct e₁ e₁) ^ (p / (3 * p - 2)) :=
      Real.rpow_pos_of_pos hs_pos (p / (3 * p - 2))
    have hpos_pow : ((dotProduct e₁ e₁) ^ (p / (3 * p - 2))) ^ ((p - 1) / p) ≤
        (V / hP.isHermitian.minEigenvalue) ^ ((p - 1) / p) :=
      Real.rpow_le_rpow hbase_pos.le hrpow_le_V hexp_pos
    have hinv : ((V / hP.isHermitian.minEigenvalue) ^ ((p - 1) / p))⁻¹ ≤
        (((dotProduct e₁ e₁) ^ (p / (3 * p - 2))) ^ ((p - 1) / p))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hbase_pos ((p - 1) / p)) hpos_pow
    rw [← Real.rpow_neg (div_pos hV_pos hPmin).le, ← Real.rpow_neg hbase_pos.le,
      ← Real.rpow_mul hs_pos.le, show -((p - 1) / p) = (1 - p) / p by ring,
      show (p / (3 * p - 2)) * ((1 - p) / p) = (1 - p) / (3 * p - 2) by
        rw [div_mul_div_comm, mul_comm p (1 - p), mul_div_mul_right _ _ hp_pos.ne']] at hinv
    exact hinv
  have hV_rpow_id : (V / hP.isHermitian.minEigenvalue) ^ ((1 - p) / p) * V =
      hP.isHermitian.minEigenvalue ^ ((p - 1) / p) * V ^ (1 / p) := by
    have hexp_add : (1 - p) / p + 1 = 1 / p := by
      rw [div_add_one hp_pos.ne']; congr 1; ring
    rw [div_eq_mul_inv, Real.mul_rpow hV_pos.le (inv_pos.2 hPmin).le,
      Real.inv_rpow hPmin.le, ← Real.rpow_neg hPmin.le,
      show -((1 - p) / p) = (p - 1) / p by ring, mul_comm (V ^ _) _, mul_assoc,
      ← Real.rpow_add_one hV_pos.ne', hexp_add]
  have hlo := dotProduct_mul_diffDiagJacobian_ge hp₁ hk₃ hQ e₁ ζ
  rw [minEigenvalue_holderPhi1Jacobian hp₁ he₁] at hlo
  have hcoeff_pos : 0 < k₃ + (dotProduct e₁ e₁) ^ ((1 - p) / (3 * p - 2)) * (p / (3 * p - 2)) :=
    add_pos hk₃ (mul_pos (Real.rpow_pos_of_pos hs_pos _) (div_pos hp_pos hden))
  have hstep1 :
      hQ.isHermitian.minEigenvalue *
          (k₃ + (dotProduct e₁ e₁) ^ ((1 - p) / (3 * p - 2)) * (p / (3 * p - 2))) *
          (V / hP.isHermitian.maxEigenvalue) ≤
        dotProduct ζ ((augmentMatrix2 n Qstar * diffDiagJacobian p k₃ e₁) *ᵥ ζ) :=
    le_trans (mul_le_mul_of_nonneg_left hV_div_le (mul_pos hQmin hcoeff_pos).le) hlo
  have hstep2 :
      diffGamma1 k₃ hP.isHermitian hQ.isHermitian * V +
          diffGamma2 p hP.isHermitian hQ.isHermitian * V ^ (1 / p) ≤
        hQ.isHermitian.minEigenvalue *
          (k₃ + (dotProduct e₁ e₁) ^ ((1 - p) / (3 * p - 2)) * (p / (3 * p - 2))) *
          (V / hP.isHermitian.maxEigenvalue) := by
    have hmul_ge :
        (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) * (p / (3 * p - 2)) *
            (hP.isHermitian.minEigenvalue ^ ((p - 1) / p) * V ^ (1 / p)) ≤
          (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) * (p / (3 * p - 2)) *
            ((dotProduct e₁ e₁) ^ ((1 - p) / (3 * p - 2)) * V) := by
      rw [← hV_rpow_id]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrpow_ge hV_pos.le) ?_
      positivity
    have hlhs : diffGamma1 k₃ hP.isHermitian hQ.isHermitian * V +
        diffGamma2 p hP.isHermitian hQ.isHermitian * V ^ (1 / p) =
        k₃ * (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) * V +
          (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) * (p / (3 * p - 2)) *
            (hP.isHermitian.minEigenvalue ^ ((p - 1) / p) * V ^ (1 / p)) := by
      dsimp [diffGamma1, diffGamma2]; ring
    have hrhs : hQ.isHermitian.minEigenvalue *
        (k₃ + (dotProduct e₁ e₁) ^ ((1 - p) / (3 * p - 2)) * (p / (3 * p - 2))) *
        (V / hP.isHermitian.maxEigenvalue) =
        k₃ * (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) * V +
          (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) * (p / (3 * p - 2)) *
            ((dotProduct e₁ e₁) ^ ((1 - p) / (3 * p - 2)) * V) := by
      ring
    rw [hlhs, hrhs]
    linarith
  linarith

end AugmentedLyapunov

end Papers.arxiv_2306_08090
