module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingyang Chen, Yuncong Li, Miaowen Wen,
   Duoying Zhang, Bingli Jiao, Zhiguo Ding, Theodoros A. Tsiftsis, H. Vincent Poor,
   "Next-Generation Full Duplex Networking System Empowered by Reconfigurable Intelligent
   Surfaces", arXiv:2305.01341 (v1), https://arxiv.org/abs/2305.01341v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01341.Wmmse
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.Matrix.Order

/-!
# RIS Phase-Shift Quadratic Form Reduction

Exact algebraic reformulation of the RIS phase-shift optimization subproblem in the WMMSE
framework from a sum of weighted MSE matrix traces over diagonal phase-shift matrices into an
inhomogeneous Hermitian positive-semidefinite quadratic form on the unit-modulus torus.

## Main declarations

* `Papers.arxiv_2305_01341.trace_diag_conjTranspose_mul_diag_mul`,
  `Papers.arxiv_2305_01341.trace_mul_diag_conjTranspose`,
  `Papers.arxiv_2305_01341.trace_conjTranspose_mul_diag`: diagonal-Hadamard and diagonal-trace
  matrix identities reducing traces in $\mathbf{\Phi} = \mathrm{diag}(\bm{\phi})$ to vector
  bilinear and quadratic forms in $\bm{\phi}$.
* `Papers.arxiv_2305_01341.phaseWeightedMseSum`,
  `Papers.arxiv_2305_01341.wmmseWeightLogDetTerm`,
  `Papers.arxiv_2305_01341.wmmseObjective_eq_phaseConst_sub_phaseWeightedMseSum`: phase-dependent
  weighted MSE trace objective and exact decomposition of `wmmseObjective`.
* `Papers.arxiv_2305_01341.phaseLinearMatrix`, `Papers.arxiv_2305_01341.phaseLinearVec`,
  `Papers.arxiv_2305_01341.phaseQuadMatrix`: closed-form linear coefficient matrix $\mathbf{C}$,
  diagonal vector $\mathbf{c} = \mathrm{diag}(\mathbf{C})$, and Hadamard-structured quadratic
  matrix $\mathbf{\Xi}$.
* `Papers.arxiv_2305_01341.phaseQuadMatrix_isHermitian`,
  `Papers.arxiv_2305_01341.phaseQuadMatrix_posSemidef`: Hermiticity and positive
  semidefiniteness $\mathbf{\Xi} \succeq 0$ under physical SIC attenuation and positive-definite
  WMMSE weights.
* `Papers.arxiv_2305_01341.phaseQuadObj`, `Papers.arxiv_2305_01341.ulDirectMseMatrix`,
  `Papers.arxiv_2305_01341.dlDirectMseMatrix`, `Papers.arxiv_2305_01341.phaseMseConstTerm`,
  `Papers.arxiv_2305_01341.phaseWeightedMseSum_eq_phaseQuadObj_add_const`,
  `Papers.arxiv_2305_01341.wmmseObjective_eq_sub_phaseQuadObj`: quadratic phase objective
  $f(\bm{\phi}) = \mathbf{c}^H \bm{\phi} + \bm{\phi}^H \mathbf{c} + \bm{\phi}^H \mathbf{\Xi}
  \bm{\phi}$, direct-link constant MSE term, and exact expansion identities.
* `Papers.arxiv_2305_01341.IsOptimalPhaseWmmse`, `Papers.arxiv_2305_01341.IsOptimalPhaseMse`,
  `Papers.arxiv_2305_01341.IsOptimalPhaseQuad`,
  `Papers.arxiv_2305_01341.phaseQuadObj_le_iff_wmmseObjective_ge`,
  `Papers.arxiv_2305_01341.isOptimalPhaseQuad_iff_isOptimalPhaseWmmse`,
  `Papers.arxiv_2305_01341.exists_isMinOn_phaseQuadObj`: exact equivalence of the WMMSE and
  unit-modulus quadratic phase subproblems and global attainment on the compact torus.

## Source correspondence

Formalized from `arXiv:2305.01341v1` (`TWC.tex`):

* Section IV introduction (`TWC.tex`, lines 485–536, equations (33)–(38)): `phaseWeightedMseSum`,
  `trace_diag_conjTranspose_mul_diag_mul`, `trace_mul_diag_conjTranspose`,
  `trace_conjTranspose_mul_diag`, `phaseLinearMatrix`, `phaseLinearVec`, `phaseQuadMatrix`,
  `phaseQuadMatrix_isHermitian`, `phaseQuadMatrix_posSemidef`, `phaseQuadObj`,
  `phaseWeightedMseSum_eq_phaseQuadObj_add_const`, `isOptimalPhaseQuad_iff_isOptimalPhaseWmmse`,
  `exists_isMinOn_phaseQuadObj`.
-/

public section

open scoped Matrix ComplexOrder BigOperators

namespace Papers.arxiv_2305_01341

/-! ### 1. Diagonal-Hadamard and Diagonal-Trace Matrix Identities -/

section MatrixPhaseIdentities

private lemma diag_conj_mul_diag_apply {M : ℕ} (D : Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin M → ℂ) (i j : Fin M) :
    ((risPhaseMatrix φ)ᴴ * D * risPhaseMatrix φ) i j = star (φ i) * D i j * φ j := by
  simp [risPhaseMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Diagonal-Hadamard trace identity $\mathrm{Tr}(\mathbf{\Phi}^H \mathbf{D} \mathbf{\Phi}
\mathbf{E}) = \bm{\phi}^H (\mathbf{D} \odot \mathbf{E}^T) \bm{\phi}$ for
$\mathbf{\Phi} = \mathrm{diag}(\bm{\phi})$. -/
theorem trace_diag_conjTranspose_mul_diag_mul {M : ℕ}
    (D E : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    ((risPhaseMatrix φ)ᴴ * D * risPhaseMatrix φ * E).trace =
      star φ ⬝ᵥ ((D ⊙ Eᵀ) *ᵥ φ) := by
  rw [Matrix.trace, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp only [diag_conj_mul_diag_apply, Matrix.mulVec, dotProduct, Matrix.hadamard_apply,
    Matrix.transpose_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right-diagonal trace identity $\mathrm{Tr}(\mathbf{C} \mathbf{\Phi}^H) = \bm{\phi}^H
\mathrm{diag}(\mathbf{C})$ for $\mathbf{\Phi} = \mathrm{diag}(\bm{\phi})$. -/
theorem trace_mul_diag_conjTranspose {M : ℕ}
    (C : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    (C * (risPhaseMatrix φ)ᴴ).trace = star φ ⬝ᵥ Matrix.diag C := by
  simp only [risPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, dotProduct, Pi.star_apply, mul_comm]

/-- Left-diagonal trace identity $\mathrm{Tr}(\mathbf{C}^H \mathbf{\Phi}) =
\mathrm{diag}(\mathbf{C})^H \bm{\phi}$ for $\mathbf{\Phi} = \mathrm{diag}(\bm{\phi})$. -/
theorem trace_conjTranspose_mul_diag {M : ℕ}
    (C : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    (Cᴴ * risPhaseMatrix φ).trace = star (Matrix.diag C) ⬝ᵥ φ := by
  simp only [risPhaseMatrix_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, dotProduct, Pi.star_apply]

private lemma sum_hadamard {α m n : Type*} (s : Finset α)
    (f : α → Matrix m n ℂ) (B : Matrix m n ℂ) :
    (∑ a ∈ s, f a) ⊙ B = ∑ a ∈ s, f a ⊙ B := by
  ext i j
  simp only [Matrix.hadamard_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma hadamard_sum {α m n : Type*} (s : Finset α)
    (A : Matrix m n ℂ) (g : α → Matrix m n ℂ) :
    A ⊙ (∑ a ∈ s, g a) = ∑ a ∈ s, A ⊙ g a := by
  ext i j
  simp only [Matrix.hadamard_apply, Matrix.sum_apply, Finset.mul_sum]

private lemma smul_hadamard_left {m n : Type*} (c : ℂ) (A B : Matrix m n ℂ) :
    (c • A) ⊙ B = c • (A ⊙ B) := by
  ext i j
  simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

private lemma trace_quad_effChan {b r t s : Type*} {M : ℕ}
    [Fintype b] [Fintype r] [Fintype t] [Fintype s]
    {W : Matrix b b ℂ} (hW : W.IsHermitian) (U : Matrix b r ℂ)
    (H : Matrix r t ℂ) (G₁ : Matrix r (Fin M) ℂ) (G₂ : Matrix (Fin M) t ℂ)
    (F : Matrix t s ℂ) (φ : Fin M → ℂ) :
    (W * (U * (((H + G₁ * risPhaseMatrix φ * G₂) * F) *
        ((H + G₁ * risPhaseMatrix φ * G₂) * F)ᴴ) * Uᴴ)).trace =
      (W * (U * ((H * F) * (H * F)ᴴ) * Uᴴ)).trace +
        star (Matrix.diag (G₁ᴴ * Uᴴ * W * U * H * F * Fᴴ * G₂ᴴ)) ⬝ᵥ φ +
        star φ ⬝ᵥ Matrix.diag (G₁ᴴ * Uᴴ * W * U * H * F * Fᴴ * G₂ᴴ) +
        star φ ⬝ᵥ (((G₁ᴴ * Uᴴ * W * U * G₁) ⊙ (G₂ * F * Fᴴ * G₂ᴴ)ᵀ) *ᵥ φ) := by
  let Φ := risPhaseMatrix φ
  let C₀ := G₁ᴴ * Uᴴ * W * U * H * F * Fᴴ * G₂ᴴ
  let D₀ := G₁ᴴ * Uᴴ * W * U * G₁
  let E₀ := G₂ * F * Fᴴ * G₂ᴴ
  have hexp :
      ((H + G₁ * Φ * G₂) * F) * ((H + G₁ * Φ * G₂) * F)ᴴ =
        (H * F) * (H * F)ᴴ +
          (H * F * Fᴴ * G₂ᴴ) * Φᴴ * G₁ᴴ +
          G₁ * Φ * (G₂ * F * Fᴴ * Hᴴ) +
          G₁ * Φ * E₀ * Φᴴ * G₁ᴴ := by
    simp only [E₀, Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
    abel
  have hlin1 :
      (W * (U * ((H * F * Fᴴ * G₂ᴴ) * Φᴴ * G₁ᴴ) * Uᴴ)).trace =
        star φ ⬝ᵥ Matrix.diag C₀ := by
    have hcyc :
        (W * (U * ((H * F * Fᴴ * G₂ᴴ) * Φᴴ * G₁ᴴ) * Uᴴ)).trace = (C₀ * Φᴴ).trace := by
      calc
        (W * (U * ((H * F * Fᴴ * G₂ᴴ) * Φᴴ * G₁ᴴ) * Uᴴ)).trace
            = ((W * U * H * F * Fᴴ * G₂ᴴ * Φᴴ) * (G₁ᴴ * Uᴴ)).trace := by
          simp only [Matrix.mul_assoc]
        _ = ((G₁ᴴ * Uᴴ) * (W * U * H * F * Fᴴ * G₂ᴴ * Φᴴ)).trace :=
          Matrix.trace_mul_comm _ _
        _ = (C₀ * Φᴴ).trace := by simp only [C₀, Matrix.mul_assoc]
    rw [hcyc]
    exact trace_mul_diag_conjTranspose C₀ φ
  have hlin2 :
      (W * (U * (G₁ * Φ * (G₂ * F * Fᴴ * Hᴴ)) * Uᴴ)).trace =
        star (Matrix.diag C₀) ⬝ᵥ φ := by
    have hC₀H : C₀ᴴ = G₂ * F * Fᴴ * Hᴴ * Uᴴ * W * U * G₁ := by
      simp only [C₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hW.eq,
        Matrix.mul_assoc]
    have hcyc :
        (W * (U * (G₁ * Φ * (G₂ * F * Fᴴ * Hᴴ)) * Uᴴ)).trace = (C₀ᴴ * Φ).trace := by
      calc
        (W * (U * (G₁ * Φ * (G₂ * F * Fᴴ * Hᴴ)) * Uᴴ)).trace
            = ((W * U * G₁ * Φ) * (G₂ * F * Fᴴ * Hᴴ * Uᴴ)).trace := by
          simp only [Matrix.mul_assoc]
        _ = ((G₂ * F * Fᴴ * Hᴴ * Uᴴ) * (W * U * G₁ * Φ)).trace :=
          Matrix.trace_mul_comm _ _
        _ = (C₀ᴴ * Φ).trace := by simp only [hC₀H, Matrix.mul_assoc]
    rw [hcyc]
    exact trace_conjTranspose_mul_diag C₀ φ
  have hquad :
      (W * (U * (G₁ * Φ * E₀ * Φᴴ * G₁ᴴ) * Uᴴ)).trace =
        star φ ⬝ᵥ ((D₀ ⊙ E₀ᵀ) *ᵥ φ) := by
    have hcyc :
        (W * (U * (G₁ * Φ * E₀ * Φᴴ * G₁ᴴ) * Uᴴ)).trace =
          (Φᴴ * D₀ * Φ * E₀).trace := by
      calc
        (W * (U * (G₁ * Φ * E₀ * Φᴴ * G₁ᴴ) * Uᴴ)).trace
            = ((W * U * G₁ * Φ * E₀) * (Φᴴ * G₁ᴴ * Uᴴ)).trace := by
          simp only [Matrix.mul_assoc]
        _ = ((Φᴴ * G₁ᴴ * Uᴴ) * (W * U * G₁ * Φ * E₀)).trace :=
          Matrix.trace_mul_comm _ _
        _ = (Φᴴ * D₀ * Φ * E₀).trace := by simp only [D₀, Matrix.mul_assoc]
    rw [hcyc]
    exact trace_diag_conjTranspose_mul_diag_mul D₀ E₀ φ
  change (W * (U * (((H + G₁ * Φ * G₂) * F) * ((H + G₁ * Φ * G₂) * F)ᴴ) * Uᴴ)).trace =
    (W * (U * ((H * F) * (H * F)ᴴ) * Uᴴ)).trace +
      star (Matrix.diag C₀) ⬝ᵥ φ + star φ ⬝ᵥ Matrix.diag C₀ +
      star φ ⬝ᵥ ((D₀ ⊙ E₀ᵀ) *ᵥ φ)
  rw [hexp]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hlin1, hlin2, hquad]
  ring

private lemma trace_cross_effChan {b r t : Type*} {M : ℕ}
    [Fintype b] [Fintype r] [Fintype t]
    {W : Matrix b b ℂ} (hW : W.IsHermitian) (U : Matrix b r ℂ)
    (H : Matrix r t ℂ) (G₁ : Matrix r (Fin M) ℂ) (G₂ : Matrix (Fin M) t ℂ)
    (F : Matrix t b ℂ) (φ : Fin M → ℂ) :
    (W * (-(U * (H + G₁ * risPhaseMatrix φ * G₂) * F) -
        (U * (H + G₁ * risPhaseMatrix φ * G₂) * F)ᴴ)).trace =
      (W * (-(U * H * F) - (U * H * F)ᴴ)).trace +
        star (Matrix.diag (-(G₁ᴴ * Uᴴ * W * Fᴴ * G₂ᴴ))) ⬝ᵥ φ +
        star φ ⬝ᵥ Matrix.diag (-(G₁ᴴ * Uᴴ * W * Fᴴ * G₂ᴴ)) := by
  let Φ := risPhaseMatrix φ
  let C₁ := G₁ᴴ * Uᴴ * W * Fᴴ * G₂ᴴ
  have hexp :
      -(U * (H + G₁ * Φ * G₂) * F) - (U * (H + G₁ * Φ * G₂) * F)ᴴ =
        (-(U * H * F) - (U * H * F)ᴴ) -
          U * G₁ * Φ * G₂ * F - Fᴴ * G₂ᴴ * Φᴴ * G₁ᴴ * Uᴴ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
    abel
  have hlin1 :
      (W * (Fᴴ * G₂ᴴ * Φᴴ * G₁ᴴ * Uᴴ)).trace = star φ ⬝ᵥ Matrix.diag C₁ := by
    have hcyc :
        (W * (Fᴴ * G₂ᴴ * Φᴴ * G₁ᴴ * Uᴴ)).trace = (C₁ * Φᴴ).trace := by
      calc
        (W * (Fᴴ * G₂ᴴ * Φᴴ * G₁ᴴ * Uᴴ)).trace
            = ((W * Fᴴ * G₂ᴴ * Φᴴ) * (G₁ᴴ * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((G₁ᴴ * Uᴴ) * (W * Fᴴ * G₂ᴴ * Φᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = (C₁ * Φᴴ).trace := by simp only [C₁, Matrix.mul_assoc]
    rw [hcyc]
    exact trace_mul_diag_conjTranspose C₁ φ
  have hlin2 :
      (W * (U * G₁ * Φ * G₂ * F)).trace = star (Matrix.diag C₁) ⬝ᵥ φ := by
    have hC₁H : C₁ᴴ = G₂ * F * W * U * G₁ := by
      simp only [C₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hW.eq,
        Matrix.mul_assoc]
    have hcyc :
        (W * (U * G₁ * Φ * G₂ * F)).trace = (C₁ᴴ * Φ).trace := by
      calc
        (W * (U * G₁ * Φ * G₂ * F)).trace
            = ((W * U * G₁ * Φ) * (G₂ * F)).trace := by simp only [Matrix.mul_assoc]
        _ = ((G₂ * F) * (W * U * G₁ * Φ)).trace := Matrix.trace_mul_comm _ _
        _ = (C₁ᴴ * Φ).trace := by simp only [hC₁H, Matrix.mul_assoc]
    rw [hcyc]
    exact trace_conjTranspose_mul_diag C₁ φ
  change (W * (-(U * (H + G₁ * Φ * G₂) * F) - (U * (H + G₁ * Φ * G₂) * F)ᴴ)).trace =
    (W * (-(U * H * F) - (U * H * F)ᴴ)).trace +
      star (Matrix.diag (-C₁)) ⬝ᵥ φ + star φ ⬝ᵥ Matrix.diag (-C₁)
  rw [hexp]
  simp only [Matrix.mul_sub, Matrix.trace_sub, hlin1, hlin2, Matrix.diag_neg, star_neg,
    neg_dotProduct, dotProduct_neg]
  ring

end MatrixPhaseIdentities

/-! ### 2. Phase Weighted MSE Sum and WMMSE Objective Decomposition -/

section PhaseWeightedMse

variable {d : NetworkDimensions}

/-- Phase-optimization weighted MSE trace sum $\sum_{l=1}^L \sum_{k=1}^{K_l^u}
\mathrm{Tr}(\mathbf{W}_{k_l^u} \mathbf{E}_{k_l^u}) + \sum_{l=1}^L \sum_{k=1}^{K_l^d}
\mathrm{Tr}(\mathbf{W}_{k_l^d} \mathbf{E}_{k_l^d})$. -/
noncomputable def phaseWeightedMseSum (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) : ℝ :=
  (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
    Complex.re (W.ulWeight l k * ulMseMatrix ch p F φ U l k).trace) +
  (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
    Complex.re (W.dlWeight l k * dlMseMatrix ch p F φ U l k).trace)

theorem phaseWeightedMseSum_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) :
    phaseWeightedMseSum ch p F φ U W =
      (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
        Complex.re (W.ulWeight l k * ulMseMatrix ch p F φ U l k).trace) +
      (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
        Complex.re (W.dlWeight l k * dlMseMatrix ch p F φ U l k).trace) := by rfl

/-- Phase-independent WMMSE log-determinant and stream-count term
$\sum_{l, k} (\log \det \mathbf{W}_{k_l^d} + b_d) +
\sum_{l, k} (\log \det \mathbf{W}_{k_l^u} + b_u)$. -/
noncomputable def wmmseWeightLogDetTerm (W : WeightMatrices d) : ℝ :=
  (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
    (Real.log (Complex.re (W.dlWeight l k).det) + d.dlStreams)) +
  (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
    (Real.log (Complex.re (W.ulWeight l k).det) + d.ulStreams))

theorem wmmseWeightLogDetTerm_def (W : WeightMatrices d) :
    wmmseWeightLogDetTerm W =
      (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
        (Real.log (Complex.re (W.dlWeight l k).det) + d.dlStreams)) +
      (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
        (Real.log (Complex.re (W.ulWeight l k).det) + d.ulStreams)) := by rfl

/-- Exact decomposition of `wmmseObjective` into the phase-independent weight log-determinant
term minus `phaseWeightedMseSum`. -/
theorem wmmseObjective_eq_phaseConst_sub_phaseWeightedMseSum (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d) :
    wmmseObjective ch p F φ U W =
      wmmseWeightLogDetTerm W - phaseWeightedMseSum ch p F φ U W := by
  rw [wmmseObjective_def, wmmseWeightLogDetTerm_def, phaseWeightedMseSum_def]
  have hdl :
      (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l), dlAuxRate ch p F φ U W l k) =
        (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
          (Real.log (Complex.re (W.dlWeight l k).det) + d.dlStreams)) -
        (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
          Complex.re (W.dlWeight l k * dlMseMatrix ch p F φ U l k).trace) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dlAuxRate_def]
    ring
  have hul :
      (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l), ulAuxRate ch p F φ U W l k) =
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
          (Real.log (Complex.re (W.ulWeight l k).det) + d.ulStreams)) -
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
          Complex.re (W.ulWeight l k * ulMseMatrix ch p F φ U l k).trace) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ulAuxRate_def]
    ring
  rw [hdl, hul]
  ring

end PhaseWeightedMse

/-! ### 3. Linear and Quadratic Phase Matrices and Positive-Semidefiniteness -/

section PhaseMatrices

variable {d : NetworkDimensions}

/-- Linear phase coefficient matrix $\mathbf{C} \in \mathbb{C}^{M \times M}$ collecting all
first-order RIS channel terms in the weighted MSE expansion. -/
noncomputable def phaseLinearMatrix (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d) :
    Matrix (Fin d.risElements) (Fin d.risElements) ℂ :=
  (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
    ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
          ch.hBsBs l j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ) -
      (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k *
        (F.ulTpc l k)ᴴ * (ch.gRisUl l k)ᴴ +
      (∑ i : Fin (d.dlUsers l),
        (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) •
          ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
            ch.hBsBs l l * F.dlTpc l i * (F.dlTpc l i)ᴴ * (ch.gRisBs l)ᴴ)) +
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
          ch.hBsUl l j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ))) +
  (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
    ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k *
          ch.hDlBs l k j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ) +
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k *
          ch.hDlUl l k j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ) -
      (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k *
        (F.dlTpc l k)ᴴ * (ch.gRisBs l)ᴴ))

theorem phaseLinearMatrix_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d) :
    phaseLinearMatrix ch p F U W =
      (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
        ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
            (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
              ch.hBsBs l j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ) -
          (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k *
            (F.ulTpc l k)ᴴ * (ch.gRisUl l k)ᴴ +
          (∑ i : Fin (d.dlUsers l),
            (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) •
              ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
                ch.hBsBs l l * F.dlTpc l i * (F.dlTpc l i)ᴴ * (ch.gRisBs l)ᴴ)) +
          (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
            (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
              ch.hBsUl l j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ))) +
      (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
        ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
            (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k *
              ch.hDlBs l k j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ) +
          (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
            (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k *
              ch.hDlUl l k j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ) -
          (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k *
            (F.dlTpc l k)ᴴ * (ch.gRisBs l)ᴴ)) := by rfl

/-- Linear phase coefficient vector $\mathbf{c} = \mathrm{diag}(\mathbf{C}) \in \mathbb{C}^M$. -/
noncomputable def phaseLinearVec (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d) :
    Fin d.risElements → ℂ :=
  Matrix.diag (phaseLinearMatrix ch p F U W)

theorem phaseLinearVec_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d) :
    phaseLinearVec ch p F U W = Matrix.diag (phaseLinearMatrix ch p F U W) := by rfl

@[simp, grind =]
theorem phaseLinearVec_apply (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d)
    (m : Fin d.risElements) :
    phaseLinearVec ch p F U W m = phaseLinearMatrix ch p F U W m m := by rfl

/-- Quadratic phase coefficient matrix $\mathbf{\Xi} \in \mathbb{C}^{M \times M}$ collecting all
second-order Hadamard-product RIS channel terms in the weighted MSE expansion. -/
noncomputable def phaseQuadMatrix (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d) :
    Matrix (Fin d.risElements) (Fin d.risElements) ℂ :=
  (∑ l : Fin d.numCells,
    ((∑ k : Fin (d.ulUsers l),
        (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) •
          ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k * ch.gBsRis l)) ⊙
      (∑ i : Fin (d.dlUsers l),
        ch.gRisBs l * F.dlTpc l i * (F.dlTpc l i)ᴴ * (ch.gRisBs l)ᴴ)ᵀ)) +
  ((∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
      (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k * ch.gDlRis l k) +
    (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
      (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k * ch.gBsRis l)) ⊙
  ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
      ch.gRisBs j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ) +
    (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      ch.gRisUl j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ))ᵀ

theorem phaseQuadMatrix_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d) :
    phaseQuadMatrix ch p F U W =
      (∑ l : Fin d.numCells,
        ((∑ k : Fin (d.ulUsers l),
            (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) •
              ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k * ch.gBsRis l)) ⊙
          (∑ i : Fin (d.dlUsers l),
            ch.gRisBs l * F.dlTpc l i * (F.dlTpc l i)ᴴ * (ch.gRisBs l)ᴴ)ᵀ)) +
      ((∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
          (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k * ch.gDlRis l k) +
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
          (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k * ch.gBsRis l)) ⊙
      ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
          ch.gRisBs j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ) +
        (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
          ch.gRisUl j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ))ᵀ := by rfl

private lemma isHermitian_sum_univ {α m : Type*} [Fintype α]
    (f : α → Matrix m m ℂ) (hf : ∀ a, (f a).IsHermitian) :
    (∑ a : α, f a).IsHermitian :=
  Finset.sum_induction f (fun M ↦ M.IsHermitian) (fun _ _ ha hb ↦ ha.add hb)
    Matrix.isHermitian_zero fun a _ ↦ hf a

private lemma posSemidef_sum_univ' {α m : Type*} [Fintype α]
    (f : α → Matrix m m ℂ) (hf : ∀ a, (f a).PosSemidef) :
    (∑ a : α, f a).PosSemidef :=
  Finset.sum_induction f (fun M ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun a _ ↦ hf a

private lemma isHermitian_real_smul {m : Type*} (r : ℝ)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) : (((r : ℝ) : ℂ) • A).IsHermitian := by
  change (((r : ℝ) : ℂ) • A)ᴴ = ((r : ℝ) : ℂ) • A
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma posSemidef_gram_weight {b r m : Type*} [Fintype b] [Fintype r] [Finite m]
    {W : Matrix b b ℂ} (hW : W.PosSemidef) (U : Matrix b r ℂ) (G : Matrix r m ℂ) :
    (Gᴴ * Uᴴ * W * U * G).PosSemidef := by
  have heq : Gᴴ * Uᴴ * W * U * G = (U * G)ᴴ * W * (U * G) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]
  exact hW.conjTranspose_mul_mul_same (U * G)

private lemma posSemidef_outer_tpc {m t s : Type*} [Finite m] [Fintype t] [Fintype s]
    (G : Matrix m t ℂ) (F : Matrix t s ℂ) :
    (G * F * Fᴴ * Gᴴ).PosSemidef := by
  have heq : G * F * Fᴴ * Gᴴ = (G * F) * (G * F)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose (G * F)

private lemma sum_sicAttenuation_smul {m : Type*} (p : NetworkNoiseAndSic d)
    (l : Fin d.numCells) (f : Fin d.numCells → Matrix m m ℂ) :
    (∑ j : Fin d.numCells, (sicAttenuation p l j : ℂ) • f j) =
      (∑ j : Fin d.numCells, f j) + (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) • f l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have hrest :
      (∑ j ∈ Finset.univ.erase l, (sicAttenuation p l j : ℂ) • f j) =
        ∑ j ∈ Finset.univ.erase l, f j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sicAttenuation_of_ne p (Finset.ne_of_mem_erase hj), Complex.ofReal_one, one_smul]
  rw [hrest, sicAttenuation_self, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

/-- The quadratic RIS phase matrix $\mathbf{\Xi}$ is Hermitian whenever all WMMSE weight matrices
are positive definite. -/
theorem phaseQuadMatrix_isHermitian (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) :
    (phaseQuadMatrix ch p F U W).IsHermitian := by
  obtain ⟨hWdl, hWul⟩ := (isPosDefWeights_iff W).mp hW
  rw [phaseQuadMatrix_def]
  have hDul : ∀ l k,
      ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k * ch.gBsRis l).IsHermitian :=
    fun l k ↦ (posSemidef_gram_weight (hWul l k).posSemidef _ _).isHermitian
  have hDdl : ∀ l k,
      ((ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k *
        ch.gDlRis l k).IsHermitian :=
    fun l k ↦ (posSemidef_gram_weight (hWdl l k).posSemidef _ _).isHermitian
  have hEdl : ∀ j i,
      (ch.gRisBs j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ).IsHermitian :=
    fun j i ↦ (posSemidef_outer_tpc _ _).isHermitian
  have hEul : ∀ j i,
      (ch.gRisUl j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ).IsHermitian :=
    fun j i ↦ (posSemidef_outer_tpc _ _).isHermitian
  refine Matrix.IsHermitian.add ?_ ?_
  · refine isHermitian_sum_univ _ fun l ↦ Matrix.IsHermitian.hadamard ?_ ?_
    · exact isHermitian_sum_univ _ fun k ↦ isHermitian_real_smul _ (hDul l k)
    · exact (isHermitian_sum_univ _ fun i ↦ hEdl l i).transpose
  · refine Matrix.IsHermitian.hadamard ?_ ?_
    · exact (isHermitian_sum_univ _ fun l ↦ isHermitian_sum_univ _ fun k ↦ hDdl l k).add
        (isHermitian_sum_univ _ fun l ↦ isHermitian_sum_univ _ fun k ↦ hDul l k)
    · exact ((isHermitian_sum_univ _ fun j ↦ isHermitian_sum_univ _ fun i ↦ hEdl j i).add
        (isHermitian_sum_univ _ fun j ↦ isHermitian_sum_univ _ fun i ↦ hEul j i)).transpose

/-- Positive semidefiniteness $\mathbf{\Xi} \succeq 0$ of the quadratic RIS phase matrix under
physical SIC attenuation ($\rho_{l, l} > 1$) and positive-definite WMMSE weights. -/
theorem phaseQuadMatrix_posSemidef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    (phaseQuadMatrix ch p F U W).PosSemidef := by
  obtain ⟨hWdl, hWul⟩ := (isPosDefWeights_iff W).mp hW
  let Dul : Fin d.numCells → Matrix (Fin d.risElements) (Fin d.risElements) ℂ := fun l ↦
    ∑ k : Fin (d.ulUsers l),
      (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k * ch.gBsRis l
  let Ddl : Matrix (Fin d.risElements) (Fin d.risElements) ℂ :=
    ∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
      (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k * ch.gDlRis l k
  let Edl : Fin d.numCells → Matrix (Fin d.risElements) (Fin d.risElements) ℂ := fun j ↦
    ∑ i : Fin (d.dlUsers j), ch.gRisBs j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ
  let Eul : Matrix (Fin d.risElements) (Fin d.risElements) ℂ :=
    ∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      ch.gRisUl j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ
  have hDul : ∀ l, (Dul l).PosSemidef := fun l ↦
    posSemidef_sum_univ' _ fun k ↦ posSemidef_gram_weight (hWul l k).posSemidef _ _
  have hDdl : Ddl.PosSemidef :=
    posSemidef_sum_univ' _ fun l ↦ posSemidef_sum_univ' _ fun k ↦
      posSemidef_gram_weight (hWdl l k).posSemidef _ _
  have hEdl : ∀ j, (Edl j).PosSemidef := fun j ↦
    posSemidef_sum_univ' _ fun i ↦ posSemidef_outer_tpc _ _
  have hEul : Eul.PosSemidef :=
    posSemidef_sum_univ' _ fun j ↦ posSemidef_sum_univ' _ fun i ↦ posSemidef_outer_tpc _ _
  have hdecomp :
      phaseQuadMatrix ch p F U W =
        (∑ l : Fin d.numCells, ∑ j : Fin d.numCells,
          (sicAttenuation p l j : ℂ) • (Dul l ⊙ (Edl j)ᵀ)) +
        Ddl ⊙ ((∑ j : Fin d.numCells, Edl j) + Eul)ᵀ +
        (∑ l : Fin d.numCells, Dul l) ⊙ Eulᵀ := by
    rw [phaseQuadMatrix_def]
    change (∑ l : Fin d.numCells,
        ((∑ k : Fin (d.ulUsers l),
            (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) •
              ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k * ch.gBsRis l)) ⊙
          (Edl l)ᵀ)) +
      (Ddl + ∑ l : Fin d.numCells, Dul l) ⊙ ((∑ j : Fin d.numCells, Edl j) + Eul)ᵀ = _
    have hfirst :
        (∑ l : Fin d.numCells,
          ((∑ k : Fin (d.ulUsers l),
              (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) •
                ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k * ch.gBsRis l)) ⊙
            (Edl l)ᵀ)) =
          ∑ l : Fin d.numCells, (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) • (Dul l ⊙ (Edl l)ᵀ) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.smul_sum, smul_hadamard_left]
    have hsecond :
        (Ddl + ∑ l : Fin d.numCells, Dul l) ⊙ ((∑ j : Fin d.numCells, Edl j) + Eul)ᵀ =
          Ddl ⊙ ((∑ j : Fin d.numCells, Edl j) + Eul)ᵀ +
            (∑ l : Fin d.numCells, ∑ j : Fin d.numCells, Dul l ⊙ (Edl j)ᵀ) +
            (∑ l : Fin d.numCells, Dul l) ⊙ Eulᵀ := by
      rw [Matrix.add_hadamard]
      have hsplit :
          (∑ l : Fin d.numCells, Dul l) ⊙ ((∑ j : Fin d.numCells, Edl j) + Eul)ᵀ =
            (∑ l : Fin d.numCells, ∑ j : Fin d.numCells, Dul l ⊙ (Edl j)ᵀ) +
              (∑ l : Fin d.numCells, Dul l) ⊙ Eulᵀ := by
        rw [Matrix.transpose_add, Matrix.hadamard_add, Matrix.transpose_sum, sum_hadamard]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hadamard_sum]
      rw [hsplit]
      abel
    have hcomb :
        (∑ l : Fin d.numCells, ∑ j : Fin d.numCells,
          (sicAttenuation p l j : ℂ) • (Dul l ⊙ (Edl j)ᵀ)) =
          (∑ l : Fin d.numCells, ∑ j : Fin d.numCells, Dul l ⊙ (Edl j)ᵀ) +
            ∑ l : Fin d.numCells, (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) • (Dul l ⊙ (Edl l)ᵀ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact sum_sicAttenuation_smul p l fun j ↦ Dul l ⊙ (Edl j)ᵀ
    rw [hfirst, hsecond, hcomb]
    abel
  rw [hdecomp]
  have hp1 :
      (∑ l : Fin d.numCells, ∑ j : Fin d.numCells,
        (sicAttenuation p l j : ℂ) • (Dul l ⊙ (Edl j)ᵀ)).PosSemidef := by
    refine posSemidef_sum_univ' _ fun l ↦ posSemidef_sum_univ' _ fun j ↦ ?_
    exact ((hDul l).hadamard (hEdl j).transpose).smul
      (Complex.zero_le_real.mpr (sicAttenuation_pos hp l j).le)
  have hp2 : (Ddl ⊙ ((∑ j : Fin d.numCells, Edl j) + Eul)ᵀ).PosSemidef :=
    hDdl.hadamard ((posSemidef_sum_univ' _ hEdl).add hEul).transpose
  have hp3 : ((∑ l : Fin d.numCells, Dul l) ⊙ Eulᵀ).PosSemidef :=
    (posSemidef_sum_univ' _ hDul).hadamard hEul.transpose
  exact (hp1.add hp2).add hp3

end PhaseMatrices

/-! ### 4. Quadratic Phase Objective and Exact MSE Expansion -/

section PhaseQuadReduction

variable {d : NetworkDimensions}

/-- Inhomogeneous quadratic RIS phase objective
$f(\bm{\phi}) = \mathrm{Re}(\mathbf{c}^H \bm{\phi} + \bm{\phi}^H \mathbf{c} +
\bm{\phi}^H \mathbf{\Xi} \bm{\phi})$. -/
def phaseQuadObj {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (φ : Fin M → ℂ) : ℝ :=
  Complex.re (star c ⬝ᵥ φ + star φ ⬝ᵥ c + star φ ⬝ᵥ (Ξ *ᵥ φ))

theorem phaseQuadObj_def {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (φ : Fin M → ℂ) :
    phaseQuadObj Ξ c φ =
      Complex.re (star c ⬝ᵥ φ + star φ ⬝ᵥ c + star φ ⬝ᵥ (Ξ *ᵥ φ)) := by rfl

private lemma star_dotProduct_star {M : ℕ} (a b : Fin M → ℂ) :
    star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
  simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply, mul_comm]

/-- Representation $f(\bm{\phi}) = 2\,\mathrm{Re}(\bm{\phi}^H \mathbf{c}) +
\mathrm{Re}(\bm{\phi}^H \mathbf{\Xi} \bm{\phi})$. -/
theorem phaseQuadObj_eq_two_re_add_re {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ)
    (c : Fin M → ℂ) (φ : Fin M → ℂ) :
    phaseQuadObj Ξ c φ =
      2 * Complex.re (star φ ⬝ᵥ c) + Complex.re (star φ ⬝ᵥ (Ξ *ᵥ φ)) := by
  rw [phaseQuadObj_def, ← star_dotProduct_star φ c]
  simp only [Complex.add_re, RCLike.star_def, Complex.conj_re]
  ring

/-- When $\mathbf{\Xi}$ is Hermitian, $\mathbf{c}^H \bm{\phi} + \bm{\phi}^H \mathbf{c} +
\bm{\phi}^H \mathbf{\Xi} \bm{\phi}$ has zero imaginary part and equals `(phaseQuadObj Ξ c φ : ℂ)`.
-/
theorem ofReal_phaseQuadObj {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) (φ : Fin M → ℂ) :
    ((phaseQuadObj Ξ c φ : ℝ) : ℂ) =
      star c ⬝ᵥ φ + star φ ⬝ᵥ c + star φ ⬝ᵥ (Ξ *ᵥ φ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, phaseQuadObj_def]
  · rw [Complex.ofReal_im, ← star_dotProduct_star φ c]
    have him : Complex.im (star φ ⬝ᵥ (Ξ *ᵥ φ)) = 0 := by
      simpa [RCLike.star_def] using hΞ.im_star_dotProduct_mulVec_self φ
    simp only [Complex.add_im, RCLike.star_def, Complex.conj_im, him]
    ring

/-- Direct-link uplink MSE matrix for user `(l, k)` obtained when all RIS-reflected links vanish.
-/
noncomputable def ulDirectMseMatrix (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    Matrix (Fin d.ulStreams) (Fin d.ulStreams) ℂ :=
  (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      U.ulDec l k * ((ch.hBsUl l j i * F.ulTpc j i) * (ch.hBsUl l j i * F.ulTpc j i)ᴴ) *
        (U.ulDec l k)ᴴ) +
    (-(U.ulDec l k * (ch.hBsUl l l k * F.ulTpc l k)) -
      (U.ulDec l k * (ch.hBsUl l l k * F.ulTpc l k))ᴴ) +
    (1 + U.ulDec l k *
      ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
          (sicAttenuation p l j : ℂ) •
            ((ch.hBsBs l j * F.dlTpc j i) * (ch.hBsBs l j * F.dlTpc j i)ᴴ)) +
        (p.bsNoiseVar : ℂ) • (1 : Matrix (Fin d.bsRxAntennas) (Fin d.bsRxAntennas) ℂ)) *
      (U.ulDec l k)ᴴ)

theorem ulDirectMseMatrix_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulDirectMseMatrix ch p F U l k =
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
          U.ulDec l k * ((ch.hBsUl l j i * F.ulTpc j i) * (ch.hBsUl l j i * F.ulTpc j i)ᴴ) *
            (U.ulDec l k)ᴴ) +
        (-(U.ulDec l k * (ch.hBsUl l l k * F.ulTpc l k)) -
          (U.ulDec l k * (ch.hBsUl l l k * F.ulTpc l k))ᴴ) +
        (1 + U.ulDec l k *
          ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
              (sicAttenuation p l j : ℂ) •
                ((ch.hBsBs l j * F.dlTpc j i) * (ch.hBsBs l j * F.dlTpc j i)ᴴ)) +
            (p.bsNoiseVar : ℂ) • (1 : Matrix (Fin d.bsRxAntennas) (Fin d.bsRxAntennas) ℂ)) *
          (U.ulDec l k)ᴴ) := by rfl

/-- Direct-link downlink MSE matrix for user `(l, k)` obtained when all RIS-reflected links
vanish. -/
noncomputable def dlDirectMseMatrix (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    Matrix (Fin d.dlStreams) (Fin d.dlStreams) ℂ :=
  (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
      U.dlDec l k * ((ch.hDlBs l k j * F.dlTpc j i) * (ch.hDlBs l k j * F.dlTpc j i)ᴴ) *
        (U.dlDec l k)ᴴ) +
    (-(U.dlDec l k * (ch.hDlBs l k l * F.dlTpc l k)) -
      (U.dlDec l k * (ch.hDlBs l k l * F.dlTpc l k))ᴴ) +
    (1 + U.dlDec l k *
      ((∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
          (ch.hDlUl l k j i * F.ulTpc j i) * (ch.hDlUl l k j i * F.ulTpc j i)ᴴ) +
        (p.userNoiseVar : ℂ) • (1 : Matrix (Fin d.userRxAntennas) (Fin d.userRxAntennas) ℂ)) *
      (U.dlDec l k)ᴴ)

theorem dlDirectMseMatrix_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlDirectMseMatrix ch p F U l k =
      (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
          U.dlDec l k * ((ch.hDlBs l k j * F.dlTpc j i) * (ch.hDlBs l k j * F.dlTpc j i)ᴴ) *
            (U.dlDec l k)ᴴ) +
        (-(U.dlDec l k * (ch.hDlBs l k l * F.dlTpc l k)) -
          (U.dlDec l k * (ch.hDlBs l k l * F.dlTpc l k))ᴴ) +
        (1 + U.dlDec l k *
          ((∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
              (ch.hDlUl l k j i * F.ulTpc j i) * (ch.hDlUl l k j i * F.ulTpc j i)ᴴ) +
            (p.userNoiseVar : ℂ) • (1 : Matrix (Fin d.userRxAntennas) (Fin d.userRxAntennas) ℂ)) *
          (U.dlDec l k)ᴴ) := by rfl

/-- Phase-independent direct-link weighted MSE constant term obtained by setting all RIS-reflected
channel components to zero. -/
noncomputable def phaseMseConstTerm (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d) : ℝ :=
  (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
    Complex.re (W.ulWeight l k * ulDirectMseMatrix ch p F U l k).trace) +
  (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
    Complex.re (W.dlWeight l k * dlDirectMseMatrix ch p F U l k).trace)

theorem phaseMseConstTerm_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d) :
    phaseMseConstTerm ch p F U W =
      (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
        Complex.re (W.ulWeight l k * ulDirectMseMatrix ch p F U l k).trace) +
      (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
        Complex.re (W.dlWeight l k * dlDirectMseMatrix ch p F U l k).trace) := by rfl

private lemma add_sum_sigma_ne {L : ℕ} {K : Fin L → ℕ} {M : Type*} [AddCommMonoid M]
    (f : ∀ j : Fin L, Fin (K j) → M) (l : Fin L) (k : Fin (K l)) :
    f l k + (∑ j : Fin L, ∑ i : Fin (K j),
      if (⟨j, i⟩ : Σ c : Fin L, Fin (K c)) = ⟨l, k⟩ then 0 else f j i) =
      ∑ j : Fin L, ∑ i : Fin (K j), f j i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  rw [← add_assoc]
  congr 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : (⟨l, i⟩ : Σ c : Fin L, Fin (K c)) ≠ ⟨l, k⟩ := by
      intro h
      exact Finset.ne_of_mem_erase hi (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    simp [hne]
  · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : (⟨j, i⟩ : Σ c : Fin L, Fin (K c)) ≠ ⟨l, k⟩ := by
      intro h
      exact Finset.ne_of_mem_erase hj (Sigma.mk.inj_iff.mp h).1
    simp [hne]

private lemma mse_expand_unrestricted {b r : Type*} [Fintype b] [DecidableEq b] [Fintype r]
    {L : ℕ} {K : Fin L → ℕ} (U : Matrix b r ℂ) (B : ∀ j : Fin L, Fin (K j) → Matrix r b ℂ)
    (R : Matrix r r ℂ) (l : Fin L) (k : Fin (K l)) :
    (U * B l k - 1) * (U * B l k - 1)ᴴ +
      U * ((∑ j : Fin L, ∑ i : Fin (K j),
          if (⟨j, i⟩ : Σ c : Fin L, Fin (K c)) = ⟨l, k⟩ then 0 else B j i * (B j i)ᴴ) + R) *
        Uᴴ =
      (∑ j : Fin L, ∑ i : Fin (K j), U * (B j i * (B j i)ᴴ) * Uᴴ) +
        (-(U * B l k) - (U * B l k)ᴴ) + (1 + U * R * Uᴴ) := by
  have hB :
      B l k * (B l k)ᴴ +
        (∑ j : Fin L, ∑ i : Fin (K j),
          if (⟨j, i⟩ : Σ c : Fin L, Fin (K c)) = ⟨l, k⟩ then 0 else B j i * (B j i)ᴴ) =
        ∑ j : Fin L, ∑ i : Fin (K j), B j i * (B j i)ᴴ :=
    add_sum_sigma_ne (fun j i ↦ B j i * (B j i)ᴴ) l k
  have h1 :
      (U * B l k - 1) * (U * B l k - 1)ᴴ =
        U * (B l k * (B l k)ᴴ) * Uᴴ + (-(U * B l k) - (U * B l k)ᴴ) + 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]
    abel
  have h2 :
      U * (B l k * (B l k)ᴴ) * Uᴴ +
        U * (∑ j : Fin L, ∑ i : Fin (K j),
          if (⟨j, i⟩ : Σ c : Fin L, Fin (K c)) = ⟨l, k⟩ then 0 else B j i * (B j i)ᴴ) * Uᴴ =
        ∑ j : Fin L, ∑ i : Fin (K j), U * (B j i * (B j i)ᴴ) * Uᴴ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hB, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
  rw [h1, Matrix.mul_add U _ R, Matrix.add_mul _ (U * R) Uᴴ]
  have h3 :
      U * (B l k * (B l k)ᴴ) * Uᴴ + (-(U * B l k) - (U * B l k)ᴴ) + 1 +
        (U * (∑ j : Fin L, ∑ i : Fin (K j),
            if (⟨j, i⟩ : Σ c : Fin L, Fin (K c)) = ⟨l, k⟩ then 0 else B j i * (B j i)ᴴ) * Uᴴ +
          U * R * Uᴴ) =
        (U * (B l k * (B l k)ᴴ) * Uᴴ +
          U * (∑ j : Fin L, ∑ i : Fin (K j),
            if (⟨j, i⟩ : Σ c : Fin L, Fin (K c)) = ⟨l, k⟩ then 0 else B j i * (B j i)ᴴ) * Uᴴ) +
        (-(U * B l k) - (U * B l k)ᴴ) + (1 + U * R * Uᴴ) := by abel
  rw [h3, h2]

/-- At `φ = 0`, `phaseWeightedMseSum` reduces directly to `phaseMseConstTerm`. -/
theorem phaseWeightedMseSum_zero_eq_phaseMseConstTerm (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (U : DecoderMatrices d)
    (W : WeightMatrices d) :
    phaseWeightedMseSum ch p F 0 U W = phaseMseConstTerm ch p F U W := by
  have hris : risPhaseMatrix (0 : Fin d.risElements → ℂ) = 0 := by
    ext i j
    simp
  have hul : ∀ l k, ulMseMatrix ch p F 0 U l k = ulDirectMseMatrix ch p F U l k := by
    intro l k
    rw [ulMseMatrix_def, ulInterferenceCov_def, ulDirectMseMatrix_def, add_assoc]
    simp only [effChanBsUl_def, effChanBsBs_def, hris, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    simpa only [Matrix.mul_assoc] using
      mse_expand_unrestricted (U.ulDec l k) (fun j i ↦ ch.hBsUl l j i * F.ulTpc j i) _ l k
  have hdl : ∀ l k, dlMseMatrix ch p F 0 U l k = dlDirectMseMatrix ch p F U l k := by
    intro l k
    rw [dlMseMatrix_def, dlInterferenceCov_def, dlDirectMseMatrix_def, add_assoc]
    simp only [effChanDlBs_def, effChanDlUl_def, hris, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    simpa only [Matrix.mul_assoc] using
      mse_expand_unrestricted (U.dlDec l k) (fun j i ↦ ch.hDlBs l k j * F.dlTpc j i) _ l k
  simp_rw [phaseWeightedMseSum_def, phaseMseConstTerm_def, hul, hdl]

/-- Exact quadratic expansion of `phaseWeightedMseSum` in terms of `phaseQuadObj`,
`phaseQuadMatrix` ($\mathbf{\Xi}$), `phaseLinearVec` ($\mathbf{c}$), and `phaseMseConstTerm`. -/
theorem phaseWeightedMseSum_eq_phaseQuadObj_add_const (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    phaseWeightedMseSum ch p F φ U W =
      phaseQuadObj (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) φ +
        phaseMseConstTerm ch p F U W := by
  obtain ⟨hWdl, hWul⟩ := (isPosDefWeights_iff W).mp hW
  let cUlTerm : ∀ l : Fin d.numCells, Fin (d.ulUsers l) →
      Matrix (Fin d.risElements) (Fin d.risElements) ℂ := fun l k ↦
    (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
          ch.hBsBs l j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ) -
      (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k *
        (F.ulTpc l k)ᴴ * (ch.gRisUl l k)ᴴ +
      (∑ i : Fin (d.dlUsers l),
        (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) •
          ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
            ch.hBsBs l l * F.dlTpc l i * (F.dlTpc l i)ᴴ * (ch.gRisBs l)ᴴ)) +
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
          ch.hBsUl l j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ)
  let cDlTerm : ∀ l : Fin d.numCells, Fin (d.dlUsers l) →
      Matrix (Fin d.risElements) (Fin d.risElements) ℂ := fun l k ↦
    (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k *
          ch.hDlBs l k j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ) +
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k *
          ch.hDlUl l k j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ) -
      (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k *
        (F.dlTpc l k)ᴴ * (ch.gRisBs l)ᴴ
  let dUl : ∀ l : Fin d.numCells, Fin (d.ulUsers l) →
      Matrix (Fin d.risElements) (Fin d.risElements) ℂ := fun l k ↦
    (ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k * ch.gBsRis l
  let dDl : ∀ l : Fin d.numCells, Fin (d.dlUsers l) →
      Matrix (Fin d.risElements) (Fin d.risElements) ℂ := fun l k ↦
    (ch.gDlRis l k)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k * U.dlDec l k * ch.gDlRis l k
  let eDl : ∀ j : Fin d.numCells, Fin (d.dlUsers j) →
      Matrix (Fin d.risElements) (Fin d.risElements) ℂ := fun j i ↦
    ch.gRisBs j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ
  let eUl : ∀ j : Fin d.numCells, Fin (d.ulUsers j) →
      Matrix (Fin d.risElements) (Fin d.risElements) ℂ := fun j i ↦
    ch.gRisUl j i * F.ulTpc j i * (F.ulTpc j i)ᴴ * (ch.gRisUl j i)ᴴ
  have hul_user : ∀ (l : Fin d.numCells) (k : Fin (d.ulUsers l)),
      (W.ulWeight l k * ulMseMatrix ch p F φ U l k).trace =
        (W.ulWeight l k * ulDirectMseMatrix ch p F U l k).trace +
          star (Matrix.diag (cUlTerm l k)) ⬝ᵥ φ +
          star φ ⬝ᵥ Matrix.diag (cUlTerm l k) +
          star φ ⬝ᵥ
            (((∑ i : Fin (d.dlUsers l),
                  (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) • (dUl l k ⊙ (eDl l i)ᵀ)) +
                (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j), dUl l k ⊙ (eDl j i)ᵀ) +
                (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j), dUl l k ⊙ (eUl j i)ᵀ)) *ᵥ φ) := by
    intro l k
    have hWl : (W.ulWeight l k).IsHermitian := (hWul l k).isHermitian
    have hmse_phi :
        ulMseMatrix ch p F φ U l k =
          (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
            U.ulDec l k *
              ((effChanBsUl ch φ l j i * F.ulTpc j i) *
                (effChanBsUl ch φ l j i * F.ulTpc j i)ᴴ) * (U.ulDec l k)ᴴ) +
          (-(U.ulDec l k * effChanBsUl ch φ l l k * F.ulTpc l k) -
            (U.ulDec l k * effChanBsUl ch φ l l k * F.ulTpc l k)ᴴ) +
          (1 + U.ulDec l k *
            ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
                (sicAttenuation p l j : ℂ) •
                  ((effChanBsBs ch φ l j * F.dlTpc j i) *
                    (effChanBsBs ch φ l j * F.dlTpc j i)ᴴ)) +
              (p.bsNoiseVar : ℂ) • 1) * (U.ulDec l k)ᴴ) := by
      rw [ulMseMatrix_def, ulInterferenceCov_def, add_assoc]
      simpa only [Matrix.mul_assoc] using
        mse_expand_unrestricted (U.ulDec l k)
          (fun j i ↦ effChanBsUl ch φ l j i * F.ulTpc j i) _ l k
    have hsic_scalar : ∀ g : Fin d.numCells → ℂ,
        (∑ j : Fin d.numCells, (sicAttenuation p l j : ℂ) * g j) =
          (∑ j : Fin d.numCells, g j) + (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) * g l := by
      intro g
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      have hr : (∑ j ∈ Finset.univ.erase l, (sicAttenuation p l j : ℂ) * g j) =
          ∑ j ∈ Finset.univ.erase l, g j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [sicAttenuation_of_ne p (Finset.ne_of_mem_erase hj), Complex.ofReal_one, one_mul]
      rw [hr, sicAttenuation_self, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hmse_phi, ulDirectMseMatrix_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
    simp_rw [effChanBsUl_def, effChanBsBs_def, trace_quad_effChan hWl,
      trace_cross_effChan hWl, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsic_scalar (fun j ↦ ∑ i : Fin (d.dlUsers j),
          star (Matrix.diag ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
            ch.hBsBs l j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ)) ⬝ᵥ φ),
      hsic_scalar (fun j ↦ ∑ i : Fin (d.dlUsers j),
        star φ ⬝ᵥ Matrix.diag ((ch.gBsRis l)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k * U.ulDec l k *
          ch.hBsBs l j * F.dlTpc j i * (F.dlTpc j i)ᴴ * (ch.gRisBs j)ᴴ)),
      hsic_scalar (fun j ↦ ∑ i : Fin (d.dlUsers j),
        star φ ⬝ᵥ ((dUl l k ⊙ (eDl j i)ᵀ) *ᵥ φ))]
    simp only [cUlTerm, dUl, eDl, eUl, Finset.mul_sum, Matrix.diag_smul, Matrix.diag_add,
      Matrix.diag_sub, Matrix.diag_neg, Matrix.diag_sum, star_smul, star_add, star_sub, star_neg,
      star_sum, RCLike.star_def, Complex.conj_ofReal, smul_dotProduct, add_dotProduct,
      sub_dotProduct, neg_dotProduct, sum_dotProduct, dotProduct_smul, dotProduct_add,
      dotProduct_sub, dotProduct_neg, dotProduct_sum, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.sum_mulVec, smul_eq_mul, Matrix.mul_assoc]
    ring
  have hdl_user : ∀ (l : Fin d.numCells) (k : Fin (d.dlUsers l)),
      (W.dlWeight l k * dlMseMatrix ch p F φ U l k).trace =
        (W.dlWeight l k * dlDirectMseMatrix ch p F U l k).trace +
          star (Matrix.diag (cDlTerm l k)) ⬝ᵥ φ +
          star φ ⬝ᵥ Matrix.diag (cDlTerm l k) +
          star φ ⬝ᵥ
            (((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j), dDl l k ⊙ (eDl j i)ᵀ) +
              (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j), dDl l k ⊙ (eUl j i)ᵀ)) *ᵥ φ) := by
    intro l k
    have hWl : (W.dlWeight l k).IsHermitian := (hWdl l k).isHermitian
    have hmse_phi :
        dlMseMatrix ch p F φ U l k =
          (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
            U.dlDec l k *
              ((effChanDlBs ch φ l k j * F.dlTpc j i) *
                (effChanDlBs ch φ l k j * F.dlTpc j i)ᴴ) * (U.dlDec l k)ᴴ) +
          (-(U.dlDec l k * effChanDlBs ch φ l k l * F.dlTpc l k) -
            (U.dlDec l k * effChanDlBs ch φ l k l * F.dlTpc l k)ᴴ) +
          (1 + U.dlDec l k *
            ((∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
                (effChanDlUl ch φ l k j i * F.ulTpc j i) *
                  (effChanDlUl ch φ l k j i * F.ulTpc j i)ᴴ) +
              (p.userNoiseVar : ℂ) • 1) * (U.dlDec l k)ᴴ) := by
      rw [dlMseMatrix_def, dlInterferenceCov_def, add_assoc]
      simpa only [Matrix.mul_assoc] using
        mse_expand_unrestricted (U.dlDec l k)
          (fun j i ↦ effChanDlBs ch φ l k j * F.dlTpc j i) _ l k
    rw [hmse_phi, dlDirectMseMatrix_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.trace_add, Matrix.trace_sum]
    simp_rw [effChanDlBs_def, effChanDlUl_def, trace_quad_effChan hWl,
      trace_cross_effChan hWl, Finset.sum_add_distrib]
    simp only [cDlTerm, dDl, eDl, eUl, Matrix.diag_add, Matrix.diag_sub, Matrix.diag_neg,
      Matrix.diag_sum, star_add, star_sub, star_neg, star_sum, add_dotProduct, sub_dotProduct,
      neg_dotProduct, sum_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_neg,
      dotProduct_sum, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.mul_assoc]
    ring
  have hXi_eq :
      phaseQuadMatrix ch p F U W =
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
          ((∑ i : Fin (d.dlUsers l),
              (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) • (dUl l k ⊙ (eDl l i)ᵀ)) +
            (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j), dUl l k ⊙ (eDl j i)ᵀ) +
            (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j), dUl l k ⊙ (eUl j i)ᵀ))) +
        (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
          ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j), dDl l k ⊙ (eDl j i)ᵀ) +
            (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j), dDl l k ⊙ (eUl j i)ᵀ))) := by
    rw [phaseQuadMatrix_def]
    change (∑ l : Fin d.numCells,
        ((∑ k : Fin (d.ulUsers l), (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) • dUl l k) ⊙
          (∑ i : Fin (d.dlUsers l), eDl l i)ᵀ)) +
      ((∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l), dDl l k) +
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l), dUl l k)) ⊙
      ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j), eDl j i) +
        (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j), eUl j i))ᵀ = _
    have hp1 :
        (∑ l : Fin d.numCells,
          ((∑ k : Fin (d.ulUsers l), (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) • dUl l k) ⊙
            (∑ i : Fin (d.dlUsers l), eDl l i)ᵀ)) =
        ∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
          ∑ i : Fin (d.dlUsers l),
            (((p.sicCoeff l)⁻¹ - 1 : ℝ) : ℂ) • (dUl l k ⊙ (eDl l i)ᵀ) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.transpose_sum, sum_hadamard]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hadamard_sum]
      refine Finset.sum_congr rfl fun i _ ↦ smul_hadamard_left _ _ _
    have hp2 :
        ((∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l), dDl l k) +
          (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l), dUl l k)) ⊙
        ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j), eDl j i) +
          (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j), eUl j i))ᵀ =
        (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
          ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j), dDl l k ⊙ (eDl j i)ᵀ) +
            (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j), dDl l k ⊙ (eUl j i)ᵀ))) +
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
          ((∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j), dUl l k ⊙ (eDl j i)ᵀ) +
            (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j), dUl l k ⊙ (eUl j i)ᵀ))) := by
      rw [Matrix.transpose_add, Matrix.add_hadamard]
      congr 1
      · rw [sum_hadamard]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sum_hadamard]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.hadamard_add]
        congr 1 <;> simp_rw [Matrix.transpose_sum, hadamard_sum]
      · rw [sum_hadamard]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sum_hadamard]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.hadamard_add]
        congr 1 <;> simp_rw [Matrix.transpose_sum, hadamard_sum]
    rw [hp1, hp2]
    simp only [Finset.sum_add_distrib]
    abel
  have hC_eq :
      phaseLinearMatrix ch p F U W =
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l), cUlTerm l k) +
          (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l), cDlTerm l k) := rfl
  rw [phaseWeightedMseSum_def, phaseQuadObj_def, phaseLinearVec_def, phaseMseConstTerm_def,
    hC_eq, hXi_eq]
  simp_rw [hul_user, hdl_user]
  simp only [Matrix.diag_add, Matrix.diag_sum, star_add, star_sum, add_dotProduct, sum_dotProduct,
    dotProduct_add, dotProduct_sum, Matrix.add_mulVec, Matrix.sum_mulVec, Complex.add_re,
    Complex.re_sum, Finset.sum_add_distrib]
  ring

/-- Exact reduction of `wmmseObjective` to a phase-independent constant minus `phaseQuadObj`. -/
theorem wmmseObjective_eq_sub_phaseQuadObj (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    wmmseObjective ch p F φ U W =
      (wmmseWeightLogDetTerm W - phaseMseConstTerm ch p F U W) -
        phaseQuadObj (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) φ := by
  rw [wmmseObjective_eq_phaseConst_sub_phaseWeightedMseSum,
    phaseWeightedMseSum_eq_phaseQuadObj_add_const ch p F φ U hW]
  ring

/-- Order-reversing equivalence between `phaseQuadObj` values and `wmmseObjective` values for any
pair of RIS phase vectors `φ₁` and `φ₂`. -/
theorem phaseQuadObj_le_iff_wmmseObjective_ge (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (φ₁ φ₂ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    phaseQuadObj (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) φ₁ ≤
      phaseQuadObj (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) φ₂ ↔
    wmmseObjective ch p F φ₂ U W ≤ wmmseObjective ch p F φ₁ U W := by
  rw [wmmseObjective_eq_sub_phaseQuadObj ch p F φ₁ U hW,
    wmmseObjective_eq_sub_phaseQuadObj ch p F φ₂ U hW]
  constructor <;> intro h <;> linarith

/-- Order-preserving equivalence between `phaseQuadObj` values and `phaseWeightedMseSum` values
for any pair of RIS phase vectors `φ₁` and `φ₂`. -/
theorem phaseQuadObj_le_iff_phaseWeightedMseSum_le (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (φ₁ φ₂ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    phaseQuadObj (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) φ₁ ≤
      phaseQuadObj (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) φ₂ ↔
    phaseWeightedMseSum ch p F φ₁ U W ≤ phaseWeightedMseSum ch p F φ₂ U W := by
  rw [phaseWeightedMseSum_eq_phaseQuadObj_add_const ch p F φ₁ U hW,
    phaseWeightedMseSum_eq_phaseQuadObj_add_const ch p F φ₂ U hW]
  constructor <;> intro h <;> linarith

end PhaseQuadReduction

/-! ### 5. Equivalence of Phase Optimization Subproblems and Global Attainment -/

section PhaseOptEquivalence

variable {d : NetworkDimensions}

/-- Optimality predicate for the RIS phase-shift block maximization of `wmmseObjective` over the
unit-modulus manifold $\mathcal{S}^M$. -/
def IsOptimalPhaseWmmse (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d)
    (φ : Fin d.risElements → ℂ) : Prop :=
  IsUnitModulusPhase φ ∧
    ∀ φ', IsUnitModulusPhase φ' →
      wmmseObjective ch p F φ' U W ≤ wmmseObjective ch p F φ U W

theorem isOptimalPhaseWmmse_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d)
    (φ : Fin d.risElements → ℂ) :
    IsOptimalPhaseWmmse ch p F U W φ =
      (IsUnitModulusPhase φ ∧
        ∀ φ', IsUnitModulusPhase φ' →
          wmmseObjective ch p F φ' U W ≤ wmmseObjective ch p F φ U W) := by rfl

@[simp, grind =]
theorem isOptimalPhaseWmmse_iff (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d)
    (φ : Fin d.risElements → ℂ) :
    IsOptimalPhaseWmmse ch p F U W φ ↔
      IsUnitModulusPhase φ ∧
        ∀ φ', IsUnitModulusPhase φ' →
          wmmseObjective ch p F φ' U W ≤ wmmseObjective ch p F φ U W := by rfl

/-- Optimality predicate for minimizing the weighted MSE trace sum `phaseWeightedMseSum` over the
unit-modulus manifold $\mathcal{S}^M$. -/
def IsOptimalPhaseMse (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d)
    (φ : Fin d.risElements → ℂ) : Prop :=
  IsUnitModulusPhase φ ∧
    ∀ φ', IsUnitModulusPhase φ' →
      phaseWeightedMseSum ch p F φ U W ≤ phaseWeightedMseSum ch p F φ' U W

theorem isOptimalPhaseMse_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d)
    (φ : Fin d.risElements → ℂ) :
    IsOptimalPhaseMse ch p F U W φ =
      (IsUnitModulusPhase φ ∧
        ∀ φ', IsUnitModulusPhase φ' →
          phaseWeightedMseSum ch p F φ U W ≤ phaseWeightedMseSum ch p F φ' U W) := by rfl

@[simp, grind =]
theorem isOptimalPhaseMse_iff (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) (W : WeightMatrices d)
    (φ : Fin d.risElements → ℂ) :
    IsOptimalPhaseMse ch p F U W φ ↔
      IsUnitModulusPhase φ ∧
        ∀ φ', IsUnitModulusPhase φ' →
          phaseWeightedMseSum ch p F φ U W ≤ phaseWeightedMseSum ch p F φ' U W := by rfl

/-- Optimality predicate for minimizing `phaseQuadObj Ξ c` over the unit-modulus manifold
$\mathcal{S}^M$. -/
def IsOptimalPhaseQuad {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (φ : Fin M → ℂ) : Prop :=
  IsUnitModulusPhase φ ∧
    ∀ φ', IsUnitModulusPhase φ' → phaseQuadObj Ξ c φ ≤ phaseQuadObj Ξ c φ'

theorem isOptimalPhaseQuad_def {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (φ : Fin M → ℂ) :
    IsOptimalPhaseQuad Ξ c φ =
      (IsUnitModulusPhase φ ∧
        ∀ φ', IsUnitModulusPhase φ' → phaseQuadObj Ξ c φ ≤ phaseQuadObj Ξ c φ') := by rfl

@[simp, grind =]
theorem isOptimalPhaseQuad_iff {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (φ : Fin M → ℂ) :
    IsOptimalPhaseQuad Ξ c φ ↔
      IsUnitModulusPhase φ ∧
        ∀ φ', IsUnitModulusPhase φ' → phaseQuadObj Ξ c φ ≤ phaseQuadObj Ξ c φ' := by rfl

/-- Equivalence between `IsOptimalPhaseQuad` and `IsMinOn` on `{ψ | IsUnitModulusPhase ψ}`. -/
theorem isOptimalPhaseQuad_iff_isMinOn {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (φ : Fin M → ℂ) :
    IsOptimalPhaseQuad Ξ c φ ↔
      φ ∈ {ψ : Fin M → ℂ | IsUnitModulusPhase ψ} ∧
        IsMinOn (phaseQuadObj Ξ c) {ψ : Fin M → ℂ | IsUnitModulusPhase ψ} φ := by
  rw [isOptimalPhaseQuad_iff, isMinOn_iff]
  rfl

/-- Exact equivalence between minimizing `phaseWeightedMseSum` and maximizing `wmmseObjective`
over unit-modulus RIS phase vectors. -/
theorem isOptimalPhaseMse_iff_isOptimalPhaseWmmse (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (U : DecoderMatrices d)
    (W : WeightMatrices d) (φ : Fin d.risElements → ℂ) :
    IsOptimalPhaseMse ch p F U W φ ↔ IsOptimalPhaseWmmse ch p F U W φ := by
  rw [isOptimalPhaseMse_iff, isOptimalPhaseWmmse_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun φ' ↦ imp_congr_right fun _ ↦ ?_
  rw [wmmseObjective_eq_phaseConst_sub_phaseWeightedMseSum ch p F φ U W,
    wmmseObjective_eq_phaseConst_sub_phaseWeightedMseSum ch p F φ' U W]
  constructor <;> intro h <;> linarith

/-- Exact equivalence between the unit-modulus quadratic phase problem `IsOptimalPhaseQuad` and
the weighted-MSE minimization problem `IsOptimalPhaseMse`. -/
theorem isOptimalPhaseQuad_iff_isOptimalPhaseMse (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (φ : Fin d.risElements → ℂ) :
    IsOptimalPhaseQuad (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) φ ↔
      IsOptimalPhaseMse ch p F U W φ := by
  rw [isOptimalPhaseQuad_iff, isOptimalPhaseMse_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun φ' ↦ imp_congr_right fun _ ↦ ?_
  exact phaseQuadObj_le_iff_phaseWeightedMseSum_le ch p F φ φ' U hW

/-- Exact equivalence between global solutions of the unit-modulus quadratic phase optimization
problem and global solutions of the WMMSE phase-shift block optimization problem. -/
theorem isOptimalPhaseQuad_iff_isOptimalPhaseWmmse (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (φ : Fin d.risElements → ℂ) :
    IsOptimalPhaseQuad (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) φ ↔
      IsOptimalPhaseWmmse ch p F U W φ :=
  (isOptimalPhaseQuad_iff_isOptimalPhaseMse ch p F U hW φ).trans
    (isOptimalPhaseMse_iff_isOptimalPhaseWmmse ch p F U W φ)

private lemma continuous_finset_sum {α X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset α) {f : α → X → M}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      funext x
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `phaseQuadObj Ξ c` on $\mathbb{C}^M$. -/
theorem continuous_phaseQuadObj {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) :
    Continuous (phaseQuadObj Ξ c) := by
  have h1 : Continuous (fun φ : Fin M → ℂ ↦ star c ⬝ᵥ φ) := by
    simp only [dotProduct]
    exact continuous_finset_sum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have h2 : Continuous (fun φ : Fin M → ℂ ↦ star φ ⬝ᵥ c) := by
    simp only [dotProduct, Pi.star_apply]
    exact continuous_finset_sum _ fun i _ ↦
      (continuous_star.comp (continuous_apply i)).mul continuous_const
  have h3 : Continuous (fun φ : Fin M → ℂ ↦ star φ ⬝ᵥ (Ξ *ᵥ φ)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine continuous_finset_sum _ fun i _ ↦
      (continuous_star.comp (continuous_apply i)).mul ?_
    exact continuous_finset_sum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have heq : phaseQuadObj Ξ c =
      fun φ ↦ Complex.re (star c ⬝ᵥ φ + star φ ⬝ᵥ c + star φ ⬝ᵥ (Ξ *ᵥ φ)) := by
    funext φ
    exact phaseQuadObj_def Ξ c φ
  rw [heq]
  exact Complex.continuous_re.comp ((h1.add h2).add h3)

private lemma isCompact_unitModulusPhase_set (M : ℕ) :
    IsCompact {φ : Fin M → ℂ | IsUnitModulusPhase φ} := by
  have hset : {φ : Fin M → ℂ | IsUnitModulusPhase φ} =
      Set.univ.pi fun _ : Fin M ↦ Metric.sphere (0 : ℂ) 1 := by
    ext φ
    simp [isUnitModulusPhase_iff]
  rw [hset]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1

/-- Existence of a global minimizer of `phaseQuadObj Ξ c` over the compact unit-modulus torus
$\mathcal{S}^M = \{\bm{\phi} \in \mathbb{C}^M : |\varphi_m| = 1\ \forall m\}$. -/
theorem exists_isMinOn_phaseQuadObj {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ)
    (c : Fin M → ℂ) :
    ∃ φ ∈ {ψ : Fin M → ℂ | IsUnitModulusPhase ψ},
      IsMinOn (phaseQuadObj Ξ c) {ψ : Fin M → ℂ | IsUnitModulusPhase ψ} φ := by
  have hne : ({ψ : Fin M → ℂ | IsUnitModulusPhase ψ}).Nonempty :=
    ⟨fun _ ↦ 1, (isUnitModulusPhase_iff _).mpr fun _ ↦ by simp⟩
  exact (isCompact_unitModulusPhase_set M).exists_isMinOn hne
    (continuous_phaseQuadObj Ξ c).continuousOn

/-- Existence of an optimal unit-modulus phase vector solving `IsOptimalPhaseQuad Ξ c`. -/
theorem exists_isOptimalPhaseQuad {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) :
    ∃ φ, IsOptimalPhaseQuad Ξ c φ := by
  obtain ⟨φ, hφ, hmin⟩ := exists_isMinOn_phaseQuadObj Ξ c
  exact ⟨φ, (isOptimalPhaseQuad_iff_isMinOn Ξ c φ).mpr ⟨hφ, hmin⟩⟩

/-- Existence of an optimal unit-modulus phase vector solving the WMMSE phase-shift subproblem
`IsOptimalPhaseWmmse` for any positive-definite weights `W`. -/
theorem exists_isOptimalPhaseWmmse (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) :
    ∃ φ, IsOptimalPhaseWmmse ch p F U W φ := by
  obtain ⟨φ, hopt⟩ := exists_isOptimalPhaseQuad
    (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W)
  exact ⟨φ, (isOptimalPhaseQuad_iff_isOptimalPhaseWmmse ch p F U hW φ).mp hopt⟩

end PhaseOptEquivalence

end Papers.arxiv_2305_01341
