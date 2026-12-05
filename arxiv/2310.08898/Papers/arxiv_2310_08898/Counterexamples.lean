module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengsheng Liu, Caishi Wang, Jijun Zhao,
   "Stationary Measures of Space-Inhomogeneous Three-State Quantum Walks on Line: Revisited",
   arXiv:2310.08898 (v1), https://arxiv.org/abs/2310.08898v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2310_08898.ModelTwo

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples to Compiled Source Discrepancies (`arXiv:2310.08898v1`)

Constructs explicit Lean 4 counterexamples on canonical carriers demonstrating the three
mathematical discrepancies documented in `README.md#formalization-notes`:

1. **Shift convention mismatch (`\label{lem-2-1}`, `\label{lem-2-2}` vs. `(2.3)`)**:
   Under `(2.3)` (`walkStep`), the homogeneous eigenvector formulas of Lemmas 2.1 and 2.2 fail even
   for unitary coins with nonzero entries and $|a_{22}| \ne 1$ (`lemma_2_1_counterexample_walkStep`,
   `lemma_2_2_counterexample_walkStep`).
2. **Eigenvalue mischaracterization (`\label{thr-3-2}`, Section 3.2 Theorem)**:
   The spectral parameter $\lambda = -C / a_{13}$ is the reduced-matrix eigenvalue of
   $\widetilde{\mathcal{U}_A}$ rather than an eigenvalue of $G^{(\phi)}$ or $A^{(\gamma)}$
   (`modelOne_spectralParam_not_coin_eigenvalue`, `modelTwo_spectralParam_not_coin_eigenvalue`).
3. **Defect-region splicing and density non-stationarity (`\label{thr-3-2}`, Section 3.2 Theorem)**:
   For $\theta \in (0, 1)$, the piecewise ansatz in Theorems 3.2 and 3.3 is neither an eigenvector
   nor 2-step density-invariant (`modelOne_paper_ansatz_not_eigenvector`,
   `modelOne_paper_ansatz_step_two_ne`, `modelTwo_paper_ansatz_not_eigenvector`,
   `modelTwo_paper_ansatz_step_two_ne`), and under all standing hypotheses of both theorems the
   stated densities `(3.3)` and `(3.5)` are not stationary densities
   (`modelOne_paper_density_not_stationary`, `modelTwo_paper_density_not_stationary`).

## Main declarations

- `Papers.arxiv_2310_08898.lemma_2_1_counterexample_walkStep`: disproof of Lemma 2.1 under
  `(2.3)`.
- `Papers.arxiv_2310_08898.lemma_2_2_counterexample_walkStep`: disproof of Lemma 2.2 under
  `(2.3)`.
- `Papers.arxiv_2310_08898.modelOne_spectralParam_not_coin_eigenvalue`: disproof that
  $-C / a_{13}$ is an eigenvalue of $G^{(\arccos(3/5))}$.
- `Papers.arxiv_2310_08898.modelTwo_spectralParam_not_coin_eigenvalue`: disproof that
  $-C / a_{13}$ is an eigenvalue of $A^{(\pi/4)}$.
- `Papers.arxiv_2310_08898.modelOnePaperAnsatz`, `modelOnePaperDensity`,
  `modelOne_paper_ansatz_not_eigenvector`, `modelOne_paper_ansatz_step_two_ne`,
  `modelOne_paper_density_not_stationary`: disproofs for Theorem 3.2.
- `Papers.arxiv_2310_08898.modelTwoPaperAnsatz`, `modelTwoPaperDensity`,
  `modelTwo_paper_ansatz_not_eigenvector`, `modelTwo_paper_ansatz_step_two_ne`,
  `modelTwo_paper_density_not_stationary`: disproofs for Section 3.2 Theorem.

## Source correspondence

- Section 2 (`(2.3)`):
  `lemma_2_1_counterexample_walkStep`, `lemma_2_2_counterexample_walkStep`.
- Section 3.1 (`\label{thr-3-2}`, lines 380–446):
  `modelOne_spectralParam_not_coin_eigenvalue`, `modelOnePaperAnsatz`, `modelOnePaperDensity`,
  `modelOne_paper_ansatz_not_eigenvector`, `modelOne_paper_ansatz_step_two_ne`,
  `modelOne_paper_density_not_stationary`.
- Section 3.2 (Theorem, lines 487–542):
  `modelTwo_spectralParam_not_coin_eigenvalue`, `modelTwoPaperAnsatz`, `modelTwoPaperDensity`,
  `modelTwo_paper_ansatz_not_eigenvector`, `modelTwo_paper_ansatz_step_two_ne`,
  `modelTwo_paper_density_not_stationary`.

## Formalization Notes

See `README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2310_08898

open scoped BigOperators Matrix

private theorem cos_pi_div_four_ne_zero : Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.cos_pi_div_four]; positivity

private theorem exp_two_I_pi_div_four :
    Complex.exp (2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
  have heq : 2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private theorem defectFactor_quarter_zero : defectFactor (1 / 4) 0 = Complex.I := by
  rw [defectFactor_zero]
  have harg : Complex.I * ((2 * Real.pi * (1 / 4) : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private theorem defectFactor_quarter_eval (x : ℤ) :
    defectFactor (1 / 4) x = if x = 0 then Complex.I else 1 := by
  split_ifs with hx
  · subst hx; exact defectFactor_quarter_zero
  · exact defectFactor_of_ne_zero (1 / 4) hx

private theorem defectFactor_half_zero : defectFactor (1 / 2) 0 = -1 := by
  rw [defectFactor_zero]
  have harg : Complex.I * ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi, Real.sin_pi]; simp

private theorem exp_two_pi_sub_mul_I (x : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi - x : ℝ) : ℂ)) =
      (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  have hsplit : Complex.I * ((2 * Real.pi - x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I + ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_two_pi, Real.sin_two_pi]; simp
  rw [hsplit, Complex.exp_add, h2pi, one_mul, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private theorem exp_four_pi_mul_int (x : ℤ) :
    Complex.exp (2 * Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (x : ℂ)) = 1 := by
  have h1 : 2 * Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (x : ℂ) =
      ((2 * x : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, Complex.exp_int_mul_two_pi_mul_I]

private theorem modelTwo_pi_div_four_spectralParam :
    -minorC (modelTwoMatrix (Real.pi / 4)) / modelTwoMatrix (Real.pi / 4) 0 2 =
      (5 - 12 * Complex.I) / 13 := by
  rw [modelTwo_spectralParam_eq (Real.pi / 4)]
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num [Complex.ext_iff]

private theorem generalizedGrover_arccos_three_fifths_spectralParam :
    -minorC (generalizedGroverMatrix (Real.arccos (3 / 5))) /
        generalizedGroverMatrix (Real.arccos (3 / 5)) 0 2 =
      (-7 - 24 * Complex.I) / 25 := by
  set ϕ := Real.arccos (3 / 5)
  have hcos : Real.cos ϕ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin ϕ = 4 / 5 := by
    rw [show ϕ = Real.arccos (3 / 5) from rfl, Real.sin_arccos,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    congr 1; norm_num
  rw [minorC_def]
  simp only [generalizedGroverMatrix_01, generalizedGroverMatrix_12, generalizedGroverMatrix_02,
    generalizedGroverMatrix_11, hcos, hsin]
  push_cast
  rw [div_eq_div_iff (by norm_num [Complex.ext_iff]) (by norm_num)]
  norm_num [Complex.ext_iff]

/-- **Counterexample to Lemma 2.1 under shift `(2.3)`**: for the unitary coin
$A = A^{(\pi/4)}$ (`modelTwoUnit (π/4)`), which has all nonzero entries and $|a_{22}| \ne 1$,
and $\lambda = -C/a_{13} = -D/a_{31} = (5 - 12i)/13$ with $|\lambda| = 1$, the function
`eigenvecLem21 A λ 1 0` is an eigenvector of `walkStepKKK` (`lemma_2_1`) but **not** an
eigenvector of `walkStep` under equation `(2.3)`. -/
theorem lemma_2_1_counterexample_walkStep :
    let A := modelTwoUnit (Real.pi / 4)
    let lam₀ := -minorC A.1 / A.1 0 2
    (∀ i j, A.1 i j ≠ 0) ∧
      ‖A.1 1 1‖ ≠ 1 ∧
      lam₀ = -minorC A.1 / A.1 0 2 ∧
      lam₀ = -minorD A.1 / A.1 2 0 ∧
      ‖lam₀‖ = 1 ∧
      walkStep (fun _ : ℤ ↦ A) (eigenvecLem21 A.1 lam₀ 1 0) ≠
        lam₀ • eigenvecLem21 A.1 lam₀ 1 0 := by
  dsimp only
  set A : Matrix.unitaryGroup (Fin 3) ℂ := modelTwoUnit (Real.pi / 4)
  have hA_coe : A.1 = modelTwoMatrix (Real.pi / 4) := modelTwoUnit_coe (Real.pi / 4)
  set lam₀ : ℂ := -minorC A.1 / A.1 0 2
  have h_nz : ∀ i j, A.1 i j ≠ 0 := by
    rw [hA_coe]; exact modelTwo_entries_ne_zero cos_pi_div_four_ne_zero
  have h11 : ‖A.1 1 1‖ ≠ 1 := by
    rw [hA_coe]; exact ne_of_lt (modelTwo_entry11_norm_lt_one cos_pi_div_four_ne_zero)
  have hsym : A.1 0 0 = A.1 2 2 ∧ A.1 0 1 = A.1 1 0 ∧ A.1 1 0 = A.1 1 2 ∧
      A.1 1 2 = A.1 2 1 ∧ A.1 0 2 = A.1 2 0 := by
    rw [hA_coe]; exact (isSymmetricCentrosymmetric_iff _).mp (modelTwo_sym (Real.pi / 4))
  have hlamD : lam₀ = -minorD A.1 / A.1 2 0 := by
    dsimp only [lam₀]
    rw [minorC_def, minorD_def, hsym.2.1, hsym.2.2.1, hsym.2.2.2.1, hsym.2.2.2.2]; ring
  have hlam_val : lam₀ = (5 - 12 * Complex.I) / 13 := by
    dsimp only [lam₀]; rw [hA_coe]; exact modelTwo_pi_div_four_spectralParam
  have hlam_norm : ‖lam₀‖ = 1 := by
    dsimp only [lam₀]; rw [hA_coe]; exact modelTwo_spectralParam_norm (Real.pi / 4)
  refine ⟨h_nz, h11, rfl, hlamD, hlam_norm, ?_⟩
  intro heq
  have h00 := congr_arg (fun Ψ : ConfigSpace ↦ Ψ 0 0) heq
  have hã1 : reducedA1_lem21 (modelTwoMatrix (Real.pi / 4)) = -1 := by
    rw [← hA_coe, reducedA1_lem21_def, hsym.2.2.1, mul_div_cancel_right₀ _ (h_nz 1 2), hA_coe]
    exact modelTwo_reducedA (Real.pi / 4)
  simp only [walkStep_apply_coords, mkState_apply_zero, applyMat_apply, Fin.sum_univ_three,
    eigenvecLem21_apply, mkState_apply_one, mkState_apply_two, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul, zero_sub, zpow_neg_one, zpow_zero, mul_one, mul_zero, add_zero, hA_coe, hã1,
    modelTwoMatrix_00, modelTwoMatrix_01, modelTwoMatrix_02, modelTwoMatrix_10, modelTwoMatrix_12,
    exp_two_I_pi_div_four, hlam_val] at h00
  norm_num [Complex.ext_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply] at h00

/-- **Counterexample to Lemma 2.2 under shift `(2.3)`**: for the standard Grover unitary matrix
$G = G^{(0)}$, which has all nonzero entries and $|G_{22}| = 1/3 \ne 1$, and $\lambda = 1$ with
$\varphi(x) = \delta_{x,0} \ne 0$, `eigenvecLem22 G 1 φ` is an eigenvector of `walkStepKKK`
(`lemma_2_2`) but **not** an eigenvector of `walkStep` under equation `(2.3)`. -/
theorem lemma_2_2_counterexample_walkStep :
    let G := generalizedGroverUnit 0
    let φ : ℤ → ℂ := fun x ↦ if x = 0 then 1 else 0
    (∀ i j, G.1 i j ≠ 0) ∧
      ‖G.1 1 1‖ ≠ 1 ∧
      φ ≠ 0 ∧
      (1 : ℂ) = minorB G.1 / G.1 0 0 ∧
      (1 : ℂ) = minorE G.1 / G.1 2 2 ∧
      ‖(1 : ℂ)‖ = 1 ∧
      (1 : ℂ) ^ 2 = reducedA1_lem22 G.1 * reducedA2_lem22 G.1 ∧
      walkStep (fun _ : ℤ ↦ G) (eigenvecLem22 G.1 1 φ) ≠
        (1 : ℂ) • eigenvecLem22 G.1 1 φ := by
  dsimp only
  set G : Matrix.unitaryGroup (Fin 3) ℂ := generalizedGroverUnit 0
  have hG_coe : G.1 = generalizedGroverMatrix 0 := generalizedGroverUnit_coe 0
  set φ : ℤ → ℂ := fun x ↦ if x = 0 then 1 else 0
  have hcos : Real.cos 0 ≠ 0 := by norm_num
  have h_nz : ∀ i j, G.1 i j ≠ 0 := by
    rw [hG_coe]; exact generalizedGrover_entries_ne_zero hcos
  have h11 : ‖G.1 1 1‖ ≠ 1 := by
    rw [hG_coe]; exact ne_of_lt (generalizedGrover_entry11_norm_lt_one hcos)
  have hφ : φ ≠ 0 := by
    intro h0; have := congr_fun h0 0; simp [φ] at this
  have hG : ∀ i j, G.1 i j = if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ) := by
    intro i j; rw [hG_coe, generalizedGroverMatrix_zero]; exact groverMatrix_apply i j
  have hB : (1 : ℂ) = minorB G.1 / G.1 0 0 := by rw [minorB_def]; simp only [hG]; norm_num
  have hE : (1 : ℂ) = minorE G.1 / G.1 2 2 := by rw [minorE_def]; simp only [hG]; norm_num
  have hsq : (1 : ℂ) ^ 2 = reducedA1_lem22 G.1 * reducedA2_lem22 G.1 := by
    rw [reducedA1_lem22_def, reducedA2_lem22_def]; simp only [hG]; norm_num
  refine ⟨h_nz, h11, hφ, hB, hE, norm_one, hsq, ?_⟩
  intro heq
  have h00 := congr_arg (fun Ψ : ConfigSpace ↦ Ψ 0 0) heq
  simp only [walkStep_apply_coords, mkState_apply_zero, applyMat_apply, Fin.sum_univ_three,
    eigenvecLem22_apply, mkState_apply_one, mkState_apply_two, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul, reducedA1_lem22_def, hG, φ] at h00
  norm_num at h00

/-- **Counterexample to eigenvalue claim in Theorem 3.2**: at
$\phi = \arccos(3/5) \in [0, 2\pi)$ ($\cos\phi = 3/5 \ne 0$), the spectral parameter
$\lambda = -C / a_{13} = (-7 - 24i)/25$ is **not** an eigenvalue of the $3 \times 3$ generalized
Grover matrix $G^{(\phi)}$. -/
theorem modelOne_spectralParam_not_coin_eigenvalue :
    let ϕ := Real.arccos (3 / 5)
    let G := generalizedGroverMatrix ϕ
    let lam₀ := -minorC G / G 0 2
    ϕ ∈ Set.Ico 0 (2 * Real.pi) ∧
      Real.cos ϕ ≠ 0 ∧
      ∀ v : Fin 3 → ℂ, G.mulVec v = lam₀ • v → v = 0 := by
  dsimp only
  set ϕ : ℝ := Real.arccos (3 / 5)
  set G : Matrix (Fin 3) (Fin 3) ℂ := generalizedGroverMatrix ϕ
  set lam₀ : ℂ := -minorC G / G 0 2
  have hcos : Real.cos ϕ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin ϕ = 4 / 5 := by
    rw [show ϕ = Real.arccos (3 / 5) from rfl, Real.sin_arccos,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    congr 1; norm_num
  have hϕ_Ico : ϕ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨Real.arccos_nonneg _, by linarith [Real.arccos_le_pi (3 / 5), Real.pi_pos]⟩
  have hlam : lam₀ = (-7 - 24 * Complex.I) / 25 :=
    generalizedGrover_arccos_three_fifths_spectralParam
  refine ⟨hϕ_Ico, by rw [hcos]; norm_num, ?_⟩
  intro v hv
  have e0 := congr_fun hv 0
  have e1 := congr_fun hv 1
  have e2 := congr_fun hv 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, G,
    generalizedGroverMatrix_00, generalizedGroverMatrix_01, generalizedGroverMatrix_02,
    generalizedGroverMatrix_10, generalizedGroverMatrix_11, generalizedGroverMatrix_12,
    generalizedGroverMatrix_20, generalizedGroverMatrix_21, generalizedGroverMatrix_22,
    Pi.smul_apply, smul_eq_mul, hcos, hsin, hlam] at e0 e1 e2
  push_cast at e0 e1 e2
  have hdiff : (-3 / 5 + 4 / 5 * Complex.I - (-7 - 24 * Complex.I) / 25) * (v 0 - v 2) = 0 := by
    linear_combination e0 - e2
  have hv2_eq : v 2 = v 0 := by
    rcases mul_eq_zero.mp hdiff with hc | hsub
    · norm_num [Complex.ext_iff] at hc
    · exact (sub_eq_zero.mp hsub).symm
  rw [hv2_eq] at e0 e1
  have hv0 : v 0 = 0 := by
    have hdet : (((-1 / 5 - 4 / 5 * Complex.I) - (-7 - 24 * Complex.I) / 25) *
        ((1 / 5 - 4 / 5 * Complex.I) - (-7 - 24 * Complex.I) / 25) -
        (2 / 5) * (4 / 5)) * v 0 = 0 := by
      linear_combination ((-1 / 5 - 4 / 5 * Complex.I) - (-7 - 24 * Complex.I) / 25) * e0 -
        (2 / 5) * e1
    rcases mul_eq_zero.mp hdet with hc | h0
    · norm_num [Complex.ext_iff] at hc
    · exact h0
  have hv2 : v 2 = 0 := by rw [hv2_eq, hv0]
  have hv1 : v 1 = 0 := by
    rw [hv0] at e0
    have hlin : (2 / 5 : ℂ) * v 1 = 0 := by linear_combination e0
    rcases mul_eq_zero.mp hlin with hc | h1
    · norm_num [Complex.ext_iff] at hc
    · exact h1
  ext i; fin_cases i <;> simp [hv0, hv1, hv2]

/-- **Counterexample to eigenvalue claim in Section 3.2 Theorem**: at
$\gamma = \pi/4 \in [0, 2\pi)$ ($\cos\gamma \ne 0$), the spectral parameter
$e^{i\xi} = -C / a_{13} = (5 - 12i)/13$ is **not** an eigenvalue of the $3 \times 3$ coin matrix
$A^{(\pi/4)}$. -/
theorem modelTwo_spectralParam_not_coin_eigenvalue :
    let γ := Real.pi / 4
    let A := modelTwoMatrix γ
    let lam₀ := -minorC A / A 0 2
    γ ∈ Set.Ico 0 (2 * Real.pi) ∧
      Real.cos γ ≠ 0 ∧
      ∀ v : Fin 3 → ℂ, A.mulVec v = lam₀ • v → v = 0 := by
  dsimp only
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, cos_pi_div_four_ne_zero, ?_⟩
  set A : Matrix (Fin 3) (Fin 3) ℂ := modelTwoMatrix (Real.pi / 4)
  set lam₀ : ℂ := -minorC A / A 0 2
  have hlam : lam₀ = (5 - 12 * Complex.I) / 13 := modelTwo_pi_div_four_spectralParam
  intro v hv
  have e0 := congr_fun hv 0
  have e1 := congr_fun hv 1
  have e2 := congr_fun hv 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A,
    modelTwoMatrix_00, modelTwoMatrix_01, modelTwoMatrix_02,
    modelTwoMatrix_10, modelTwoMatrix_11, modelTwoMatrix_12,
    modelTwoMatrix_20, modelTwoMatrix_21, modelTwoMatrix_22,
    Pi.smul_apply, smul_eq_mul, exp_two_I_pi_div_four, hlam] at e0 e1 e2
  have hdiff : (-1 - (5 - 12 * Complex.I) / 13) * (v 0 - v 2) = 0 := by
    linear_combination e0 - e2
  have hv2_eq : v 2 = v 0 := by
    rcases mul_eq_zero.mp hdiff with hc | hsub
    · norm_num [Complex.ext_iff] at hc
    · exact (sub_eq_zero.mp hsub).symm
  rw [hv2_eq] at e0 e1
  have hv0 : v 0 = 0 := by
    have hdet : (((1 - 2 * Complex.I) / 3 - (5 - 12 * Complex.I) / 13) *
        ((2 - Complex.I) / 3 - (5 - 12 * Complex.I) / 13) -
        ((1 + Complex.I) / 3) * (2 * (1 + Complex.I) / 3)) * v 0 = 0 := by
      linear_combination ((1 - 2 * Complex.I) / 3 - (5 - 12 * Complex.I) / 13) * e0 -
        ((1 + Complex.I) / 3) * e1
    rcases mul_eq_zero.mp hdet with hc | h0
    · norm_num [Complex.ext_iff] at hc
    · exact h0
  have hv2 : v 2 = 0 := by rw [hv2_eq, hv0]
  have hv1 : v 1 = 0 := by
    rw [hv0] at e0
    have hlin : ((1 + Complex.I) / 3) * v 1 = 0 := by linear_combination e0
    rcases mul_eq_zero.mp hlin with hc | h1
    · norm_num [Complex.ext_iff] at hc
    · exact h1
  ext i; fin_cases i <;> simp [hv0, hv1, hv2]

/-- The uncoupled piecewise wavefunction constructed in the proof of Theorem 3.2
(`\label{thr-3-2}`, lines 411–442). -/
noncomputable def modelOnePaperAnsatz (θ ϕ τ : ℝ) (φ₁ φ₃ : ℂ) : ConfigSpace :=
  let η : ℂ := defectFactor θ 0
  let k : ℂ := 1 - (3 / 2 : ℂ) * (Real.tan ϕ : ℂ) * Complex.I
  let r₁ : ℂ := -Complex.exp (Complex.I * (ϕ : ℂ)) * Complex.exp (Complex.I * (τ : ℂ))
  let r₂ : ℂ := -Complex.exp (-Complex.I * (ϕ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ))
  fun x ↦
    if x = 0 then mkState φ₁ (-k * (φ₁ + φ₃)) φ₃
    else if x = 1 then
      let u := r₁ * φ₁; let w := η * r₂ * φ₃
      mkState u (-k * (u + w)) w
    else if x = -1 then
      let u := η * r₂ * φ₁; let w := r₁ * φ₃
      mkState u (-k * (u + w)) w
    else
      let u := r₁ ^ x * φ₁; let w := r₂ ^ x * φ₃
      mkState u (-k * (u + w)) w

/-- The position density formula `(3.3)` stated in Theorem 3.2. -/
noncomputable def modelOnePaperDensity (θ ϕ τ : ℝ) (φ₁ φ₃ : ℂ) : ℤ → ℝ :=
  let η : ℂ := defectFactor θ 0
  let c₁ : ℝ := 2 + (9 / 4 : ℝ) * (Real.tan ϕ) ^ 2
  let c₂ : ℝ := 2 + (9 / 2 : ℝ) * (Real.tan ϕ) ^ 2
  fun x ↦
    let delta : ℂ := if x = -1 then η else if x = 1 then star η else 1
    c₁ * (‖φ₁‖ ^ 2 + ‖φ₃‖ ^ 2) +
      c₂ * (delta * Complex.exp (2 * Complex.I * ((ϕ + τ : ℝ) : ℂ) * (x : ℂ)) *
        φ₁ * star φ₃).re

/-- **Counterexample to the eigenvector step in Theorem 3.2**: for
$\theta = 1/4 \in (0, 1)$, $\phi = 0$, and $\varphi_1 = \varphi_3 = 1$, the piecewise ansatz
`modelOnePaperAnsatz (1/4) 0 τ 1 1` is not an eigenvector of `walkStep (modelOneCoin (1/4) 0)`
for any $\tau \in \mathbb{R}$ and any $\lambda \in \mathbb{C}$. -/
theorem modelOne_paper_ansatz_not_eigenvector (τ : ℝ) (lam : ℂ) :
    walkStep (modelOneCoin (1 / 4) 0) (modelOnePaperAnsatz (1 / 4) 0 τ 1 1) ≠
      lam • modelOnePaperAnsatz (1 / 4) 0 τ 1 1 := by
  intro heq
  have hG : ∀ i j, generalizedGroverMatrix 0 i j = if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ) := by
    intro i j; rw [generalizedGroverMatrix_zero]; exact groverMatrix_apply i j
  have h00 := congr_arg (fun Ψ : ConfigSpace ↦ Ψ 0 0) heq
  have h01 := congr_arg (fun Ψ : ConfigSpace ↦ Ψ 0 1) heq
  have h12 := congr_arg (fun Ψ : ConfigSpace ↦ Ψ 1 2) heq
  simp only [walkStep_apply_coords, mkState_apply_zero, mkState_apply_one, mkState_apply_two,
    applyMat_apply, Fin.sum_univ_three, modelOneCoin_apply, Matrix.smul_apply, hG,
    modelOnePaperAnsatz, defectFactor_quarter_eval, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    Real.tan_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h00 h01 h12
  norm_num at h00 h01 h12
  set b : ℂ := Complex.exp (-(Complex.I * (τ : ℂ)))
  have h00' : Complex.I * b = lam := by linear_combination h00
  have h01' : 2 * Complex.I = lam * (-2) := by linear_combination h01
  have h12' : -(b ^ 2) = lam * (-Complex.I * b) := by linear_combination h12
  have hb_eq : b = -1 := by
    have hmul : Complex.I * b * (-2) = 2 * Complex.I := by rw [h00', h01']
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -(1 / 2 : ℂ) * hmul
  rw [hb_eq] at h00'
  rw [hb_eq, ← h00'] at h12'
  norm_num [Complex.ext_iff] at h12'

/-- **Failure of 2-step density invariance for the Theorem 3.2 proof ansatz**: at
$\theta = 1/4 \in (0, 1)$, $\phi = 0$, $\tau = 0$, and $\varphi_1 = \varphi_3 = 1$, evolving
`modelOnePaperAnsatz (1/4) 0 0 1 1` for $2$ steps changes the position density at $x = 0$ from
$6$ to $38 / 9$, whereas the repaired stationary density at $x = 0$ is $18 / 5$. -/
theorem modelOne_paper_ansatz_step_two_ne :
    let Ψ := modelOnePaperAnsatz (1 / 4) 0 0 1 1
    positionDensity Ψ 0 = 6 ∧
      positionDensity ((walkStep (modelOneCoin (1 / 4) 0))^[2] Ψ) 0 = 38 / 9 ∧
      positionDensity ((walkStep (modelOneCoin (1 / 4) 0))^[2] Ψ) ≠ positionDensity Ψ ∧
      modelOneStationaryDensity (1 / 4) 0 1 1 0 = 18 / 5 := by
  dsimp only
  have hη := defectFactor_quarter_zero
  have hG : ∀ i j, generalizedGroverMatrix 0 i j = if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ) := by
    intro i j; rw [generalizedGroverMatrix_zero]; exact groverMatrix_apply i j
  have hinit : positionDensity (modelOnePaperAnsatz (1 / 4) 0 0 1 1) 0 = 6 := by
    simp only [positionDensity_apply, modelOnePaperAnsatz, ↓reduceIte, mkState_norm_sq,
      Real.tan_zero]
    norm_num [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hstep2 :
      positionDensity ((walkStep (modelOneCoin (1 / 4) 0))^[2]
        (modelOnePaperAnsatz (1 / 4) 0 0 1 1)) 0 = 38 / 9 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      positionDensity_apply, walkStep_apply_coords, mkState_norm_sq, applyMat_apply,
      Fin.sum_univ_three, mkState_apply_zero, mkState_apply_one, mkState_apply_two,
      modelOneCoin_apply, Matrix.smul_apply, smul_eq_mul, hG, modelOnePaperAnsatz,
      defectFactor_quarter_eval, Real.tan_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    norm_num [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hstat0 : modelOneStationaryDensity (1 / 4) 0 1 1 0 = 18 / 5 := by
    rw [modelOneStationaryDensity_zero]; dsimp only; rw [minorC_def]
    simp only [hG, hη]
    norm_num [div_pow, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.div_re, Complex.div_im]
  refine ⟨hinit, hstep2, fun heq ↦ ?_, hstat0⟩
  have h0 := congr_fun heq 0; linarith

/-- The uncoupled piecewise wavefunction constructed in the proof of Section 3.2 Theorem
(lines 507–538). -/
noncomputable def modelTwoPaperAnsatz (θ γ ξ : ℝ) (φ₁ φ₃ : ℂ) : ConfigSpace :=
  let η : ℂ := defectFactor θ 0
  let k : ℂ := 1 - (3 / 2 : ℂ) * (Real.tan γ : ℂ) * Complex.I
  fun x ↦
    if x = 0 then mkState φ₁ (-k * (φ₁ + φ₃)) φ₃
    else if x = 1 then
      let u := -Complex.exp (Complex.I * (ξ : ℂ)) * φ₁
      let w := -η * Complex.exp (-Complex.I * (ξ : ℂ)) * φ₃
      mkState u (-k * (u + w)) w
    else if x = -1 then
      let u := -η * Complex.exp (-Complex.I * (ξ : ℂ)) * φ₁
      let w := -Complex.exp (Complex.I * (ξ : ℂ)) * φ₃
      mkState u (-k * (u + w)) w
    else
      let u := -Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * φ₁
      let w := -Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * φ₃
      mkState u (-k * (u + w)) w

/-- The position density formula `(3.5)` stated in Section 3.2 Theorem. -/
noncomputable def modelTwoPaperDensity (θ γ ξ : ℝ) (φ₁ φ₃ : ℂ) : ℤ → ℝ :=
  let η : ℂ := defectFactor θ 0
  let c₁ : ℝ := 2 + (9 / 4 : ℝ) * (Real.tan γ) ^ 2
  let c₂ : ℝ := 2 + (9 / 2 : ℝ) * (Real.tan γ) ^ 2
  fun x ↦
    let delta : ℂ := if x = -1 then η else if x = 1 then star η else 1
    c₁ * (‖φ₁‖ ^ 2 + ‖φ₃‖ ^ 2) +
      c₂ * (delta * Complex.exp (2 * Complex.I * (ξ : ℂ) * (x : ℂ)) * φ₁ * star φ₃).re

/-- **Counterexample to the eigenvector step in Section 3.2 Theorem**: for
$\theta = 1/4 \in (0, 1)$, $\gamma = 0$, and $\varphi_1 = \varphi_3 = 1$, the piecewise ansatz
`modelTwoPaperAnsatz (1/4) 0 ξ 1 1` is not an eigenvector of `walkStep (modelTwoCoin (1/4) 0)`
for any $\xi \in \mathbb{R}$ and any $\lambda \in \mathbb{C}$. -/
theorem modelTwo_paper_ansatz_not_eigenvector (ξ : ℝ) (lam : ℂ) :
    walkStep (modelTwoCoin (1 / 4) 0) (modelTwoPaperAnsatz (1 / 4) 0 ξ 1 1) ≠
      lam • modelTwoPaperAnsatz (1 / 4) 0 ξ 1 1 := by
  intro heq
  have hA : ∀ i j, modelTwoMatrix 0 i j = if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ) := by
    intro i j; rw [modelTwoMatrix_zero]; exact groverMatrix_apply i j
  have h00 := congr_arg (fun Ψ : ConfigSpace ↦ Ψ 0 0) heq
  have h01 := congr_arg (fun Ψ : ConfigSpace ↦ Ψ 0 1) heq
  have h11 := congr_arg (fun Ψ : ConfigSpace ↦ Ψ 1 1) heq
  simp only [walkStep_apply_coords, mkState_apply_zero, mkState_apply_one,
    applyMat_apply, Fin.sum_univ_three, modelTwoCoin_apply, Matrix.smul_apply, hA,
    modelTwoPaperAnsatz, defectFactor_quarter_eval, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    Real.tan_zero, Complex.ofReal_zero, mul_zero] at h00 h01 h11
  norm_num at h00 h01 h11
  set a : ℂ := Complex.exp (Complex.I * (ξ : ℂ))
  set b : ℂ := Complex.exp (-(Complex.I * (ξ : ℂ)))
  have hab : a * b = 1 := by
    dsimp only [a, b]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h00' : Complex.I * b = lam := by linear_combination h00
  have h01' : 2 * Complex.I = lam * (-2) := by linear_combination h01
  have h11' : -a - Complex.I * b = lam * (a + Complex.I * b) := by linear_combination h11
  have hb_eq : b = -1 := by
    have hmul : Complex.I * b * (-2) = 2 * Complex.I := by rw [h00', h01']
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -(1 / 2 : ℂ) * hmul
  have ha_eq : a = -1 := by rw [hb_eq] at hab; linear_combination -hab
  rw [hb_eq] at h00'
  rw [ha_eq, hb_eq, ← h00'] at h11'
  norm_num [Complex.ext_iff] at h11'

/-- **Failure of 2-step density invariance for the Section 3.2 proof ansatz**: at
$\theta = 1/4 \in (0, 1)$, $\gamma = 0$, $\xi = 0$, and $\varphi_1 = \varphi_3 = 1$, evolving
`modelTwoPaperAnsatz (1/4) 0 0 1 1` for $2$ steps changes the position density at $x = 1$ from
$4$ to $44 / 9$, whereas the repaired stationary density at $x = 0$ is $18 / 5$. -/
theorem modelTwo_paper_ansatz_step_two_ne :
    let Ψ := modelTwoPaperAnsatz (1 / 4) 0 0 1 1
    positionDensity Ψ 1 = 4 ∧
      positionDensity ((walkStep (modelTwoCoin (1 / 4) 0))^[2] Ψ) 1 = 44 / 9 ∧
      positionDensity ((walkStep (modelTwoCoin (1 / 4) 0))^[2] Ψ) ≠ positionDensity Ψ ∧
      modelTwoStationaryDensity (1 / 4) 0 1 1 0 = 18 / 5 := by
  dsimp only
  have hη := defectFactor_quarter_zero
  have hA : ∀ i j, modelTwoMatrix 0 i j = if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ) := by
    intro i j; rw [modelTwoMatrix_zero]; exact groverMatrix_apply i j
  have hinit : positionDensity (modelTwoPaperAnsatz (1 / 4) 0 0 1 1) 1 = 4 := by
    simp only [positionDensity_apply, modelTwoPaperAnsatz, defectFactor_quarter_eval,
      Real.tan_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    norm_num [mkState_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hstep2 :
      positionDensity ((walkStep (modelTwoCoin (1 / 4) 0))^[2]
        (modelTwoPaperAnsatz (1 / 4) 0 0 1 1)) 1 = 44 / 9 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      positionDensity_apply, walkStep_apply_coords, mkState_norm_sq, applyMat_apply,
      Fin.sum_univ_three, mkState_apply_zero, mkState_apply_one, mkState_apply_two,
      modelTwoCoin_apply, Matrix.smul_apply, smul_eq_mul, hA, modelTwoPaperAnsatz,
      defectFactor_quarter_eval, Real.tan_zero, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero]
    norm_num [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hstat0 : modelTwoStationaryDensity (1 / 4) 0 1 1 0 = 18 / 5 := by
    rw [modelTwoStationaryDensity_zero]; dsimp only; rw [minorC_def]
    simp only [hA, hη]
    norm_num [div_pow, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.div_re, Complex.div_im]
  refine ⟨hinit, hstep2, fun heq ↦ ?_, hstat0⟩
  have h1 := congr_fun heq 1; linarith

private theorem norm_le_of_normSq_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : Complex.normSq z ≤ r ^ 2) :
    ‖z‖ ≤ r := by
  rw [Complex.normSq_eq_norm_sq] at h; nlinarith [norm_nonneg z]

private theorem le_norm_of_le_normSq {z : ℂ} {r : ℝ} (h : r ^ 2 ≤ Complex.normSq z) :
    r ≤ ‖z‖ := by
  rw [Complex.normSq_eq_norm_sq] at h; nlinarith [norm_nonneg z]

private theorem stateSpace_coord_norm_le (v : StateSpace) (i : Fin 3) : ‖v i‖ ≤ ‖v‖ := by
  have hsq := stateSpace_norm_sq v
  fin_cases i
  · change ‖v 0‖ ≤ ‖v‖; nlinarith [norm_nonneg v, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]
  · change ‖v 1‖ ≤ ‖v‖; nlinarith [norm_nonneg v, sq_nonneg ‖v 0‖, sq_nonneg ‖v 2‖]
  · change ‖v 2‖ ≤ ‖v‖; nlinarith [norm_nonneg v, sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]

/-- Generic 4-step edge-`(1, 2)` resonance obstruction showing `μ ∉ StationaryDensities C` for
every initial state `Φ : ConfigSpace` whenever `μ 1` strongly dominates `μ 0` and `μ 2`. -/
private theorem not_stationary_of_four_step_resonance
    (C : CoinFamily) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hC1 : (C 1).1 = A) (hC2 : (C 2).1 = A)
    (μ : ℤ → ℝ) (B₀ B₂ L₁ : ℝ)
    (hB₀ : 0 ≤ B₀) (hB₂ : 0 ≤ B₂)
    (hμ0 : μ 0 ≤ B₀ ^ 2) (hμ2 : μ 2 ≤ B₂ ^ 2)
    (hμ1 : B₀ ^ 2 + B₂ ^ 2 + L₁ ^ 2 ≤ μ 1)
    (hbound :
      let α := A 0 2 * A 2 0
      let ε_step := ‖A 0 0‖ * B₀ + ‖A 0 2‖ * (‖A 2 1‖ + ‖A 2 2‖) * B₂
      let δ₁ := ‖A 1 0‖ * B₀ + ‖A 1 2‖ * B₂
      (1 + ‖α‖ ^ 2) * B₂ + (1 + ‖α‖) * ε_step + ‖A 0 1‖ * (1 + ‖A 1 1‖) * δ₁ <
        ‖A 0 1‖ * ‖α + A 1 1 ^ 2‖ * L₁) :
    μ ∉ StationaryDensities C := by
  intro hstat
  obtain ⟨Φ, _, hΦn⟩ := (mem_stationaryDensities_iff C μ).mp hstat
  let Ψ : ℕ → ConfigSpace := fun n ↦ (walkStep C)^[n] Φ
  have hstep (n : ℕ) : Ψ (n + 1) = walkStep C (Ψ n) :=
    Function.iterate_succ_apply' (walkStep C) n Φ
  have hnsq (n : ℕ) (x : ℤ) : ‖Ψ n x‖ ^ 2 = μ x := by
    simpa [Ψ, positionDensity_apply] using congr_fun (hΦn n) x
  have hΨ0 (n : ℕ) : ‖Ψ n 0‖ ≤ B₀ := by nlinarith [hnsq n 0, hμ0, norm_nonneg (Ψ n 0)]
  have hΨ2 (n : ℕ) : ‖Ψ n 2‖ ≤ B₂ := by nlinarith [hnsq n 2, hμ2, norm_nonneg (Ψ n 2)]
  have hΨ1_0 (n : ℕ) : ‖Ψ (n + 1) 1 0‖ ≤ B₀ := by
    have heq : Ψ (n + 1) 1 0 = applyMat (C 0).1 (Ψ n 0) 0 := by
      rw [hstep n, walkStep_apply_coords, mkState_apply_zero]; rfl
    rw [heq]
    have hcoord := stateSpace_coord_norm_le (applyMat (C 0).1 (Ψ n 0)) 0
    have hunit := applyMat_norm_sq_unitary (C 0) (Ψ n 0)
    nlinarith [hΨ0 n, norm_nonneg (applyMat (C 0).1 (Ψ n 0)), norm_nonneg (Ψ n 0)]
  have hΨ1_2 (n : ℕ) : ‖Ψ (n + 1) 1 2‖ ≤ B₂ := by
    have heq : Ψ (n + 1) 1 2 = applyMat (C 2).1 (Ψ n 2) 2 := by
      rw [hstep n, walkStep_apply_coords, mkState_apply_two]; rfl
    rw [heq]
    have hcoord := stateSpace_coord_norm_le (applyMat (C 2).1 (Ψ n 2)) 2
    have hunit := applyMat_norm_sq_unitary (C 2) (Ψ n 2)
    nlinarith [hΨ2 n, norm_nonneg (applyMat (C 2).1 (Ψ n 2)), norm_nonneg (Ψ n 2)]
  have hL1_le : L₁ ≤ ‖Ψ 1 1 1‖ := by
    have hsum := stateSpace_norm_sq (Ψ 1 1)
    rw [hnsq 1 1] at hsum
    nlinarith [hΨ1_0 0, hΨ1_2 0, norm_nonneg (Ψ 1 1 0), norm_nonneg (Ψ 1 1 1),
      norm_nonneg (Ψ 1 1 2)]
  set α : ℂ := A 0 2 * A 2 0
  set ε_step : ℝ := ‖A 0 0‖ * B₀ + ‖A 0 2‖ * (‖A 2 1‖ + ‖A 2 2‖) * B₂
  set δ₁ : ℝ := ‖A 1 0‖ * B₀ + ‖A 1 2‖ * B₂
  have hE (n : ℕ) :
      ‖Ψ (n + 2) 2 0 - α * Ψ n 2 0 - A 0 1 * Ψ (n + 1) 1 1‖ ≤ ε_step := by
    have h20 : Ψ (n + 2) 2 0 =
        A 0 0 * Ψ (n + 1) 1 0 + A 0 1 * Ψ (n + 1) 1 1 + A 0 2 * Ψ (n + 1) 1 2 := by
      have hw : Ψ (n + 2) 2 0 = applyMat (C 1).1 (Ψ (n + 1) 1) 0 := by
        rw [hstep (n + 1), walkStep_apply_coords, mkState_apply_zero]; rfl
      rw [hw, hC1, applyMat_apply, Fin.sum_univ_three]
    have h12 : Ψ (n + 1) 1 2 =
        A 2 0 * Ψ n 2 0 + A 2 1 * Ψ n 2 1 + A 2 2 * Ψ n 2 2 := by
      have hw : Ψ (n + 1) 1 2 = applyMat (C 2).1 (Ψ n 2) 2 := by
        rw [hstep n, walkStep_apply_coords, mkState_apply_two]; rfl
      rw [hw, hC2, applyMat_apply, Fin.sum_univ_three]
    have halg : Ψ (n + 2) 2 0 - α * Ψ n 2 0 - A 0 1 * Ψ (n + 1) 1 1 =
        A 0 0 * Ψ (n + 1) 1 0 + A 0 2 * (A 2 1 * Ψ n 2 1 + A 2 2 * Ψ n 2 2) := by
      rw [h20, h12]; dsimp only [α]; ring
    rw [halg]
    have hc1 : ‖Ψ n 2 1‖ ≤ B₂ := (stateSpace_coord_norm_le (Ψ n 2) 1).trans (hΨ2 n)
    have hc2 : ‖Ψ n 2 2‖ ≤ B₂ := (stateSpace_coord_norm_le (Ψ n 2) 2).trans (hΨ2 n)
    calc ‖A 0 0 * Ψ (n + 1) 1 0 + A 0 2 * (A 2 1 * Ψ n 2 1 + A 2 2 * Ψ n 2 2)‖
      _ ≤ ‖A 0 0 * Ψ (n + 1) 1 0‖ + ‖A 0 2 * (A 2 1 * Ψ n 2 1 + A 2 2 * Ψ n 2 2)‖ :=
        norm_add_le _ _
      _ ≤ ‖A 0 0‖ * B₀ + ‖A 0 2‖ * (‖A 2 1 * Ψ n 2 1‖ + ‖A 2 2 * Ψ n 2 2‖) := by
        rw [norm_mul, norm_mul]
        gcongr
        · exact hΨ1_0 n
        · exact norm_add_le _ _
      _ ≤ ‖A 0 0‖ * B₀ + ‖A 0 2‖ * ((‖A 2 1‖ + ‖A 2 2‖) * B₂) := by
        rw [norm_mul, norm_mul]
        gcongr
        nlinarith [norm_nonneg (A 2 1), norm_nonneg (A 2 2)]
      _ = ε_step := by dsimp only [ε_step]; ring
  have hD (m : ℕ) : ‖Ψ (m + 2) 1 1 - A 1 1 * Ψ (m + 1) 1 1‖ ≤ δ₁ := by
    have h11 : Ψ (m + 2) 1 1 =
        A 1 0 * Ψ (m + 1) 1 0 + A 1 1 * Ψ (m + 1) 1 1 + A 1 2 * Ψ (m + 1) 1 2 := by
      have hw : Ψ (m + 2) 1 1 = applyMat (C 1).1 (Ψ (m + 1) 1) 1 := by
        rw [hstep (m + 1), walkStep_apply_coords, mkState_apply_one]
      rw [hw, hC1, applyMat_apply, Fin.sum_univ_three]
    have halg : Ψ (m + 2) 1 1 - A 1 1 * Ψ (m + 1) 1 1 =
        A 1 0 * Ψ (m + 1) 1 0 + A 1 2 * Ψ (m + 1) 1 2 := by rw [h11]; ring
    rw [halg]
    calc ‖A 1 0 * Ψ (m + 1) 1 0 + A 1 2 * Ψ (m + 1) 1 2‖
      _ ≤ ‖A 1 0 * Ψ (m + 1) 1 0‖ + ‖A 1 2 * Ψ (m + 1) 1 2‖ := norm_add_le _ _
      _ ≤ δ₁ := by
        rw [norm_mul, norm_mul]; dsimp only [δ₁]; gcongr
        · exact hΨ1_0 m
        · exact hΨ1_2 m
  set E₀ : ℂ := Ψ 2 2 0 - α * Ψ 0 2 0 - A 0 1 * Ψ 1 1 1
  set E₂ : ℂ := Ψ 4 2 0 - α * Ψ 2 2 0 - A 0 1 * Ψ 3 1 1
  set D₀ : ℂ := Ψ 2 1 1 - A 1 1 * Ψ 1 1 1
  set D₁ : ℂ := Ψ 3 1 1 - A 1 1 * Ψ 2 1 1
  have hident : A 0 1 * (α + A 1 1 ^ 2) * Ψ 1 1 1 =
      Ψ 4 2 0 - α ^ 2 * Ψ 0 2 0 - E₂ - α * E₀ - A 0 1 * D₁ - A 0 1 * A 1 1 * D₀ := by
    dsimp only [E₀, E₂, D₀, D₁]; ring
  have h4 : ‖Ψ 4 2 0‖ ≤ B₂ := (stateSpace_coord_norm_le (Ψ 4 2) 0).trans (hΨ2 4)
  have h0 : ‖Ψ 0 2 0‖ ≤ B₂ := (stateSpace_coord_norm_le (Ψ 0 2) 0).trans (hΨ2 0)
  have hE0 : ‖E₀‖ ≤ ε_step := hE 0
  have hE2 : ‖E₂‖ ≤ ε_step := hE 2
  have hD0 : ‖D₀‖ ≤ δ₁ := hD 0
  have hD1 : ‖D₁‖ ≤ δ₁ := hD 1
  have hlhs : ‖A 0 1‖ * ‖α + A 1 1 ^ 2‖ * L₁ ≤ ‖A 0 1 * (α + A 1 1 ^ 2) * Ψ 1 1 1‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hL1_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hrhs : ‖A 0 1 * (α + A 1 1 ^ 2) * Ψ 1 1 1‖ ≤
      (1 + ‖α‖ ^ 2) * B₂ + (1 + ‖α‖) * ε_step + ‖A 0 1‖ * (1 + ‖A 1 1‖) * δ₁ := by
    rw [hident]
    have t1 := norm_sub_le (Ψ 4 2 0 - α ^ 2 * Ψ 0 2 0 - E₂ - α * E₀ - A 0 1 * D₁)
      (A 0 1 * A 1 1 * D₀)
    have t2 := norm_sub_le (Ψ 4 2 0 - α ^ 2 * Ψ 0 2 0 - E₂ - α * E₀) (A 0 1 * D₁)
    have t3 := norm_sub_le (Ψ 4 2 0 - α ^ 2 * Ψ 0 2 0 - E₂) (α * E₀)
    have t4 := norm_sub_le (Ψ 4 2 0 - α ^ 2 * Ψ 0 2 0) E₂
    have t5 := norm_sub_le (Ψ 4 2 0) (α ^ 2 * Ψ 0 2 0)
    rw [norm_mul, norm_pow] at t5
    rw [norm_mul] at t3 t2
    rw [norm_mul, norm_mul] at t1
    have p1 : ‖A 0 1‖ * ‖A 1 1‖ * ‖D₀‖ ≤ ‖A 0 1‖ * ‖A 1 1‖ * δ₁ :=
      mul_le_mul_of_nonneg_left hD0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have p2 : ‖A 0 1‖ * ‖D₁‖ ≤ ‖A 0 1‖ * δ₁ := mul_le_mul_of_nonneg_left hD1 (norm_nonneg _)
    have p3 : ‖α‖ * ‖E₀‖ ≤ ‖α‖ * ε_step := mul_le_mul_of_nonneg_left hE0 (norm_nonneg _)
    have p5 : ‖α‖ ^ 2 * ‖Ψ 0 2 0‖ ≤ ‖α‖ ^ 2 * B₂ := mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
    linarith
  dsimp only [α, ε_step, δ₁] at hbound
  linarith

/-- **Statement-level disproof of Theorem 3.2**: there exist
parameters $\theta = 1/2 \in (0, 1)$, $\phi = \arccos(21/221) \in [0, 2\pi)$ with $\cos\phi \ne 0$,
$\tau = 2\pi - \phi \in [0, 2\pi)$ such that $e^{i\tau}$ is a genuine eigenvalue of $G^{(\phi)}$,
and $\varphi_1 = 1, \varphi_3 = -1$ with $|\varphi_1| + |\varphi_3| > 0$, for which the stated
density `modelOnePaperDensity θ ϕ τ φ₁ φ₃` is **not** a stationary density of
`modelOneCoin θ ϕ` for *any* initial state $\Phi \in \mathscr{F}(\mathbb{Z}, \mathbb{C}^3)$. -/
theorem modelOne_paper_density_not_stationary :
    let θ : ℝ := 1 / 2
    let ϕ : ℝ := Real.arccos (21 / 221)
    let τ : ℝ := 2 * Real.pi - ϕ
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ϕ ∈ Set.Ico 0 (2 * Real.pi) ∧
      Real.cos ϕ ≠ 0 ∧
      τ ∈ Set.Ico 0 (2 * Real.pi) ∧
      (∃ v : Fin 3 → ℂ, v ≠ 0 ∧
        (generalizedGroverMatrix ϕ).mulVec v = Complex.exp (Complex.I * (τ : ℂ)) • v) ∧
      (0 : ℝ) < ‖(1 : ℂ)‖ + ‖(-1 : ℂ)‖ ∧
      modelOnePaperDensity θ ϕ τ 1 (-1) ∉ StationaryDensities (modelOneCoin θ ϕ) := by
  dsimp only
  set ϕ : ℝ := Real.arccos (21 / 221)
  set τ : ℝ := 2 * Real.pi - ϕ
  have hcos : Real.cos ϕ = 21 / 221 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin ϕ = 220 / 221 := by
    rw [show ϕ = Real.arccos (21 / 221) from rfl, Real.sin_arccos,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 220 / 221)]
    congr 1; norm_num
  have htan : Real.tan ϕ = 220 / 21 := by rw [Real.tan_eq_sin_div_cos, hsin, hcos]; norm_num
  have hϕ_pos : 0 < ϕ := Real.arccos_pos.mpr (by norm_num)
  have hϕ_Ico : ϕ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨le_of_lt hϕ_pos, by linarith [Real.arccos_le_pi (21 / 221), Real.pi_pos]⟩
  have hτ_Ico : τ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨by dsimp [τ]; linarith [Real.arccos_le_pi (21 / 221), Real.pi_pos],
     by dsimp [τ]; linarith⟩
  have heig : ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
      (generalizedGroverMatrix ϕ).mulVec v = Complex.exp (Complex.I * (τ : ℂ)) • v := by
    refine ⟨fun _ ↦ 1, fun h0 ↦ by have := congr_fun h0 0; norm_num at this, ?_⟩
    have hexp : Complex.exp (Complex.I * (τ : ℂ)) =
        (21 / 221 : ℂ) - Complex.I * (220 / 221 : ℂ) := by
      dsimp only [τ]; rw [exp_two_pi_sub_mul_I, hcos, hsin]; push_cast; ring
    ext i; rw [hexp]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcos, hsin] <;> ring
  refine ⟨by norm_num, hϕ_Ico, by rw [hcos]; norm_num, hτ_Ico, heig, by norm_num, ?_⟩
  set G := generalizedGroverMatrix ϕ
  have hC1 : (modelOneCoin (1 / 2) ϕ 1).1 = G := by
    rw [modelOneCoin_apply, defectFactor_of_ne_zero (1 / 2) (by omega), one_smul]
  have hC2 : (modelOneCoin (1 / 2) ϕ 2).1 = G := by
    rw [modelOneCoin_apply, defectFactor_of_ne_zero (1 / 2) (by omega), one_smul]
  set μ := modelOnePaperDensity (1 / 2) ϕ τ 1 (-1)
  have hsum_τ : ϕ + τ = 2 * Real.pi := by dsimp [τ]; ring
  have hμ0 : μ 0 ≤ (29 / 20 : ℝ) ^ 2 := by
    dsimp only [μ, modelOnePaperDensity]; rw [hsum_τ, exp_four_pi_mul_int 0, htan]; norm_num
  have hμ2 : μ 2 ≤ (29 / 20 : ℝ) ^ 2 := by
    dsimp only [μ, modelOnePaperDensity]; rw [hsum_τ, exp_four_pi_mul_int 2, htan]; norm_num
  have hμ1 : (29 / 20 : ℝ) ^ 2 + (29 / 20 : ℝ) ^ 2 + (31 : ℝ) ^ 2 ≤ μ 1 := by
    dsimp only [μ, modelOnePaperDensity]
    rw [hsum_τ, exp_four_pi_mul_int 1, htan, defectFactor_half_zero]; norm_num
  refine not_stationary_of_four_step_resonance (modelOneCoin (1 / 2) ϕ) G hC1 hC2 μ
    (29 / 20) (29 / 20) 31 (by norm_num) (by norm_num) hμ0 hμ2 hμ1 ?_
  dsimp only
  have hn00 : ‖G 0 0‖ ≤ 7 / 221 := norm_le_of_normSq_le (by norm_num) (by
    simp only [G, generalizedGroverMatrix_00, hcos]; norm_num [Complex.normSq_apply])
  have hn22 : ‖G 2 2‖ ≤ 7 / 221 := norm_le_of_normSq_le (by norm_num) (by
    simp only [G, generalizedGroverMatrix_22, hcos]; norm_num [Complex.normSq_apply])
  have hn01_hi : ‖G 0 1‖ ≤ 14 / 221 := norm_le_of_normSq_le (by norm_num) (by
    simp only [G, generalizedGroverMatrix_01, hcos]; norm_num [Complex.normSq_apply])
  have hn01_lo : 14 / 221 ≤ ‖G 0 1‖ := le_norm_of_le_normSq (by
    simp only [G, generalizedGroverMatrix_01, hcos]; norm_num [Complex.normSq_apply])
  have hn10 : ‖G 1 0‖ ≤ 14 / 221 := norm_le_of_normSq_le (by norm_num) (by
    simp only [G, generalizedGroverMatrix_10, hcos]; norm_num [Complex.normSq_apply])
  have hn12 : ‖G 1 2‖ ≤ 14 / 221 := norm_le_of_normSq_le (by norm_num) (by
    simp only [G, generalizedGroverMatrix_12, hcos]; norm_num [Complex.normSq_apply])
  have hn21 : ‖G 2 1‖ ≤ 14 / 221 := norm_le_of_normSq_le (by norm_num) (by
    simp only [G, generalizedGroverMatrix_21, hcos]; norm_num [Complex.normSq_apply])
  have hn02 : ‖G 0 2‖ ≤ 1 := norm_le_of_normSq_le (by norm_num) (by
    simp only [G, generalizedGroverMatrix_02, hcos, hsin]; norm_num [Complex.normSq_apply])
  have hn11 : ‖G 1 1‖ ≤ 1 := norm_le_of_normSq_le (by norm_num) (by
    simp only [G, generalizedGroverMatrix_11, hcos, hsin]; norm_num [Complex.normSq_apply])
  have hnα : ‖G 0 2 * G 2 0‖ ≤ 1 := norm_le_of_normSq_le (by norm_num) (by
    simp only [G, generalizedGroverMatrix_02, generalizedGroverMatrix_20, hcos, hsin]
    norm_num [Complex.normSq_apply])
  have hnres : 197 / 100 ≤ ‖G 0 2 * G 2 0 + G 1 1 ^ 2‖ := le_norm_of_le_normSq (by
    simp only [G, generalizedGroverMatrix_02, generalizedGroverMatrix_20,
      generalizedGroverMatrix_11, hcos, hsin, sq]
    norm_num [Complex.normSq_apply])
  calc (1 + ‖G 0 2 * G 2 0‖ ^ 2) * (29 / 20) +
        (1 + ‖G 0 2 * G 2 0‖) * (‖G 0 0‖ * (29 / 20) +
          ‖G 0 2‖ * (‖G 2 1‖ + ‖G 2 2‖) * (29 / 20)) +
        ‖G 0 1‖ * (1 + ‖G 1 1‖) * (‖G 1 0‖ * (29 / 20) + ‖G 1 2‖ * (29 / 20))
    _ ≤ (1 + 1 ^ 2) * (29 / 20) +
        (1 + 1) * ((7 / 221) * (29 / 20) + 1 * (14 / 221 + 7 / 221) * (29 / 20)) +
        (14 / 221) * (1 + 1) * ((14 / 221) * (29 / 20) + (14 / 221) * (29 / 20)) := by gcongr
    _ < (14 / 221) * (197 / 100) * 31 := by norm_num
    _ ≤ ‖G 0 1‖ * ‖G 0 2 * G 2 0 + G 1 1 ^ 2‖ * 31 := by gcongr

/-- **Statement-level disproof of Section 3.2 Theorem**: there exist parameters
$\theta = 1/2 \in (0, 1)$, $\gamma = \arccos(31/481) \in [0, 2\pi)$ with $\cos\gamma \ne 0$,
$\xi \in [0, 2\pi)$ satisfying
$e^{i\xi} = \frac{10 - 26\cos(2\gamma) - 24i\sin(2\gamma)}{26 - 10\cos(2\gamma)}$, and
$\varphi_1, \varphi_3 \in \mathbb{C}$ with $|\varphi_1| + |\varphi_3| > 0$, for which the stated
density `modelTwoPaperDensity θ γ ξ φ₁ φ₃` is **not** a stationary density of
`modelTwoCoin θ γ` for *any* initial state $\Phi \in \mathscr{F}(\mathbb{Z}, \mathbb{C}^3)$. -/
theorem modelTwo_paper_density_not_stationary :
    let θ : ℝ := 1 / 2
    let γ : ℝ := Real.arccos (31 / 481)
    let w : ℂ :=
      (10 - 26 * (Real.cos (2 * γ) : ℂ) - 24 * Complex.I * (Real.sin (2 * γ) : ℂ)) /
        (26 - 10 * (Real.cos (2 * γ) : ℂ))
    let ξ : ℝ := 2 * Real.pi - Real.arccos w.re
    let φ₁ : ℂ := 1
    let φ₃ : ℂ := -(w ^ 4)
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      γ ∈ Set.Ico 0 (2 * Real.pi) ∧
      Real.cos γ ≠ 0 ∧
      ξ ∈ Set.Ico 0 (2 * Real.pi) ∧
      Complex.exp (Complex.I * (ξ : ℂ)) = w ∧
      (0 : ℝ) < ‖φ₁‖ + ‖φ₃‖ ∧
      modelTwoPaperDensity θ γ ξ φ₁ φ₃ ∉ StationaryDensities (modelTwoCoin θ γ) := by
  dsimp only
  set γ : ℝ := Real.arccos (31 / 481)
  have hcos : Real.cos γ = 31 / 481 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin γ = 480 / 481 := by
    rw [show γ = Real.arccos (31 / 481) from rfl, Real.sin_arccos,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 480 / 481)]
    congr 1; norm_num
  have htan : Real.tan γ = 480 / 31 := by rw [Real.tan_eq_sin_div_cos, hsin, hcos]; norm_num
  have hcos2 : Real.cos (2 * γ) = -229439 / 231361 := by rw [Real.cos_two_mul, hcos]; norm_num
  have hsin2 : Real.sin (2 * γ) = 29760 / 231361 := by rw [Real.sin_two_mul, hsin, hcos]; norm_num
  have hexp2γ : Complex.exp (2 * Complex.I * (γ : ℂ)) =
      (-229439 / 231361 : ℂ) + Complex.I * (29760 / 231361 : ℂ) := by
    have heq : 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I, hcos2, hsin2]; push_cast; ring
  have hγ_Ico : γ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨le_of_lt (Real.arccos_pos.mpr (by norm_num)),
     by linarith [Real.arccos_le_pi (31 / 481), Real.pi_pos]⟩
  set w : ℂ :=
    (10 - 26 * (Real.cos (2 * γ) : ℂ) - 24 * Complex.I * (Real.sin (2 * γ) : ℂ)) /
      (26 - 10 * (Real.cos (2 * γ) : ℂ))
  have hw_val : w = (517439 / 519361 : ℂ) - Complex.I * (44640 / 519361 : ℂ) := by
    dsimp only [w]
    rw [hcos2, hsin2]
    push_cast
    rw [div_eq_iff (by norm_num [Complex.ext_iff])]
    norm_num [Complex.ext_iff]
  have hw_re : w.re = 517439 / 519361 := by rw [hw_val]; norm_num
  set ξ : ℝ := 2 * Real.pi - Real.arccos w.re
  have hξ0_pos : 0 < Real.arccos w.re := Real.arccos_pos.mpr (by rw [hw_re]; norm_num)
  have hξ_Ico : ξ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨by dsimp [ξ]; linarith [Real.arccos_le_pi w.re, Real.pi_pos],
     by dsimp [ξ]; linarith⟩
  have hexp_ξ : Complex.exp (Complex.I * (ξ : ℂ)) = w := by
    dsimp only [ξ]; rw [exp_two_pi_sub_mul_I]
    have hc : Real.cos (Real.arccos w.re) = 517439 / 519361 := by
      rw [Real.cos_arccos (by rw [hw_re]; norm_num) (by rw [hw_re]; norm_num), hw_re]
    have hs : Real.sin (Real.arccos w.re) = 44640 / 519361 := by
      rw [Real.sin_arccos, hw_re, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 44640 / 519361)]
      congr 1; norm_num
    rw [hc, hs, hw_val]; push_cast; ring
  have hw_norm : ‖w‖ = 1 := norm_le_of_normSq_le (by norm_num) (by
    rw [hw_val]; norm_num [Complex.normSq_apply]) |>.antisymm (le_norm_of_le_normSq (by
    rw [hw_val]; norm_num [Complex.normSq_apply]))
  have hφ_pos : (0 : ℝ) < ‖(1 : ℂ)‖ + ‖-(w ^ 4)‖ := by
    rw [norm_one, norm_neg, norm_pow, hw_norm]; norm_num
  refine ⟨by norm_num, hγ_Ico, by rw [hcos]; norm_num, hξ_Ico, hexp_ξ, hφ_pos, ?_⟩
  set A := modelTwoMatrix γ
  have hC1 : (modelTwoCoin (1 / 2) γ 1).1 = A := by
    rw [modelTwoCoin_apply, defectFactor_of_ne_zero (1 / 2) (by omega), one_smul]
  have hC2 : (modelTwoCoin (1 / 2) γ 2).1 = A := by
    rw [modelTwoCoin_apply, defectFactor_of_ne_zero (1 / 2) (by omega), one_smul]
  set μ := modelTwoPaperDensity (1 / 2) γ ξ 1 (-(w ^ 4))
  have hexp_2ξ (n : ℕ) : Complex.exp (2 * Complex.I * (ξ : ℂ) * (n : ℂ)) = w ^ (2 * n) := by
    have hmul : 2 * Complex.I * (ξ : ℂ) * (n : ℂ) = ((2 * n : ℕ) : ℂ) * (Complex.I * (ξ : ℂ)) := by
      push_cast; ring
    rw [hmul, Complex.exp_nat_mul, hexp_ξ]
  have hnorm_w4 : ‖-(w ^ 4)‖ = 1 := by rw [norm_neg, norm_pow, hw_norm, one_pow]
  have hp4 (z : ℂ) : z ^ 4 = (z * z) * (z * z) := by ring
  have hp2 (z : ℂ) : z ^ 2 = z * z := by ring
  have hμ0 : μ 0 ≤ (9 : ℝ) ^ 2 := by
    dsimp only [μ, modelTwoPaperDensity]
    rw [norm_one, hnorm_w4, Int.cast_zero, mul_zero, Complex.exp_zero, htan, hp4 w, hw_val]
    norm_num
  have hμ2 : μ 2 ≤ (29 / 20 : ℝ) ^ 2 := by
    dsimp only [μ, modelTwoPaperDensity]
    have h2 : Complex.exp (2 * Complex.I * (ξ : ℂ) * ((2 : ℤ) : ℂ)) = w ^ 4 := by
      simpa using hexp_2ξ 2
    rw [norm_one, hnorm_w4, h2, htan, hp4 w, hw_val]
    norm_num
  have hμ1 : (9 : ℝ) ^ 2 + (29 / 20 : ℝ) ^ 2 + (45 : ℝ) ^ 2 ≤ μ 1 := by
    dsimp only [μ, modelTwoPaperDensity]
    have h1 : Complex.exp (2 * Complex.I * (ξ : ℂ) * ((1 : ℤ) : ℂ)) = w ^ 2 := by
      simpa using hexp_2ξ 1
    rw [norm_one, hnorm_w4, defectFactor_half_zero, h1, htan, hp4 w, hp2 w, hw_val]
    norm_num
  refine not_stationary_of_four_step_resonance (modelTwoCoin (1 / 2) γ) A hC1 hC2 μ
    9 (29 / 20) 45 (by norm_num) (by norm_num) hμ0 hμ2 hμ1 ?_
  dsimp only
  have hn00 : ‖A 0 0‖ ≤ 31 / 1443 := norm_le_of_normSq_le (by norm_num) (by
    simp only [A, modelTwoMatrix_00, hexp2γ]; norm_num [Complex.normSq_apply])
  have hn22 : ‖A 2 2‖ ≤ 31 / 1443 := norm_le_of_normSq_le (by norm_num) (by
    simp only [A, modelTwoMatrix_22, hexp2γ]; norm_num [Complex.normSq_apply])
  have hn01_hi : ‖A 0 1‖ ≤ 62 / 1443 := norm_le_of_normSq_le (by norm_num) (by
    simp only [A, modelTwoMatrix_01, hexp2γ]; norm_num [Complex.normSq_apply])
  have hn01_lo : 62 / 1443 ≤ ‖A 0 1‖ := le_norm_of_le_normSq (by
    simp only [A, modelTwoMatrix_01, hexp2γ]; norm_num [Complex.normSq_apply])
  have hn10 : ‖A 1 0‖ ≤ 62 / 1443 := norm_le_of_normSq_le (by norm_num) (by
    simp only [A, modelTwoMatrix_10, hexp2γ]; norm_num [Complex.normSq_apply])
  have hn12 : ‖A 1 2‖ ≤ 62 / 1443 := norm_le_of_normSq_le (by norm_num) (by
    simp only [A, modelTwoMatrix_12, hexp2γ]; norm_num [Complex.normSq_apply])
  have hn21 : ‖A 2 1‖ ≤ 62 / 1443 := norm_le_of_normSq_le (by norm_num) (by
    simp only [A, modelTwoMatrix_21, hexp2γ]; norm_num [Complex.normSq_apply])
  have hn02 : ‖A 0 2‖ ≤ 1 := norm_le_of_normSq_le (by norm_num) (by
    simp only [A, modelTwoMatrix_02, hexp2γ]; norm_num [Complex.normSq_apply])
  have hn11 : ‖A 1 1‖ ≤ 1 := norm_le_of_normSq_le (by norm_num) (by
    simp only [A, modelTwoMatrix_11, hexp2γ]; norm_num [Complex.normSq_apply])
  have hnα : ‖A 0 2 * A 2 0‖ ≤ 1 := norm_le_of_normSq_le (by norm_num) (by
    simp only [A, modelTwoMatrix_02, modelTwoMatrix_20, hexp2γ]
    norm_num [Complex.normSq_apply])
  have hnres : 198 / 100 ≤ ‖A 0 2 * A 2 0 + A 1 1 ^ 2‖ := le_norm_of_le_normSq (by
    simp only [A, modelTwoMatrix_02, modelTwoMatrix_20, modelTwoMatrix_11, hexp2γ, sq]
    norm_num [Complex.normSq_apply])
  calc (1 + ‖A 0 2 * A 2 0‖ ^ 2) * (29 / 20) +
        (1 + ‖A 0 2 * A 2 0‖) * (‖A 0 0‖ * 9 + ‖A 0 2‖ * (‖A 2 1‖ + ‖A 2 2‖) * (29 / 20)) +
        ‖A 0 1‖ * (1 + ‖A 1 1‖) * (‖A 1 0‖ * 9 + ‖A 1 2‖ * (29 / 20))
    _ ≤ (1 + 1 ^ 2) * (29 / 20) +
        (1 + 1) * ((31 / 1443) * 9 + 1 * (62 / 1443 + 31 / 1443) * (29 / 20)) +
        (62 / 1443) * (1 + 1) * ((62 / 1443) * 9 + (62 / 1443) * (29 / 20)) := by gcongr
    _ < (62 / 1443) * (198 / 100) * 45 := by norm_num
    _ ≤ ‖A 0 1‖ * ‖A 0 2 * A 2 0 + A 1 1 ^ 2‖ * 45 := by gcongr

end Papers.arxiv_2310_08898
