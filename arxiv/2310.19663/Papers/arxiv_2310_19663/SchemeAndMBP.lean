module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Zhonghua Qiao, Lili Ju, "A
   linear doubly stabilized Crank-Nicolson scheme for the Allen-Cahn equation with a general
   mobility", arXiv:2310.19663 (v1), https://arxiv.org/abs/2310.19663. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D.Basic
public import Papers.arxiv_2310_19663.ContinuousModel
public import Papers.arxiv_2310_19663.EnergyAndTruncation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear Doubly Stabilized Crank–Nicolson Scheme and Discrete Maximum Bound Principle

Discrete free energy, fully discrete linear stabilized BDF1 and doubly stabilized Crank–Nicolson
(CN) schemes, unique solvability via diagonally dominant M-matrices, and conditional and
unconditional discrete maximum bound principles (MBP) for the 2D Allen–Cahn equation with general
mobility:

1. **Discrete integration by parts, free energy, and fully discrete schemes**:
   - `Papers.arxiv_2310_19663.discrete_integration_by_parts` (Lemma 2.1 / `\label{intpat}`):
     $-\langle \Delta_h U, V \rangle_\Omega = [\nabla_h U, \nabla_h V]_\Omega$.
   - `Papers.arxiv_2310_19663.discreteFreeEnergy`: discrete Ginzburg–Landau free energy
     $E_h(U) = \frac{\varepsilon^2}{2}\|\nabla_h U\|_h^2 + \langle F(U), 1\rangle_\Omega$,
     its non-negativity, Laplacian inner-product form, and Kronecker matrix form.
   - `Papers.arxiv_2310_19663.IsBDF1Step`, `Papers.arxiv_2310_19663.IsCNStep`,
     `Papers.arxiv_2310_19663.IsBDF1Trajectory`,
     `Papers.arxiv_2310_19663.IsCNTrajectory`: fully discrete BDF1 and doubly stabilized CN
     schemes on non-uniform temporal partitions `TimePartition T N`.
2. **M-matrix invertibility and unique solvability**:
   - `Papers.arxiv_2310_19663.weightedNeumannMatrix`,
     `Papers.arxiv_2310_19663.mmatrix_linfty_coercivity` (Lemma 2.3 / `\label{lemm2}`),
     `Papers.arxiv_2310_19663.existsUnique_bdf1Step`,
     `Papers.arxiv_2310_19663.existsUnique_cnStep`,
     `Papers.arxiv_2310_19663.exists_cnTrajectory_of_nonneg`,
     `Papers.arxiv_2310_19663.exists_cnTrajectory_unconditional`,
     `Papers.arxiv_2310_19663.exists_cnTrajectory_conditional`.
3. **Stabilization bound and discrete MBP preservation**:
   - `Papers.arxiv_2310_19663.abs_stabilizer_sub_allenCahnReaction_le` (Lemma 2.4 /
     `\label{para}`): $|S_1 \rho - f(\rho)| \le S_1$ on $[-1, 1]$.
   - `Papers.arxiv_2310_19663.bdf1Step_mbp`, `Papers.arxiv_2310_19663.bdf1_mbp`,
     `Papers.arxiv_2310_19663.bdf1Step_energy_decreasing`,
     `Papers.arxiv_2310_19663.bdf1_energy_decreasing` (Lemma 2.2 / `\label{lem1}`).
   - `Papers.arxiv_2310_19663.cnStep_mbp_conditional`,
     `Papers.arxiv_2310_19663.cn_mbp_conditional`,
     `Papers.arxiv_2310_19663.cnStep_mbp_unconditional`,
     `Papers.arxiv_2310_19663.cn_mbp_unconditional` (Theorem 2.1 / `\label{thmMBP}`).
4. **Non-vacuity and sharpness witnesses**:
   - `Papers.arxiv_2310_19663.mbp_constant_and_degenerate_witnesses` and
     `Papers.arxiv_2310_19663.cn_mbp_conditional_sharpness_witness`.

## Source correspondence

- `CN-AC-older-version.tex` (`arXiv:2310.19663v1`):
  - Section 2.1, Lemma 2.1: discrete integration by parts
    $-\langle \Delta_h U, V \rangle_\Omega = [\nabla_h U, \nabla_h V]_\Omega$.
  - Section 2.2–2.3, Equations (2.6)–(2.9), (2.11)–(2.15): BDF1 scheme, discrete free energy
    $E_h(\Phi^n)$, and linear doubly stabilized CN scheme.
  - Section 2.2, Lemma 2.2: unconditional MBP and constant-mobility energy
    dissipation of BDF1.
  - Section 2.3, Lemma 2.3, Lemma 2.4, and Theorem 2.1: M-matrix coercivity, stabilizer bound,
    conditional MBP under $S_2 = 0$,
    and unconditional MBP under $S_2 \ge (S_1/4 + L\varepsilon^2/h^2)^2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19663

open scoped BigOperators Matrix

/-! ### 1. Discrete Free Energy and Fully Discrete Schemes -/

/-- Discrete integration by parts:
`-\langle \Delta_h U, V \rangle_\Omega = [\nabla_h U, \nabla_h V]_\Omega` for all cell-centered
functions `U, V`. -/
theorem discrete_integration_by_parts (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    -NumericalAnalysis.cellInner M h (NumericalAnalysis.neumannLaplacian2DApply M h U) V =
      NumericalAnalysis.gradInner M h
        (NumericalAnalysis.staggeredGradX M h U, NumericalAnalysis.staggeredGradY M h U)
        (NumericalAnalysis.staggeredGradX M h V, NumericalAnalysis.staggeredGradY M h V) :=
  NumericalAnalysis.cellInner_neg_neumannLaplacian2DApply_eq_gradInner M h U V

/-- Discrete Ginzburg–Landau free energy
`E_h(U) = (ε^2 / 2) * ‖∇_h U‖_h^2 + h^2 * ∑ p, F(U p)`. -/
noncomputable def discreteFreeEnergy (M : ℕ) (h ε : ℝ) (U : Fin M × Fin M → ℝ) : ℝ :=
  (ε ^ 2 / 2) * NumericalAnalysis.gradNormSq M h U +
    h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (U p)

lemma discreteFreeEnergy_def (M : ℕ) (h ε : ℝ) (U : Fin M × Fin M → ℝ) :
    discreteFreeEnergy M h ε U =
      (ε ^ 2 / 2) * NumericalAnalysis.gradNormSq M h U +
        h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (U p) := rfl

@[simp, grind =] lemma discreteFreeEnergy_apply (M : ℕ) (h ε : ℝ) (U : Fin M × Fin M → ℝ) :
    discreteFreeEnergy M h ε U =
      (ε ^ 2 / 2) * NumericalAnalysis.gradNormSq M h U +
        h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (U p) := rfl

/-- Non-negativity of the discrete Ginzburg–Landau free energy `E_h(U) ≥ 0`. -/
theorem discreteFreeEnergy_nonneg (M : ℕ) (h ε : ℝ) (U : Fin M × Fin M → ℝ) :
    0 ≤ discreteFreeEnergy M h ε U := by
  rw [discreteFreeEnergy_apply]
  exact add_nonneg
    (mul_nonneg (by positivity) (NumericalAnalysis.gradNormSq_nonneg M h U))
    (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦ doubleWell_nonneg (U p)))

/-- Discrete integration-by-parts form of the discrete free energy:
`E_h(U) = -(ε^2 / 2) * ⟪Δ_h U, U⟫_h + h^2 * ∑ p, F(U p)`. -/
theorem discreteFreeEnergy_eq_laplacian (M : ℕ) (h ε : ℝ) (U : Fin M × Fin M → ℝ) :
    discreteFreeEnergy M h ε U =
      -(ε ^ 2 / 2) *
          NumericalAnalysis.cellInner M h (NumericalAnalysis.neumannLaplacian2DApply M h U) U +
        h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (U p) := by
  rw [discreteFreeEnergy_apply, NumericalAnalysis.cellInner_neumannLaplacian2DApply_self]
  ring

/-- Kronecker matrix form of the discrete free energy:
`E_h(U) = -(h^2 * ε^2 / 2) * (U ⬝ᵥ (D_h *ᵥ U)) + h^2 * ∑ p, F(U p)`. -/
theorem discreteFreeEnergy_eq_matrix (M : ℕ) (h ε : ℝ) (U : Fin M × Fin M → ℝ) :
    discreteFreeEnergy M h ε U =
      -(h ^ 2 * ε ^ 2 / 2) *
          dotProduct U (NumericalAnalysis.neumannLaplacian2DMatrix M h *ᵥ U) +
        h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (U p) := by
  rw [discreteFreeEnergy_eq_laplacian, NumericalAnalysis.cellInner_apply,
    NumericalAnalysis.neumannLaplacian2DMatrix_mulVec_eq]
  simp_rw [dotProduct, mul_comm (U _)]
  ring

/-- Single step of the linear stabilized BDF1 scheme:
`(Φnext - Φn) / τ - ε^2 M(Φn) Δ_h Φnext + f(Φn) + S₁ (Φnext - Φn) = 0`. -/
noncomputable def IsBDF1Step (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ τ : ℝ)
    (Φn Φnext : Fin M × Fin M → ℝ) : Prop :=
  ∀ p : Fin M × Fin M,
    (Φnext p - Φn p) / τ -
      ε ^ 2 * mob (Φn p) * NumericalAnalysis.neumannLaplacian2DApply M h Φnext p +
      allenCahnReaction mob (Φn p) + S₁ * (Φnext p - Φn p) = 0

lemma isBDF1Step_def (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ τ : ℝ)
    (Φn Φnext : Fin M × Fin M → ℝ) :
    IsBDF1Step M h ε mob S₁ τ Φn Φnext ↔
      ∀ p : Fin M × Fin M,
        (Φnext p - Φn p) / τ -
          ε ^ 2 * mob (Φn p) * NumericalAnalysis.neumannLaplacian2DApply M h Φnext p +
          allenCahnReaction mob (Φn p) + S₁ * (Φnext p - Φn p) = 0 := Iff.rfl

/-- Single step of the linear doubly stabilized Crank–Nicolson (CN) scheme:
1. Half-step BDF1 predictor `Φhalf = BDF1(Φn, τ / 2)`.
2. Full-step stabilized Crank–Nicolson update for `Φnext`. -/
noncomputable def IsCNStep (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ S₂ τ : ℝ)
    (Φn Φhalf Φnext : Fin M × Fin M → ℝ) : Prop :=
  IsBDF1Step M h ε mob S₁ (τ / 2) Φn Φhalf ∧
    ∀ p : Fin M × Fin M,
      (Φnext p - Φn p) / τ -
        ε ^ 2 * mob (Φhalf p) *
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φnext + Φn)) p +
        allenCahnReaction mob (Φhalf p) +
        S₁ * ((Φnext p + Φn p) / 2 - Φhalf p) +
        S₂ * τ * (Φnext p - Φn p) = 0

lemma isCNStep_def (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ S₂ τ : ℝ)
    (Φn Φhalf Φnext : Fin M × Fin M → ℝ) :
    IsCNStep M h ε mob S₁ S₂ τ Φn Φhalf Φnext ↔
      IsBDF1Step M h ε mob S₁ (τ / 2) Φn Φhalf ∧
        ∀ p : Fin M × Fin M,
          (Φnext p - Φn p) / τ -
            ε ^ 2 * mob (Φhalf p) *
              NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φnext + Φn)) p +
            allenCahnReaction mob (Φhalf p) +
            S₁ * ((Φnext p + Φn p) / 2 - Φhalf p) +
            S₂ * τ * (Φnext p - Φn p) = 0 := Iff.rfl

/-- Full BDF1 trajectory over a non-uniform temporal partition `pt : TimePartition T N`. -/
noncomputable def IsBDF1Trajectory (LΩ T ε : ℝ) (M : ℕ) (mob : ℝ → ℝ) (S₁ : ℝ)
    {N : ℕ} (pt : TimePartition T N) (Φ : ℕ → Fin M × Fin M → ℝ) : Prop :=
  ∀ n : Fin N, IsBDF1Step M (LΩ / (M : ℝ)) ε mob S₁ (pt.step n) (Φ n.1) (Φ (n.1 + 1))

lemma isBDF1Trajectory_def (LΩ T ε : ℝ) (M : ℕ) (mob : ℝ → ℝ) (S₁ : ℝ)
    {N : ℕ} (pt : TimePartition T N) (Φ : ℕ → Fin M × Fin M → ℝ) :
    IsBDF1Trajectory LΩ T ε M mob S₁ pt Φ ↔
      ∀ n : Fin N, IsBDF1Step M (LΩ / (M : ℝ)) ε mob S₁ (pt.step n) (Φ n.1) (Φ (n.1 + 1)) :=
  Iff.rfl

/-- Full linear doubly stabilized CN trajectory over `pt : TimePartition T N`. -/
noncomputable def IsCNTrajectory (LΩ T ε : ℝ) (M : ℕ) (mob : ℝ → ℝ) (S₁ S₂ : ℝ)
    {N : ℕ} (pt : TimePartition T N) (Φ Φhalf : ℕ → Fin M × Fin M → ℝ) : Prop :=
  ∀ n : Fin N,
    IsCNStep M (LΩ / (M : ℝ)) ε mob S₁ S₂ (pt.step n) (Φ n.1) (Φhalf n.1) (Φ (n.1 + 1))

lemma isCNTrajectory_def (LΩ T ε : ℝ) (M : ℕ) (mob : ℝ → ℝ) (S₁ S₂ : ℝ)
    {N : ℕ} (pt : TimePartition T N) (Φ Φhalf : ℕ → Fin M × Fin M → ℝ) :
    IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf ↔
      ∀ n : Fin N,
        IsCNStep M (LΩ / (M : ℝ)) ε mob S₁ S₂ (pt.step n) (Φ n.1) (Φhalf n.1) (Φ (n.1 + 1)) :=
  Iff.rfl

/-! ### 2. Diagonally Dominant M-Matrix Coercivity and Unique Solvability -/

/-- Diagonally dominant M-matrix $\ell^\infty$ coercivity:
`a * ‖U‖_∞ ≤ ‖(a I - B) U‖_∞` whenever `B` has non-positive diagonal entries and diagonally
dominant rows. -/
theorem mmatrix_linfty_coercivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hdiag : ∀ i : ι, B i i ≤ 0)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |B i j| ≤ |B i i|)
    {a : ℝ} (ha : 0 < a) (U : ι → ℝ) :
    a * NumericalAnalysis.gridLinftyNorm U ≤
      NumericalAnalysis.gridLinftyNorm ((a • (1 : Matrix ι ι ℝ) - B) *ᵥ U) :=
  NumericalAnalysis.linfty_norm_le_of_sub_diagDom hdiag hdom ha U

/-- Mobility-weighted discrete Neumann Laplacian matrix
`(weightedNeumannMatrix M h ε w) p q = (ε^2 * w p) * (neumannLaplacian2DMatrix M h) p q`. -/
noncomputable def weightedNeumannMatrix (M : ℕ) (h ε : ℝ) (w : Fin M × Fin M → ℝ) :
    Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
  Matrix.diagonal (fun p ↦ ε ^ 2 * w p) * NumericalAnalysis.neumannLaplacian2DMatrix M h

lemma weightedNeumannMatrix_apply (M : ℕ) (h ε : ℝ) (w : Fin M × Fin M → ℝ)
    (p q : Fin M × Fin M) :
    weightedNeumannMatrix M h ε w p q =
      (ε ^ 2 * w p) * NumericalAnalysis.neumannLaplacian2DMatrix M h p q := by
  simp [weightedNeumannMatrix]

lemma weightedNeumannMatrix_mulVec_eq (M : ℕ) (h ε : ℝ) (w U : Fin M × Fin M → ℝ)
    (p : Fin M × Fin M) :
    (weightedNeumannMatrix M h ε w *ᵥ U) p =
      ε ^ 2 * w p * NumericalAnalysis.neumannLaplacian2DApply M h U p := by
  rw [weightedNeumannMatrix, ← Matrix.mulVec_mulVec,
    NumericalAnalysis.neumannLaplacian2DMatrix_mulVec_eq, Matrix.mulVec_diagonal]

lemma weightedNeumannMatrix_diag_nonpos (M : ℕ) (h ε : ℝ) {w : Fin M × Fin M → ℝ}
    (hw : ∀ p, 0 ≤ w p) (p : Fin M × Fin M) :
    weightedNeumannMatrix M h ε w p p ≤ 0 := by
  rw [weightedNeumannMatrix_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg ε) (hw p))
    (NumericalAnalysis.neumannLaplacian2DMatrix_diag_nonpos M h p)

lemma weightedNeumannMatrix_diagDom (M : ℕ) (h ε : ℝ) {w : Fin M × Fin M → ℝ}
    (hw : ∀ p, 0 ≤ w p) (p : Fin M × Fin M) :
    ∑ q ∈ Finset.univ.erase p, |weightedNeumannMatrix M h ε w p q| ≤
      |weightedNeumannMatrix M h ε w p p| := by
  have hc : 0 ≤ ε ^ 2 * w p := mul_nonneg (sq_nonneg ε) (hw p)
  have hsum : (∑ q ∈ Finset.univ.erase p, |weightedNeumannMatrix M h ε w p q|) =
      (ε ^ 2 * w p) *
        ∑ q ∈ Finset.univ.erase p, |NumericalAnalysis.neumannLaplacian2DMatrix M h p q| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [weightedNeumannMatrix_apply, abs_mul, abs_of_nonneg hc]
  rw [hsum, weightedNeumannMatrix_apply, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (NumericalAnalysis.neumannLaplacian2DMatrix_diagDom M h p) hc

/-- Equivalence between `IsBDF1Step` and the diagonally dominant linear system
`((1/τ + S₁) I - ε^2 diag(M(Φn)) D_h) Φnext = (1/τ + S₁) Φn - f(Φn)`. -/
theorem isBDF1Step_iff_matrix_eq (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (Φn Φnext : Fin M × Fin M → ℝ) :
    IsBDF1Step M h ε mob S₁ τ Φn Φnext ↔
      ((1 / τ + S₁) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) -
          weightedNeumannMatrix M h ε (fun p ↦ mob (Φn p))) *ᵥ Φnext =
        fun p ↦ (1 / τ + S₁) * Φn p - allenCahnReaction mob (Φn p) := by
  rw [isBDF1Step_def, funext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, weightedNeumannMatrix_mulVec_eq]
  have hdiff : ((1 / τ + S₁) * Φnext p -
        ε ^ 2 * mob (Φn p) * NumericalAnalysis.neumannLaplacian2DApply M h Φnext p) -
      ((1 / τ + S₁) * Φn p - allenCahnReaction mob (Φn p)) =
      (Φnext p - Φn p) / τ -
        ε ^ 2 * mob (Φn p) * NumericalAnalysis.neumannLaplacian2DApply M h Φnext p +
        allenCahnReaction mob (Φn p) + S₁ * (Φnext p - Φn p) := by
    field_simp; ring
  rw [← sub_eq_zero (a := ((1 / τ + S₁) * Φnext p -
      ε ^ 2 * mob (Φn p) * NumericalAnalysis.neumannLaplacian2DApply M h Φnext p)), hdiff]

/-- Unique solvability of the linear stabilized BDF1 step for any `τ > 0`, `S₁ ≥ 0`, and
non-negative mobility `M(Φn) ≥ 0`. -/
theorem existsUnique_bdf1Step (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hS₁ : 0 ≤ S₁) (Φn : Fin M × Fin M → ℝ)
    (hmob : ∀ p, 0 ≤ mob (Φn p)) :
    ∃! Φnext : Fin M × Fin M → ℝ, IsBDF1Step M h ε mob S₁ τ Φn Φnext := by
  have ha : 0 < 1 / τ + S₁ := add_pos_of_pos_of_nonneg (one_div_pos.2 hτ) hS₁
  let A : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
    (1 / τ + S₁) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) -
      weightedNeumannMatrix M h ε (fun p ↦ mob (Φn p))
  have hunit : IsUnit A := NumericalAnalysis.isUnit_sub_of_diagDom
    (weightedNeumannMatrix_diag_nonpos M h ε hmob)
    (weightedNeumannMatrix_diagDom M h ε hmob) ha
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hunit
  let b : Fin M × Fin M → ℝ := fun p ↦ (1 / τ + S₁) * Φn p - allenCahnReaction mob (Φn p)
  have hsol : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  refine ⟨A⁻¹ *ᵥ b, (isBDF1Step_iff_matrix_eq M h ε mob S₁ hτ.ne' Φn (A⁻¹ *ᵥ b)).2 hsol, ?_⟩
  intro U hU
  have hAU : A *ᵥ U = b := (isBDF1Step_iff_matrix_eq M h ε mob S₁ hτ.ne' Φn U).1 hU
  rw [← Matrix.one_mulVec U, ← Matrix.nonsing_inv_mul A hdet, ← Matrix.mulVec_mulVec, hAU]

/-- Equivalence between the full Crank–Nicolson step equation and the diagonally dominant linear
system
`((1/τ + S₁/2 + S₂ τ) I - (ε^2 / 2) diag(M(Φhalf)) D_h) Φnext`
`= Q_{n+1} Φn + S₁ Φhalf - f(Φhalf)`. -/
theorem isCNStep_second_iff_matrix_eq (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ S₂ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (Φn Φhalf Φnext : Fin M × Fin M → ℝ) :
    (∀ p : Fin M × Fin M,
      (Φnext p - Φn p) / τ -
        ε ^ 2 * mob (Φhalf p) *
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φnext + Φn)) p +
        allenCahnReaction mob (Φhalf p) +
        S₁ * ((Φnext p + Φn p) / 2 - Φhalf p) +
        S₂ * τ * (Φnext p - Φn p) = 0) ↔
      ((1 / τ + S₁ / 2 + S₂ * τ) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) -
          weightedNeumannMatrix M h ε (fun p ↦ (1 / 2 : ℝ) * mob (Φhalf p))) *ᵥ Φnext =
        fun p ↦
          (((1 / τ - S₁ / 2 + S₂ * τ) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) +
            weightedNeumannMatrix M h ε (fun p ↦ (1 / 2 : ℝ) * mob (Φhalf p))) *ᵥ Φn) p +
          S₁ * Φhalf p - allenCahnReaction mob (Φhalf p) := by
  rw [funext_iff]
  refine forall_congr' fun p ↦ ?_
  have hlin : NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φnext + Φn)) p =
      (1 / 2 : ℝ) * (NumericalAnalysis.neumannLaplacian2DApply M h Φnext p +
        NumericalAnalysis.neumannLaplacian2DApply M h Φn p) := by
    rw [NumericalAnalysis.neumannLaplacian2DApply_smul,
      NumericalAnalysis.neumannLaplacian2DApply_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hlin, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, weightedNeumannMatrix_mulVec_eq, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, weightedNeumannMatrix_mulVec_eq]
  have hdiff : ((1 / τ + S₁ / 2 + S₂ * τ) * Φnext p -
        ε ^ 2 * ((1 / 2 : ℝ) * mob (Φhalf p)) *
          NumericalAnalysis.neumannLaplacian2DApply M h Φnext p) -
      ((((1 / τ - S₁ / 2 + S₂ * τ) * Φn p +
        ε ^ 2 * ((1 / 2 : ℝ) * mob (Φhalf p)) *
          NumericalAnalysis.neumannLaplacian2DApply M h Φn p)) +
        S₁ * Φhalf p - allenCahnReaction mob (Φhalf p)) =
      (Φnext p - Φn p) / τ -
        ε ^ 2 * mob (Φhalf p) * ((1 / 2 : ℝ) *
          (NumericalAnalysis.neumannLaplacian2DApply M h Φnext p +
            NumericalAnalysis.neumannLaplacian2DApply M h Φn p)) +
        allenCahnReaction mob (Φhalf p) +
        S₁ * ((Φnext p + Φn p) / 2 - Φhalf p) +
        S₂ * τ * (Φnext p - Φn p) := by
    field_simp; ring
  rw [← sub_eq_zero (a := ((1 / τ + S₁ / 2 + S₂ * τ) * Φnext p -
      ε ^ 2 * ((1 / 2 : ℝ) * mob (Φhalf p)) *
        NumericalAnalysis.neumannLaplacian2DApply M h Φnext p)), hdiff]

/-- Unique solvability of the second stage of `IsCNStep` given `Φhalf` with `0 ≤ mob (Φhalf p)`. -/
theorem existsUnique_cnStep_second (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ S₂ : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (Φn Φhalf : Fin M × Fin M → ℝ)
    (hmob : ∀ p, 0 ≤ mob (Φhalf p)) :
    ∃! Φnext : Fin M × Fin M → ℝ,
      ∀ p : Fin M × Fin M,
        (Φnext p - Φn p) / τ -
          ε ^ 2 * mob (Φhalf p) *
            NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φnext + Φn)) p +
          allenCahnReaction mob (Φhalf p) +
          S₁ * ((Φnext p + Φn p) / 2 - Φhalf p) +
          S₂ * τ * (Φnext p - Φn p) = 0 := by
  have ha : 0 < 1 / τ + S₁ / 2 + S₂ * τ := by positivity
  let w : Fin M × Fin M → ℝ := fun p ↦ (1 / 2 : ℝ) * mob (Φhalf p)
  have hw : ∀ p, 0 ≤ w p := fun p ↦ mul_nonneg (by norm_num) (hmob p)
  let A : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
    (1 / τ + S₁ / 2 + S₂ * τ) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) -
      weightedNeumannMatrix M h ε w
  have hunit : IsUnit A := NumericalAnalysis.isUnit_sub_of_diagDom
    (weightedNeumannMatrix_diag_nonpos M h ε hw)
    (weightedNeumannMatrix_diagDom M h ε hw) ha
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hunit
  let b : Fin M × Fin M → ℝ := fun p ↦
    (((1 / τ - S₁ / 2 + S₂ * τ) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) +
      weightedNeumannMatrix M h ε w) *ᵥ Φn) p +
    S₁ * Φhalf p - allenCahnReaction mob (Φhalf p)
  have hsol : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  refine ⟨A⁻¹ *ᵥ b,
    (isCNStep_second_iff_matrix_eq M h ε mob S₁ S₂ hτ.ne' Φn Φhalf (A⁻¹ *ᵥ b)).2 hsol, ?_⟩
  intro U hU
  have hAU : A *ᵥ U = b := (isCNStep_second_iff_matrix_eq M h ε mob S₁ S₂ hτ.ne' Φn Φhalf U).1 hU
  rw [← Matrix.one_mulVec U, ← Matrix.nonsing_inv_mul A hdet, ← Matrix.mulVec_mulVec, hAU]

/-- Joint unique solvability of the two-stage CN step `IsCNStep` when `0 ≤ mob ρ` on `ℝ`. -/
theorem existsUnique_cnStep_of_nonneg (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ S₂ : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (Φn : Fin M × Fin M → ℝ)
    (hmob : ∀ ρ : ℝ, 0 ≤ mob ρ) :
    ∃! q : (Fin M × Fin M → ℝ) × (Fin M × Fin M → ℝ),
      IsCNStep M h ε mob S₁ S₂ τ Φn q.1 q.2 := by
  obtain ⟨Φhalf, hhalf, hhalf_uniq⟩ :=
    existsUnique_bdf1Step M h ε mob S₁ (half_pos hτ) hS₁ Φn (fun p ↦ hmob (Φn p))
  obtain ⟨Φnext, hnext, hnext_uniq⟩ :=
    existsUnique_cnStep_second M h ε mob S₁ S₂ hτ hS₁ hS₂ Φn Φhalf (fun p ↦ hmob (Φhalf p))
  refine ⟨(Φhalf, Φnext), ⟨hhalf, hnext⟩, ?_⟩
  rintro ⟨U1, U2⟩ ⟨h1, h2⟩
  have heq1 : U1 = Φhalf := hhalf_uniq U1 h1
  subst heq1
  exact Prod.ext rfl (hnext_uniq U2 h2)

/-! ### 3. Stabilization Bound (Lemma 2.4) and BDF1 MBP & Energy Stability (Lemma 2.2) -/

/-- General derivative form of the stabilization bound: if `mob` has derivative
`mob'` on `[-1, 1]` and `S₁ ≥ max_{ρ ∈ [-1, 1]} (mob'(ρ) F'(ρ) + mob(ρ) F''(ρ))`, then
automatically `0 ≤ S₁` and `|S₁ * ρ - f(ρ)| ≤ S₁` for all `ρ ∈ [-1, 1]`. -/
theorem abs_stabilizer_sub_allenCahnReaction_le_of_hasDerivWithinAt
    {mob mob' : ℝ → ℝ} {S₁ : ℝ}
    (hmob : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt mob (mob' ρ) (Set.Icc (-1 : ℝ) 1) ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      mob' ρ * doubleWellDeriv ρ + mob ρ * doubleWellSecondDeriv ρ ≤ S₁) :
    0 ≤ S₁ ∧ ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, |S₁ * ρ - allenCahnReaction mob ρ| ≤ S₁ := by
  let g : ℝ → ℝ := fun ρ ↦ S₁ * ρ - mob ρ * doubleWellDeriv ρ
  let g' : ℝ → ℝ := fun ρ ↦ S₁ - (mob' ρ * doubleWellDeriv ρ + mob ρ * doubleWellSecondDeriv ρ)
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
    have hm_cont : ContinuousOn mob (Set.Icc (-1 : ℝ) 1) := fun ρ hρ ↦
      (hmob ρ hρ).continuousWithinAt
    refine (continuousOn_const.mul continuousOn_id).sub ?_
    refine hm_cont.mul (Continuous.continuousOn ?_)
    rw [show doubleWellDeriv = fun x : ℝ ↦ x ^ 3 - x from funext doubleWellDeriv_def]
    fun_prop
  have hg_diff : ∀ ρ ∈ interior (Set.Icc (-1 : ℝ) 1),
      HasDerivWithinAt g (g' ρ) (interior (Set.Icc (-1 : ℝ) 1)) ρ := by
    intro ρ hρ
    have hm_in : HasDerivWithinAt mob (mob' ρ) (interior (Set.Icc (-1 : ℝ) 1)) ρ :=
      (hmob ρ (interior_subset hρ)).mono interior_subset
    have hdw_in : HasDerivWithinAt doubleWellDeriv (doubleWellSecondDeriv ρ)
        (interior (Set.Icc (-1 : ℝ) 1)) ρ :=
      (hasDerivAt_doubleWellDeriv ρ).hasDerivWithinAt
    have h1 : HasDerivWithinAt (fun x ↦ S₁ * x) (S₁ * 1) (interior (Set.Icc (-1 : ℝ) 1)) ρ :=
      (hasDerivWithinAt_id ρ _).const_mul S₁
    convert h1.sub (hm_in.mul hdw_in) using 1
    dsimp only [g']
    ring
  have hg_nonneg : ∀ ρ ∈ interior (Set.Icc (-1 : ℝ) 1), 0 ≤ g' ρ := fun ρ hρ ↦ by
    dsimp only [g']
    linarith [hS₁ ρ (interior_subset hρ)]
  have hmono : MonotoneOn g (Set.Icc (-1 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1 : ℝ) 1) hg_cont hg_diff hg_nonneg
  have hm1_mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hgm1 : g (-1) = -S₁ := by
    simp only [g, doubleWellDeriv_neg_one, mul_zero, sub_zero]; ring
  have hgp1 : g 1 = S₁ := by
    simp only [g, doubleWellDeriv_one, mul_zero, sub_zero, mul_one]
  have hS₁_nn : 0 ≤ S₁ := by
    have hle := hmono hm1_mem hp1_mem (by norm_num : (-1 : ℝ) ≤ 1)
    rw [hgm1, hgp1] at hle
    linarith
  refine ⟨hS₁_nn, fun ρ hρ ↦ ?_⟩
  rw [allenCahnReaction_def]
  have hlow : g (-1) ≤ g ρ := hmono hm1_mem hρ hρ.1
  have hhigh : g ρ ≤ g 1 := hmono hρ hp1_mem hρ.2
  rw [hgm1] at hlow
  rw [hgp1] at hhigh
  exact abs_le.2 ⟨hlow, hhigh⟩

/-- Stabilization bound: for `mob ∈ C^1([-1, 1])` and
`S₁ ≥ max_{ρ ∈ [-1, 1]} (M'(ρ) F'(ρ) + M(ρ) F''(ρ))`, it holds that `0 ≤ S₁` and
`|S₁ * ρ - f(ρ)| ≤ S₁` for all `ρ ∈ [-1, 1]`. -/
theorem abs_stabilizer_sub_allenCahnReaction_le {mob : ℝ → ℝ} {S₁ : ℝ}
    (hmob : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁) :
    0 ≤ S₁ ∧ ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, |S₁ * ρ - allenCahnReaction mob ρ| ≤ S₁ :=
  abs_stabilizer_sub_allenCahnReaction_le_of_hasDerivWithinAt
    (fun ρ hρ ↦ (hmob.differentiableOn one_ne_zero ρ hρ).hasDerivWithinAt) hS₁

/-- Single-step discrete maximum bound principle for BDF1: if `‖Φn‖_∞ ≤ 1`,
`mob ∈ C^1([-1, 1])` is non-negative on `[-1, 1]`, and `M'(ρ) F'(ρ) + M(ρ) F''(ρ) ≤ S₁` on
`[-1, 1]`, then one step of BDF1 with `τ > 0` satisfies `‖Φnext‖_∞ ≤ 1`. -/
theorem bdf1Step_mbp {M : ℕ} {h ε : ℝ} {mob : ℝ → ℝ} {S₁ τ : ℝ}
    (hτ : 0 < τ) (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_nonneg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    {Φn Φnext : Fin M × Fin M → ℝ}
    (hΦn : NumericalAnalysis.gridLinftyNorm Φn ≤ 1)
    (hstep : IsBDF1Step M h ε mob S₁ τ Φn Φnext) :
    NumericalAnalysis.gridLinftyNorm Φnext ≤ 1 := by
  obtain ⟨hS₁_nn, hpara⟩ := abs_stabilizer_sub_allenCahnReaction_le hmob_diff hS₁
  have hΦn_mem : ∀ p, Φn p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φn p).trans hΦn)
  have hmob_n : ∀ p, 0 ≤ mob (Φn p) := fun p ↦ hmob_nonneg (Φn p) (hΦn_mem p)
  let a : ℝ := 1 / τ + S₁
  have ha : 0 < a := add_pos_of_pos_of_nonneg (one_div_pos.2 hτ) hS₁_nn
  let B : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
    weightedNeumannMatrix M h ε (fun p ↦ mob (Φn p))
  have hmat := (isBDF1Step_iff_matrix_eq M h ε mob S₁ hτ.ne' Φn Φnext).1 hstep
  have hcoerc := mmatrix_linfty_coercivity
    (weightedNeumannMatrix_diag_nonpos M h ε hmob_n)
    (weightedNeumannMatrix_diagDom M h ε hmob_n) ha Φnext
  have hrhs : NumericalAnalysis.gridLinftyNorm ((a • (1 : Matrix _ _ ℝ) - B) *ᵥ Φnext) ≤ a := by
    rw [hmat, NumericalAnalysis.gridLinftyNorm_le_iff ha.le]
    intro p
    have hsplit : (1 / τ + S₁) * Φn p - allenCahnReaction mob (Φn p) =
        (1 / τ) * Φn p + (S₁ * Φn p - allenCahnReaction mob (Φn p)) := by ring
    have ht1 : |(1 / τ) * Φn p| ≤ 1 / τ := by
      rw [abs_mul, abs_of_pos (one_div_pos.2 hτ)]
      exact mul_le_of_le_one_right (one_div_pos.2 hτ).le
        ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φn p).trans hΦn)
    have ht2 : |S₁ * Φn p - allenCahnReaction mob (Φn p)| ≤ S₁ :=
      hpara (Φn p) (hΦn_mem p)
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hle : a * NumericalAnalysis.gridLinftyNorm Φnext ≤ a * 1 := by
    simpa [mul_one] using hcoerc.trans hrhs
  exact le_of_mul_le_mul_left hle ha

/-- Trajectory discrete maximum bound principle for BDF1: for any non-uniform
`TimePartition T N`, if `‖Φ 0‖_∞ ≤ 1`, `mob ∈ C^1([-1, 1])` is non-negative, and
`M'(ρ) F'(ρ) + M(ρ) F''(ρ) ≤ S₁` on `[-1, 1]`, then a BDF1 trajectory preserves `‖Φ n‖_∞ ≤ 1` for
all `0 ≤ n ≤ N`. -/
theorem bdf1_mbp {LΩ T ε : ℝ} {M : ℕ} {mob : ℝ → ℝ} {S₁ : ℝ} {N : ℕ}
    (pt : TimePartition T N) (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_nonneg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    {Φ : ℕ → Fin M × Fin M → ℝ}
    (hΦ0 : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1)
    (htraj : IsBDF1Trajectory LΩ T ε M mob S₁ pt Φ) :
    ∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1 := by
  intro n
  induction n with
  | zero => intro _; exact hΦ0
  | succ k ih =>
    intro hk
    have hk_lt : k < N := hk
    exact bdf1Step_mbp (pt.step_pos ⟨k, hk_lt⟩) hmob_diff hmob_nonneg hS₁
      (ih (Nat.le_of_lt hk_lt)) (htraj ⟨k, hk_lt⟩)

/-- Single-step constant-mobility discrete free-energy dissipation for BDF1: when
`M(φ) ≡ 1`, `S₁ ≥ 2`, and `‖Φn‖_∞ ≤ 1`, one BDF1 step with `τ > 0` decreases the discrete free
energy: `E_h(Φnext) ≤ E_h(Φn)`. -/
theorem bdf1Step_energy_decreasing {M : ℕ} {h ε S₁ τ : ℝ} (hτ : 0 < τ) (hS₁ : 2 ≤ S₁)
    {Φn Φnext : Fin M × Fin M → ℝ}
    (hΦn : NumericalAnalysis.gridLinftyNorm Φn ≤ 1)
    (hstep : IsBDF1Step M h ε (fun _ ↦ 1) S₁ τ Φn Φnext) :
    discreteFreeEnergy M h ε Φnext ≤ discreteFreeEnergy M h ε Φn := by
  have hS₁_quad : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        (1 : ℝ) * doubleWellSecondDeriv ρ ≤ S₁ := fun ρ hρ ↦ by
    have hd : derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) ρ = 0 :=
      (hasDerivWithinAt_const ρ (Set.Icc (-1 : ℝ) 1) (1 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ρ hρ)
    rw [hd, zero_mul, zero_add, one_mul, doubleWellSecondDeriv_def]
    nlinarith [hρ.1, hρ.2]
  have hΦnext : NumericalAnalysis.gridLinftyNorm Φnext ≤ 1 :=
    bdf1Step_mbp hτ contDiffOn_const (fun _ _ ↦ zero_le_one) hS₁_quad hΦn hstep
  have hΦn_mem : ∀ p, Φn p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φn p).trans hΦn)
  have hΦnext_mem : ∀ p, Φnext p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φnext p).trans hΦnext)
  let D : Fin M × Fin M → ℝ := Φnext - Φn
  have hinner_eq : NumericalAnalysis.cellInner M h
      (fun p ↦ (Φnext p - Φn p) / τ -
        ε ^ 2 * (1 : ℝ) * NumericalAnalysis.neumannLaplacian2DApply M h Φnext p +
        allenCahnReaction (fun _ ↦ 1) (Φn p) + S₁ * (Φnext p - Φn p)) D = 0 := by
    rw [NumericalAnalysis.cellInner_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ ?_)
    have hp : (Φnext p - Φn p) / τ -
        ε ^ 2 * (1 : ℝ) * NumericalAnalysis.neumannLaplacian2DApply M h Φnext p +
        allenCahnReaction (fun _ ↦ 1) (Φn p) + S₁ * (Φnext p - Φn p) = 0 := by
      simpa only [mul_one] using hstep p
    rw [hp, zero_mul]
  have hsplit : (fun p ↦ (Φnext p - Φn p) / τ -
        ε ^ 2 * (1 : ℝ) * NumericalAnalysis.neumannLaplacian2DApply M h Φnext p +
        allenCahnReaction (fun _ ↦ 1) (Φn p) + S₁ * (Φnext p - Φn p)) =
      (1 / τ + S₁) • D - ε ^ 2 • NumericalAnalysis.neumannLaplacian2DApply M h Φnext +
        fun p ↦ doubleWellDeriv (Φn p) := by
    ext p
    simp only [D, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, allenCahnReaction_def,
      one_mul]
    ring
  rw [hsplit, NumericalAnalysis.cellInner_add_left, NumericalAnalysis.cellInner_sub_left,
    NumericalAnalysis.cellInner_smul_left, NumericalAnalysis.cellInner_smul_left,
    NumericalAnalysis.cellInner_neumannLaplacian2DApply_self_sub_eq M h Φnext Φn] at hinner_eq
  have hpot : h ^ 2 * ∑ p : Fin M × Fin M, (doubleWell (Φnext p) - doubleWell (Φn p)) ≤
      NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (Φn p)) D +
        NumericalAnalysis.cellNormSq M h D := by
    have hterm : ∀ p : Fin M × Fin M, doubleWell (Φnext p) - doubleWell (Φn p) ≤
        doubleWellDeriv (Φn p) * D p + D p ^ 2 := fun p ↦
      doubleWell_sub_le_mul_sub_of_mem_Icc (hΦnext_mem p) (hΦn_mem p)
    have hsum_le : h ^ 2 * ∑ p : Fin M × Fin M, (doubleWell (Φnext p) - doubleWell (Φn p)) ≤
        h ^ 2 * ∑ p : Fin M × Fin M, (doubleWellDeriv (Φn p) * D p + D p ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hterm p) (sq_nonneg h)
    have hrhs_eq :
        h ^ 2 * ∑ p : Fin M × Fin M, (doubleWellDeriv (Φn p) * D p + D p ^ 2) =
          NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (Φn p)) D +
            NumericalAnalysis.cellNormSq M h D := by
      rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellNormSq_apply,
        Finset.sum_add_distrib]
      ring
    linarith
  have hsum_well :
      (∑ p : Fin M × Fin M, doubleWell (Φnext p)) - ∑ p : Fin M × Fin M, doubleWell (Φn p) =
        ∑ p : Fin M × Fin M, (doubleWell (Φnext p) - doubleWell (Φn p)) :=
    (Finset.sum_sub_distrib _ _).symm
  have hnormD : NumericalAnalysis.cellInner M h D D = NumericalAnalysis.cellNormSq M h D := rfl
  have hgrad_sub : 0 ≤ (ε ^ 2 / 2) * NumericalAnalysis.gradNormSq M h (Φnext - Φn) :=
    mul_nonneg (by positivity) (NumericalAnalysis.gradNormSq_nonneg M h (Φnext - Φn))
  have hc1_nn : 0 ≤ (1 / τ + S₁ - 1) * NumericalAnalysis.cellNormSq M h D :=
    mul_nonneg (by have h1 : 0 < 1 / τ := one_div_pos.2 hτ; linarith)
      (NumericalAnalysis.cellNormSq_nonneg M h D)
  rw [hnormD] at hinner_eq
  rw [discreteFreeEnergy_apply, discreteFreeEnergy_apply]
  have hmul_w : h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (Φnext p) -
      h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (Φn p) =
      h ^ 2 * ∑ p : Fin M × Fin M, (doubleWell (Φnext p) - doubleWell (Φn p)) := by
    rw [← mul_sub, hsum_well]
  linarith

/-- Trajectory constant-mobility discrete free-energy dissipation for BDF1: when
`M(φ) ≡ 1`, `S₁ ≥ 2`, and `‖Φ 0‖_∞ ≤ 1`, `E_h(Φ^{n+1}) ≤ E_h(Φ^n)` for all `0 ≤ n < N`. -/
theorem bdf1_energy_decreasing {LΩ T ε S₁ : ℝ} {M N : ℕ} (pt : TimePartition T N)
    (hS₁ : 2 ≤ S₁) {Φ : ℕ → Fin M × Fin M → ℝ}
    (hΦ0 : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1)
    (htraj : IsBDF1Trajectory LΩ T ε M (fun _ ↦ 1) S₁ pt Φ) (n : Fin N) :
    discreteFreeEnergy M (LΩ / (M : ℝ)) ε (Φ (n.1 + 1)) ≤
      discreteFreeEnergy M (LΩ / (M : ℝ)) ε (Φ n.1) := by
  have hS₁_quad : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        (1 : ℝ) * doubleWellSecondDeriv ρ ≤ S₁ := fun ρ hρ ↦ by
    have hd : derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) ρ = 0 :=
      (hasDerivWithinAt_const ρ (Set.Icc (-1 : ℝ) 1) (1 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ρ hρ)
    rw [hd, zero_mul, zero_add, one_mul, doubleWellSecondDeriv_def]
    nlinarith [hρ.1, hρ.2]
  have hΦn := bdf1_mbp pt contDiffOn_const (fun _ _ ↦ zero_le_one) hS₁_quad hΦ0 htraj n.1
    (Nat.le_of_lt n.isLt)
  exact bdf1Step_energy_decreasing (pt.step_pos n) hS₁ hΦn (htraj n)

/-! ### 4. Conditional and Unconditional MBP for the Linear Doubly Stabilized CN Scheme -/

/-- Shared M-matrix MBP core for one step of the linear doubly stabilized CN scheme whenever
the diagonal entry of `Q^{n+1}` satisfies `2 * L * ε^2 / h^2 ≤ 1 / τ - S₁ / 2 + S₂ * τ`. -/
private theorem cnStep_mbp_core {M : ℕ} {h ε : ℝ} {mob : ℝ → ℝ} {S₁ S₂ τ L : ℝ}
    (hτ : 0 < τ) (hS₂ : 0 ≤ S₂)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_nonneg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hdiag_Q : 2 * L * ε ^ 2 / h ^ 2 ≤ 1 / τ - S₁ / 2 + S₂ * τ)
    {Φn Φhalf Φnext : Fin M × Fin M → ℝ}
    (hΦn : NumericalAnalysis.gridLinftyNorm Φn ≤ 1)
    (hstep : IsCNStep M h ε mob S₁ S₂ τ Φn Φhalf Φnext) :
    NumericalAnalysis.gridLinftyNorm Φnext ≤ 1 := by
  obtain ⟨hS₁_nn, hpara⟩ := abs_stabilizer_sub_allenCahnReaction_le hmob_diff hS₁
  have hΦhalf : NumericalAnalysis.gridLinftyNorm Φhalf ≤ 1 :=
    bdf1Step_mbp (half_pos hτ) hmob_diff hmob_nonneg hS₁ hΦn hstep.1
  have hΦn_mem : ∀ p, Φn p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φn p).trans hΦn)
  have hΦhalf_mem : ∀ p, Φhalf p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φhalf p).trans hΦhalf)
  have hw_nonneg : ∀ p, 0 ≤ (1 / 2 : ℝ) * mob (Φhalf p) := fun p ↦
    mul_nonneg (by norm_num) (hmob_nonneg (Φhalf p) (hΦhalf_mem p))
  let a : ℝ := 1 / τ + S₁ / 2 + S₂ * τ
  have ha : 0 < a := by positivity
  let w : Fin M × Fin M → ℝ := fun p ↦ (1 / 2 : ℝ) * mob (Φhalf p)
  let B : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ := weightedNeumannMatrix M h ε w
  let qdiag : ℝ := 1 / τ - S₁ / 2 + S₂ * τ
  let Q : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
    qdiag • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) + B
  have hmat := (isCNStep_second_iff_matrix_eq M h ε mob S₁ S₂ hτ.ne' Φn Φhalf Φnext).1 hstep.2
  have hcoerc := mmatrix_linfty_coercivity
    (weightedNeumannMatrix_diag_nonpos M h ε hw_nonneg)
    (weightedNeumannMatrix_diagDom M h ε hw_nonneg) ha Φnext
  have hQ_nonneg : ∀ p q : Fin M × Fin M, 0 ≤ Q p q := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Q, B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_true,
        smul_eq_mul, mul_one, weightedNeumannMatrix_apply, w]
      have hdiag_ge := NumericalAnalysis.neumannLaplacian2DMatrix_diag_ge M h p
      have hmob_le : mob (Φhalf p) ≤ L := hL (Φhalf p) (hΦhalf_mem p)
      have hmob_nn : 0 ≤ mob (Φhalf p) := hmob_nonneg (Φhalf p) (hΦhalf_mem p)
      have hB_ge : -(2 * L * ε ^ 2 / h ^ 2) ≤
          ε ^ 2 * ((1 / 2 : ℝ) * mob (Φhalf p)) *
            NumericalAnalysis.neumannLaplacian2DMatrix M h p p := by
        calc -(2 * L * ε ^ 2 / h ^ 2)
            = (ε ^ 2 / 2) * L * (-4 / h ^ 2) := by ring
          _ ≤ (ε ^ 2 / 2) * L * NumericalAnalysis.neumannLaplacian2DMatrix M h p p := by
              have hL_nn : 0 ≤ L := le_trans hmob_nn hmob_le
              exact mul_le_mul_of_nonneg_left hdiag_ge (by positivity)
          _ ≤ (ε ^ 2 / 2) * mob (Φhalf p) * NumericalAnalysis.neumannLaplacian2DMatrix M h p p := by
              have hdp : NumericalAnalysis.neumannLaplacian2DMatrix M h p p ≤ 0 :=
                NumericalAnalysis.neumannLaplacian2DMatrix_diag_nonpos M h p
              have h1 : (ε ^ 2 / 2) * mob (Φhalf p) ≤ (ε ^ 2 / 2) * L :=
                mul_le_mul_of_nonneg_left hmob_le (by positivity)
              nlinarith
          _ = ε ^ 2 * ((1 / 2 : ℝ) * mob (Φhalf p)) *
                NumericalAnalysis.neumannLaplacian2DMatrix M h p p := by ring
      dsimp only [qdiag]
      linarith
    · simp only [Q, B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hpq, ite_false,
        smul_eq_mul, mul_zero, zero_add, weightedNeumannMatrix_apply, w]
      exact mul_nonneg (mul_nonneg (sq_nonneg ε) (hw_nonneg p))
        (NumericalAnalysis.neumannLaplacian2DMatrix_offDiag_nonneg M h hpq)
  have hQ_rowsum : ∀ p : Fin M × Fin M, ∑ q : Fin M × Fin M, Q p q = qdiag := by
    intro p
    have hB_row : ∑ q : Fin M × Fin M, B p q = 0 := by
      have h1 : (∑ q : Fin M × Fin M, B p q) = (B *ᵥ fun _ ↦ 1) p := by
        simp [Matrix.mulVec, dotProduct]
      rw [h1, weightedNeumannMatrix_mulVec_eq,
        NumericalAnalysis.neumannLaplacian2DApply_const, Pi.zero_apply, mul_zero]
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, hB_row, add_zero]
  have hQ_norm : ∀ p : Fin M × Fin M, |(Q *ᵥ Φn) p| ≤ qdiag := by
    intro p
    rw [Matrix.mulVec, dotProduct]
    calc |∑ q : Fin M × Fin M, Q p q * Φn q|
        ≤ ∑ q : Fin M × Fin M, |Q p q * Φn q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q : Fin M × Fin M, Q p q * |Φn q| := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hQ_nonneg p q)]
      _ ≤ ∑ q : Fin M × Fin M, Q p q * 1 :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
            ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φn q).trans hΦn) (hQ_nonneg p q)
      _ = qdiag := by simp [hQ_rowsum p]
  have hrhs : NumericalAnalysis.gridLinftyNorm ((a • (1 : Matrix _ _ ℝ) - B) *ᵥ Φnext) ≤ a := by
    rw [hmat, NumericalAnalysis.gridLinftyNorm_le_iff ha.le]
    intro p
    change |(Q *ᵥ Φn) p + S₁ * Φhalf p - allenCahnReaction mob (Φhalf p)| ≤ a
    have hsplit : (Q *ᵥ Φn) p + S₁ * Φhalf p - allenCahnReaction mob (Φhalf p) =
        (Q *ᵥ Φn) p + (S₁ * Φhalf p - allenCahnReaction mob (Φhalf p)) := by ring
    rw [hsplit]
    have hp1 := hQ_norm p
    have hp2 := hpara (Φhalf p) (hΦhalf_mem p)
    have ha_eq : qdiag + S₁ = a := by dsimp only [qdiag, a]; ring
    linarith [abs_add_le ((Q *ᵥ Φn) p) (S₁ * Φhalf p - allenCahnReaction mob (Φhalf p))]
  have hle : a * NumericalAnalysis.gridLinftyNorm Φnext ≤ a * 1 := by
    simpa [mul_one] using hcoerc.trans hrhs
  exact le_of_mul_le_mul_left hle ha

/-- Single-step conditional discrete maximum bound principle for the CN scheme:
when `S₂ = 0`, if `‖Φn‖_∞ ≤ 1`, `M ∈ C^1([-1, 1])` with `0 ≤ M(ρ) ≤ L` on `[-1, 1]`,
`M'(ρ) F'(ρ) + M(ρ) F''(ρ) ≤ S₁` on `[-1, 1]`, and `τ ≤ 2 / (S₁ + 4 * L * ε^2 / h^2)`, then
`‖Φnext‖_∞ ≤ 1`. -/
theorem cnStep_mbp_conditional {LΩ ε : ℝ} {M : ℕ} {mob : ℝ → ℝ} {S₁ τ L : ℝ}
    (hLΩ : 0 < LΩ) (hM : 0 < M) (hτ : 0 < τ)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_nonneg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hτ_cond : τ ≤ 2 / (S₁ + 4 * L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2))
    {Φn Φhalf Φnext : Fin M × Fin M → ℝ}
    (hΦn : NumericalAnalysis.gridLinftyNorm Φn ≤ 1)
    (hstep : IsCNStep M (LΩ / (M : ℝ)) ε mob S₁ 0 τ Φn Φhalf Φnext) :
    NumericalAnalysis.gridLinftyNorm Φnext ≤ 1 := by
  let h : ℝ := LΩ / (M : ℝ)
  have hh : 0 < h := div_pos hLΩ (Nat.cast_pos.2 hM)
  have hS₁_nn : 0 ≤ S₁ := (abs_stabilizer_sub_allenCahnReaction_le hmob_diff hS₁).1
  have hL_nn : 0 ≤ L := le_trans (hmob_nonneg 0 ⟨by norm_num, by norm_num⟩)
    (hL 0 ⟨by norm_num, by norm_num⟩)
  have hdenom_pos : 0 < S₁ + 4 * L * ε ^ 2 / h ^ 2 := by
    have h1 : 0 < 1 / τ := one_div_pos.2 hτ
    have h2 : 0 ≤ S₁ + 4 * L * ε ^ 2 / h ^ 2 := by positivity
    by_contra! hle
    have hzero : S₁ + 4 * L * ε ^ 2 / h ^ 2 = 0 := le_antisymm hle h2
    rw [hzero, div_zero] at hτ_cond
    linarith
  have hmul : τ * (S₁ + 4 * L * ε ^ 2 / h ^ 2) ≤ 2 := (le_div_iff₀ hdenom_pos).1 hτ_cond
  have hdiag_Q : 2 * L * ε ^ 2 / h ^ 2 ≤ 1 / τ - S₁ / 2 + 0 * τ := by
    rw [zero_mul, add_zero, le_sub_iff_add_le, le_div_iff₀ hτ]
    linarith [show (2 * L * ε ^ 2 / h ^ 2 + S₁ / 2) * τ =
      τ * (S₁ + 4 * L * ε ^ 2 / h ^ 2) / 2 by ring]
  exact cnStep_mbp_core hτ le_rfl hmob_diff hmob_nonneg hS₁ hL hdiag_Q hΦn hstep

/-- Single-step unconditional discrete maximum bound principle for the CN scheme:
if `‖Φn‖_∞ ≤ 1`, `M ∈ C^1([-1, 1])` with `0 ≤ M(ρ) ≤ L` on `[-1, 1]`,
`M'(ρ) F'(ρ) + M(ρ) F''(ρ) ≤ S₁` on `[-1, 1]`, and `(S₁ / 4 + L * ε^2 / h^2)^2 ≤ S₂`, then for
every `τ > 0`, `‖Φnext‖_∞ ≤ 1`. -/
theorem cnStep_mbp_unconditional {LΩ ε : ℝ} {M : ℕ} {mob : ℝ → ℝ} {S₁ S₂ τ L : ℝ}
    (hLΩ : 0 < LΩ) (hM : 0 < M) (hτ : 0 < τ)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_nonneg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₂_cond : (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂)
    {Φn Φhalf Φnext : Fin M × Fin M → ℝ}
    (hΦn : NumericalAnalysis.gridLinftyNorm Φn ≤ 1)
    (hstep : IsCNStep M (LΩ / (M : ℝ)) ε mob S₁ S₂ τ Φn Φhalf Φnext) :
    NumericalAnalysis.gridLinftyNorm Φnext ≤ 1 := by
  let h : ℝ := LΩ / (M : ℝ)
  have hh : 0 < h := div_pos hLΩ (Nat.cast_pos.2 hM)
  have hS₁_nn : 0 ≤ S₁ := (abs_stabilizer_sub_allenCahnReaction_le hmob_diff hS₁).1
  have hL_nn : 0 ≤ L := le_trans (hmob_nonneg 0 ⟨by norm_num, by norm_num⟩)
    (hL 0 ⟨by norm_num, by norm_num⟩)
  have hS₂_nn : 0 ≤ S₂ := le_trans (sq_nonneg _) hS₂_cond
  set c : ℝ := S₁ / 2 + 2 * L * ε ^ 2 / h ^ 2
  have hc_nn : 0 ≤ c := by positivity
  have h4S₂ : c ^ 2 ≤ 4 * S₂ := by
    have hsq : c ^ 2 = 4 * (S₁ / 4 + L * ε ^ 2 / h ^ 2) ^ 2 := by dsimp only [c]; ring
    linarith
  have hamgm : c ^ 2 ≤ (1 / τ + S₂ * τ) ^ 2 := by
    have hprod : (1 / τ) * (S₂ * τ) = S₂ := by field_simp
    have hdiff : (1 / τ + S₂ * τ) ^ 2 - 4 * S₂ = (1 / τ - S₂ * τ) ^ 2 := by
      calc (1 / τ + S₂ * τ) ^ 2 - 4 * S₂
          = (1 / τ + S₂ * τ) ^ 2 - 4 * ((1 / τ) * (S₂ * τ)) := by rw [hprod]
        _ = (1 / τ - S₂ * τ) ^ 2 := by ring
    linarith [sq_nonneg (1 / τ - S₂ * τ)]
  have hsum_pos : 0 ≤ 1 / τ + S₂ * τ := by positivity
  have hle_sum : c ≤ 1 / τ + S₂ * τ := (abs_le_of_sq_le_sq' hamgm hsum_pos).2
  have hdiag_Q : 2 * L * ε ^ 2 / h ^ 2 ≤ 1 / τ - S₁ / 2 + S₂ * τ := by
    dsimp only [c] at hle_sum; linarith
  exact cnStep_mbp_core hτ hS₂_nn hmob_diff hmob_nonneg hS₁ hL hdiag_Q hΦn hstep

/-- Full-trajectory conditional discrete maximum bound principle for the CN scheme: under `S₂ = 0`
and `pt.step n ≤ 2 / (S₁ + 4 * L * ε^2 / h^2)` for all `n : Fin N`, the CN scheme preserves
`‖Φ n‖_∞ ≤ 1` for all `0 ≤ n ≤ N` and `‖Φhalf n‖_∞ ≤ 1` for all `n : Fin N`. -/
theorem cn_mbp_conditional {LΩ T ε : ℝ} {M : ℕ} {mob : ℝ → ℝ} {S₁ L : ℝ} {N : ℕ}
    (pt : TimePartition T N) (hLΩ : 0 < LΩ) (hM : 0 < M)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_nonneg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hτ_cond : ∀ n : Fin N, pt.step n ≤ 2 / (S₁ + 4 * L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2))
    {Φ Φhalf : ℕ → Fin M × Fin M → ℝ}
    (hΦ0 : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1)
    (htraj : IsCNTrajectory LΩ T ε M mob S₁ 0 pt Φ Φhalf) :
    (∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1) ∧
      (∀ n : Fin N, NumericalAnalysis.gridLinftyNorm (Φhalf n) ≤ 1) := by
  have hΦ : ∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1 := by
    intro n
    induction n with
    | zero => intro _; exact hΦ0
    | succ k ih =>
      intro hk
      have hk_lt : k < N := hk
      exact cnStep_mbp_conditional hLΩ hM (pt.step_pos ⟨k, hk_lt⟩) hmob_diff hmob_nonneg
        hS₁ hL (hτ_cond ⟨k, hk_lt⟩) (ih (Nat.le_of_lt hk_lt)) (htraj ⟨k, hk_lt⟩)
  refine ⟨hΦ, fun n ↦ ?_⟩
  exact bdf1Step_mbp (half_pos (pt.step_pos n)) hmob_diff hmob_nonneg hS₁
    (hΦ n.1 (Nat.le_of_lt n.isLt)) (htraj n).1

/-- Full-trajectory unconditional discrete maximum bound principle for the CN scheme: when
`M'(ρ) F'(ρ) + M(ρ) F''(ρ) ≤ S₁` on `[-1, 1]` and `S₂ ≥ (S₁ / 4 + L * ε^2 / h^2)^2`, the CN scheme
unconditionally preserves `‖Φ n‖_∞ ≤ 1` for all `0 ≤ n ≤ N` and `‖Φhalf n‖_∞ ≤ 1` for all
`n : Fin N` on any non-uniform temporal mesh `pt : TimePartition T N`. -/
theorem cn_mbp_unconditional {LΩ T ε : ℝ} {M : ℕ} {mob : ℝ → ℝ} {S₁ S₂ L : ℝ} {N : ℕ}
    (pt : TimePartition T N) (hLΩ : 0 < LΩ) (hM : 0 < M)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_nonneg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₂_cond : (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂)
    {Φ Φhalf : ℕ → Fin M × Fin M → ℝ}
    (hΦ0 : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1)
    (htraj : IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf) :
    (∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1) ∧
      (∀ n : Fin N, NumericalAnalysis.gridLinftyNorm (Φhalf n) ≤ 1) := by
  have hΦ : ∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1 := by
    intro n
    induction n with
    | zero => intro _; exact hΦ0
    | succ k ih =>
      intro hk
      have hk_lt : k < N := hk
      exact cnStep_mbp_unconditional hLΩ hM (pt.step_pos ⟨k, hk_lt⟩) hmob_diff hmob_nonneg
        hS₁ hL hS₂_cond (ih (Nat.le_of_lt hk_lt)) (htraj ⟨k, hk_lt⟩)
  refine ⟨hΦ, fun n ↦ ?_⟩
  exact bdf1Step_mbp (half_pos (pt.step_pos n)) hmob_diff hmob_nonneg hS₁
    (hΦ n.1 (Nat.le_of_lt n.isLt)) (htraj n).1

/-! ### 5. Trajectory Existence for Non-Negative and Bounded Mobilities -/

/-- Existence of a complete CN trajectory `(Φ, Φhalf)` starting from any `Φ₀` whenever `0 ≤ mob`
on all of `ℝ`, `0 ≤ S₁`, and `0 ≤ S₂`. -/
theorem exists_cnTrajectory_of_nonneg {LΩ T ε : ℝ} {M : ℕ} {mob : ℝ → ℝ} {S₁ S₂ : ℝ} {N : ℕ}
    (pt : TimePartition T N) (hmob : ∀ ρ : ℝ, 0 ≤ mob ρ) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (Φ₀ : Fin M × Fin M → ℝ) :
    ∃ Φ Φhalf : ℕ → Fin M × Fin M → ℝ,
      Φ 0 = Φ₀ ∧ IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf := by
  let h : ℝ := LΩ / (M : ℝ)
  let stepPair : ℕ → (Fin M × Fin M → ℝ) →
      (Fin M × Fin M → ℝ) × (Fin M × Fin M → ℝ) := fun n U ↦
    if hn : n < N then
      Classical.choose (existsUnique_cnStep_of_nonneg M h ε mob S₁ S₂
        (pt.step_pos ⟨n, hn⟩) hS₁ hS₂ U hmob)
    else (U, U)
  let Φ : ℕ → Fin M × Fin M → ℝ := fun k ↦
    Nat.rec Φ₀ (fun m prev ↦ (stepPair m prev).2) k
  let Φhalf : ℕ → Fin M × Fin M → ℝ := fun k ↦ (stepPair k (Φ k)).1
  refine ⟨Φ, Φhalf, rfl, fun n ↦ ?_⟩
  have hspec := (Classical.choose_spec (existsUnique_cnStep_of_nonneg M h ε mob S₁ S₂
    (pt.step_pos n) hS₁ hS₂ (Φ n.1) hmob)).1
  have hp1 : Φhalf n.1 = (Classical.choose (existsUnique_cnStep_of_nonneg M h ε mob S₁ S₂
      (pt.step_pos n) hS₁ hS₂ (Φ n.1) hmob)).1 :=
    congrArg Prod.fst (dite_eq_left n.isLt)
  have hp2 : Φ (n.1 + 1) = (Classical.choose (existsUnique_cnStep_of_nonneg M h ε mob S₁ S₂
      (pt.step_pos n) hS₁ hS₂ (Φ n.1) hmob)).2 :=
    congrArg Prod.snd (dite_eq_left n.isLt)
  rw [hp1, hp2]
  exact hspec

/-- Existence of a complete MBP-preserving CN trajectory `(Φ, Φhalf)` starting from any `Φ₀` with
`‖Φ₀‖_∞ ≤ 1` when `mob ∈ C^1([-1, 1])` is non-negative on `[-1, 1]` (possibly negative outside
`[-1, 1]`, e.g., `M(ρ) = 1 - ρ^2`) under `M'(ρ) F'(ρ) + M(ρ) F''(ρ) ≤ S₁` and
`(S₁ / 4 + L * ε^2 / h^2)^2 ≤ S₂`. -/
theorem exists_cnTrajectory_unconditional {LΩ T ε : ℝ} {M : ℕ} {mob : ℝ → ℝ}
    {S₁ S₂ L : ℝ} {N : ℕ}
    (pt : TimePartition T N) (hLΩ : 0 < LΩ) (hM : 0 < M)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_nonneg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hS₂_cond : (S₁ / 4 + L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂)
    (Φ₀ : Fin M × Fin M → ℝ) (hΦ0 : NumericalAnalysis.gridLinftyNorm Φ₀ ≤ 1) :
    ∃ Φ Φhalf : ℕ → Fin M × Fin M → ℝ,
      Φ 0 = Φ₀ ∧ IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf ∧
        (∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1) ∧
        (∀ n : Fin N, NumericalAnalysis.gridLinftyNorm (Φhalf n) ≤ 1) := by
  let mobExt : ℝ → ℝ := fun ρ ↦ max 0 (mob (max (-1) (min 1 ρ)))
  have hmobExt_nonneg : ∀ ρ : ℝ, 0 ≤ mobExt ρ := fun ρ ↦ le_max_left 0 _
  have hmobExt_eq : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mobExt ρ = mob ρ := fun ρ hρ ↦ by
    dsimp only [mobExt]
    rw [min_eq_right hρ.2, max_eq_right hρ.1, max_eq_right (hmob_nonneg ρ hρ)]
  have hS₁_nn : 0 ≤ S₁ := (abs_stabilizer_sub_allenCahnReaction_le hmob_diff hS₁).1
  have hS₂_nn : 0 ≤ S₂ := le_trans (sq_nonneg _) hS₂_cond
  obtain ⟨Φ, Φhalf, hinit, htraj_ext⟩ :=
    exists_cnTrajectory_of_nonneg (LΩ := LΩ) (T := T) (ε := ε) (M := M)
      pt hmobExt_nonneg hS₁_nn hS₂_nn Φ₀
  have hstep_ext_eq : ∀ {τ : ℝ} {U V W : Fin M × Fin M → ℝ},
      NumericalAnalysis.gridLinftyNorm U ≤ 1 → NumericalAnalysis.gridLinftyNorm V ≤ 1 →
      IsCNStep M (LΩ / (M : ℝ)) ε mobExt S₁ S₂ τ U V W →
      IsCNStep M (LΩ / (M : ℝ)) ε mob S₁ S₂ τ U V W := by
    intro τ U V W hU hV ⟨h1, h2⟩
    have hU_mem : ∀ p, U p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
      abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm U p).trans hU)
    have hV_mem : ∀ p, V p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
      abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm V p).trans hV)
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have hp := h1 p
      rw [allenCahnReaction_def, hmobExt_eq (U p) (hU_mem p)] at hp
      rw [allenCahnReaction_def]
      exact hp
    · have hp := h2 p
      rw [allenCahnReaction_def, hmobExt_eq (V p) (hV_mem p)] at hp
      rw [allenCahnReaction_def]
      exact hp
  have hΦ_bound : ∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1 := by
    intro n
    induction n with
    | zero => intro _; rw [hinit]; exact hΦ0
    | succ k ih =>
      intro hk
      have hk_lt : k < N := hk
      have hprev : NumericalAnalysis.gridLinftyNorm (Φ k) ≤ 1 := ih (Nat.le_of_lt hk_lt)
      have hprev_mem : ∀ p, Φ k p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
        abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm (Φ k) p).trans hprev)
      have hhalf_bdf1 : IsBDF1Step M (LΩ / (M : ℝ)) ε mob S₁ (pt.step ⟨k, hk_lt⟩ / 2)
          (Φ k) (Φhalf k) := fun p ↦ by
        have hp := (htraj_ext ⟨k, hk_lt⟩).1 p
        rw [allenCahnReaction_def, hmobExt_eq (Φ k p) (hprev_mem p)] at hp
        rw [allenCahnReaction_def]
        exact hp
      have hhalf_bd : NumericalAnalysis.gridLinftyNorm (Φhalf k) ≤ 1 :=
        bdf1Step_mbp (half_pos (pt.step_pos ⟨k, hk_lt⟩)) hmob_diff hmob_nonneg hS₁
          hprev hhalf_bdf1
      exact cnStep_mbp_unconditional hLΩ hM (pt.step_pos ⟨k, hk_lt⟩) hmob_diff hmob_nonneg
        hS₁ hL hS₂_cond hprev (hstep_ext_eq hprev hhalf_bd (htraj_ext ⟨k, hk_lt⟩))
  have htraj : IsCNTrajectory LΩ T ε M mob S₁ S₂ pt Φ Φhalf := fun n ↦ by
    have hprev := hΦ_bound n.1 (Nat.le_of_lt n.isLt)
    have hprev_mem : ∀ p, Φ n.1 p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
      abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm (Φ n.1) p).trans hprev)
    have hhalf_bdf1 : IsBDF1Step M (LΩ / (M : ℝ)) ε mob S₁ (pt.step n / 2)
        (Φ n.1) (Φhalf n.1) := fun p ↦ by
      have hp := (htraj_ext n).1 p
      rw [allenCahnReaction_def, hmobExt_eq (Φ n.1 p) (hprev_mem p)] at hp
      rw [allenCahnReaction_def]
      exact hp
    have hhalf_bd := bdf1Step_mbp (half_pos (pt.step_pos n)) hmob_diff hmob_nonneg hS₁
      hprev hhalf_bdf1
    exact hstep_ext_eq hprev hhalf_bd (htraj_ext n)
  obtain ⟨_, hhalf_bound⟩ := cn_mbp_unconditional pt hLΩ hM hmob_diff hmob_nonneg hS₁ hL
    hS₂_cond (by rw [hinit]; exact hΦ0) htraj
  exact ⟨Φ, Φhalf, hinit, htraj, hΦ_bound, hhalf_bound⟩

/-- Existence of a complete conditional MBP-preserving CN trajectory `(Φ, Φhalf)` starting from
any `Φ₀` with `‖Φ₀‖_∞ ≤ 1` when `mob ∈ C^1([-1, 1])` is non-negative on `[-1, 1]`, `S₂ = 0`,
`M'(ρ) F'(ρ) + M(ρ) F''(ρ) ≤ S₁` on `[-1, 1]`, and `pt.step n ≤ 2 / (S₁ + 4 * L * ε^2 / h^2)`. -/
theorem exists_cnTrajectory_conditional {LΩ T ε : ℝ} {M : ℕ} {mob : ℝ → ℝ}
    {S₁ L : ℝ} {N : ℕ}
    (pt : TimePartition T N) (hLΩ : 0 < LΩ) (hM : 0 < M)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1 : ℝ) 1))
    (hmob_nonneg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob ρ)
    (hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob ρ * doubleWellSecondDeriv ρ ≤ S₁)
    (hL : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob ρ ≤ L)
    (hτ_cond : ∀ n : Fin N, pt.step n ≤ 2 / (S₁ + 4 * L * ε ^ 2 / (LΩ / (M : ℝ)) ^ 2))
    (Φ₀ : Fin M × Fin M → ℝ) (hΦ0 : NumericalAnalysis.gridLinftyNorm Φ₀ ≤ 1) :
    ∃ Φ Φhalf : ℕ → Fin M × Fin M → ℝ,
      Φ 0 = Φ₀ ∧ IsCNTrajectory LΩ T ε M mob S₁ 0 pt Φ Φhalf ∧
        (∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1) ∧
        (∀ n : Fin N, NumericalAnalysis.gridLinftyNorm (Φhalf n) ≤ 1) := by
  let mobExt : ℝ → ℝ := fun ρ ↦ max 0 (mob (max (-1) (min 1 ρ)))
  have hmobExt_nonneg : ∀ ρ : ℝ, 0 ≤ mobExt ρ := fun ρ ↦ le_max_left 0 _
  have hmobExt_eq : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mobExt ρ = mob ρ := fun ρ hρ ↦ by
    dsimp only [mobExt]
    rw [min_eq_right hρ.2, max_eq_right hρ.1, max_eq_right (hmob_nonneg ρ hρ)]
  have hS₁_nn : 0 ≤ S₁ := (abs_stabilizer_sub_allenCahnReaction_le hmob_diff hS₁).1
  obtain ⟨Φ, Φhalf, hinit, htraj_ext⟩ :=
    exists_cnTrajectory_of_nonneg (LΩ := LΩ) (T := T) (ε := ε) (M := M)
      pt hmobExt_nonneg hS₁_nn le_rfl Φ₀
  have hstep_ext_eq : ∀ {τ : ℝ} {U V W : Fin M × Fin M → ℝ},
      NumericalAnalysis.gridLinftyNorm U ≤ 1 → NumericalAnalysis.gridLinftyNorm V ≤ 1 →
      IsCNStep M (LΩ / (M : ℝ)) ε mobExt S₁ 0 τ U V W →
      IsCNStep M (LΩ / (M : ℝ)) ε mob S₁ 0 τ U V W := by
    intro τ U V W hU hV ⟨h1, h2⟩
    have hU_mem : ∀ p, U p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
      abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm U p).trans hU)
    have hV_mem : ∀ p, V p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
      abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm V p).trans hV)
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have hp := h1 p
      rw [allenCahnReaction_def, hmobExt_eq (U p) (hU_mem p)] at hp
      rw [allenCahnReaction_def]
      exact hp
    · have hp := h2 p
      rw [allenCahnReaction_def, hmobExt_eq (V p) (hV_mem p)] at hp
      rw [allenCahnReaction_def]
      exact hp
  have hΦ_bound : ∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1 := by
    intro n
    induction n with
    | zero => intro _; rw [hinit]; exact hΦ0
    | succ k ih =>
      intro hk
      have hk_lt : k < N := hk
      have hprev : NumericalAnalysis.gridLinftyNorm (Φ k) ≤ 1 := ih (Nat.le_of_lt hk_lt)
      have hprev_mem : ∀ p, Φ k p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
        abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm (Φ k) p).trans hprev)
      have hhalf_bdf1 : IsBDF1Step M (LΩ / (M : ℝ)) ε mob S₁ (pt.step ⟨k, hk_lt⟩ / 2)
          (Φ k) (Φhalf k) := fun p ↦ by
        have hp := (htraj_ext ⟨k, hk_lt⟩).1 p
        rw [allenCahnReaction_def, hmobExt_eq (Φ k p) (hprev_mem p)] at hp
        rw [allenCahnReaction_def]
        exact hp
      have hhalf_bd : NumericalAnalysis.gridLinftyNorm (Φhalf k) ≤ 1 :=
        bdf1Step_mbp (half_pos (pt.step_pos ⟨k, hk_lt⟩)) hmob_diff hmob_nonneg hS₁
          hprev hhalf_bdf1
      exact cnStep_mbp_conditional hLΩ hM (pt.step_pos ⟨k, hk_lt⟩) hmob_diff hmob_nonneg
        hS₁ hL (hτ_cond ⟨k, hk_lt⟩) hprev (hstep_ext_eq hprev hhalf_bd (htraj_ext ⟨k, hk_lt⟩))
  have htraj : IsCNTrajectory LΩ T ε M mob S₁ 0 pt Φ Φhalf := fun n ↦ by
    have hprev := hΦ_bound n.1 (Nat.le_of_lt n.isLt)
    have hprev_mem : ∀ p, Φ n.1 p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
      abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm (Φ n.1) p).trans hprev)
    have hhalf_bdf1 : IsBDF1Step M (LΩ / (M : ℝ)) ε mob S₁ (pt.step n / 2)
        (Φ n.1) (Φhalf n.1) := fun p ↦ by
      have hp := (htraj_ext n).1 p
      rw [allenCahnReaction_def, hmobExt_eq (Φ n.1 p) (hprev_mem p)] at hp
      rw [allenCahnReaction_def]
      exact hp
    have hhalf_bd := bdf1Step_mbp (half_pos (pt.step_pos n)) hmob_diff hmob_nonneg hS₁
      hprev hhalf_bdf1
    exact hstep_ext_eq hprev hhalf_bd (htraj_ext n)
  obtain ⟨_, hhalf_bound⟩ := cn_mbp_conditional pt hLΩ hM hmob_diff hmob_nonneg hS₁ hL
    hτ_cond (by rw [hinit]; exact hΦ0) htraj
  exact ⟨Φ, Φhalf, hinit, htraj, hΦ_bound, hhalf_bound⟩

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witnesses for the stabilization bound and discrete MBP on a `2 × 2` staggered grid
over a strictly non-uniform 3-step partition (`steps = 1/6, 1/3, 1/2`):
1. Constant mobility `M(ρ) = 1` with `S₁ = 2`, `S₂ = 9/4`, and non-constant initial field
   `Φ₀(i, j) = if i = 0 then 1/2 else -1/2`: positive discrete free energy, exact CN trajectory
   existence, and unconditional `‖Φ n‖_∞ ≤ 1`.
2. Degenerate mobility `M(ρ) = 1 - ρ^2` with `L = 1`, `S₁ = 4/5`, `S₂ = 36/25`: exact
   satisfaction of `-5 ρ^4 + 6 ρ^2 - 1 ≤ 4/5`, exact CN trajectory existence, and unconditional
   `‖Φ n‖_∞ ≤ 1`. -/
theorem mbp_constant_and_degenerate_witnesses :
    let ptNonunif : TimePartition 1 3 :=
      { nodes := ![0, 1 / 6, 1 / 2, 1], zero_eq := by norm_num, last_eq := by norm_num,
        strictMono := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num }
    let Φ₀ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1.1 = 0 then 1 / 2 else -1 / 2
    let mob₁ : ℝ → ℝ := fun _ ↦ 1
    let mob₂ : ℝ → ℝ := fun ρ ↦ 1 - ρ ^ 2
    NumericalAnalysis.gridLinftyNorm Φ₀ = 1 / 2 ∧
      0 < discreteFreeEnergy 2 (1 / 2) (1 / 2) Φ₀ ∧
      (∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
        derivWithin mob₂ (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
          mob₂ ρ * doubleWellSecondDeriv ρ ≤ 4 / 5) ∧
      (∃ Φ₁ Φhalf₁ : ℕ → Fin 2 × Fin 2 → ℝ,
        Φ₁ 0 = Φ₀ ∧ IsCNTrajectory 1 1 (1 / 2) 2 mob₁ 2 (9 / 4) ptNonunif Φ₁ Φhalf₁ ∧
          (∀ n ≤ 3, NumericalAnalysis.gridLinftyNorm (Φ₁ n) ≤ 1)) ∧
      (∃ Φ₂ Φhalf₂ : ℕ → Fin 2 × Fin 2 → ℝ,
        Φ₂ 0 = Φ₀ ∧
          IsCNTrajectory 1 1 (1 / 2) 2 mob₂ (4 / 5) (36 / 25) ptNonunif Φ₂ Φhalf₂ ∧
          (∀ n ≤ 3, NumericalAnalysis.gridLinftyNorm (Φ₂ n) ≤ 1)) := by
  intro ptNonunif Φ₀ mob₁ mob₂
  have hnorm0 : NumericalAnalysis.gridLinftyNorm Φ₀ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [NumericalAnalysis.gridLinftyNorm_le_iff (by norm_num)]
      intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [Φ₀] <;> norm_num
    · have h0 := NumericalAnalysis.abs_apply_le_gridLinftyNorm Φ₀ (0, 0)
      simpa [Φ₀] using h0
  have hE0 : 0 < discreteFreeEnergy 2 (1 / 2) (1 / 2) Φ₀ := by
    rw [discreteFreeEnergy_apply]
    have hg := NumericalAnalysis.gradNormSq_nonneg 2 (1 / 2) Φ₀
    have hw : (0 : ℝ) < (1 / 2) ^ 2 * ∑ p : Fin 2 × Fin 2, doubleWell (Φ₀ p) := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, doubleWell_def, Φ₀]
      norm_num
    nlinarith
  have hmob₂_cd : ContDiffOn ℝ 1 mob₂ (Set.Icc (-1 : ℝ) 1) := by
    dsimp only [mob₂]; fun_prop
  have hmob₂_nn : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ mob₂ ρ := fun ρ hρ ↦ by
    dsimp only [mob₂]; nlinarith [hρ.1, hρ.2]
  have hmob₂_le : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, mob₂ ρ ≤ (1 : ℝ) := fun ρ _ ↦ by
    dsimp only [mob₂]; linarith [sq_nonneg ρ]
  have hS₁_deg : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob₂ (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob₂ ρ * doubleWellSecondDeriv ρ ≤ 4 / 5 := by
    intro ρ hρ
    have hder : HasDerivWithinAt mob₂ (-2 * ρ) (Set.Icc (-1 : ℝ) 1) ρ := by
      have hd : HasDerivAt mob₂ (-2 * ρ) ρ := by
        dsimp only [mob₂]
        convert (hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_pow 2 ρ) using 1
        simp
      exact hd.hasDerivWithinAt
    rw [hder.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ρ hρ)]
    dsimp only [mob₂]
    rw [doubleWellDeriv_def, doubleWellSecondDeriv_def]
    linarith [sq_nonneg (ρ ^ 2 - 3 / 5),
      show (-2 * ρ) * (ρ ^ 3 - ρ) + (1 - ρ ^ 2) * (3 * ρ ^ 2 - 1) =
        4 / 5 - 5 * (ρ ^ 2 - 3 / 5) ^ 2 by ring]
  have hmob₁_cd : ContDiffOn ℝ 1 mob₁ (Set.Icc (-1 : ℝ) 1) := contDiffOn_const
  have hS₁_const : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin mob₁ (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        mob₁ ρ * doubleWellSecondDeriv ρ ≤ (2 : ℝ) := by
    intro ρ hρ
    have hd : derivWithin mob₁ (Set.Icc (-1 : ℝ) 1) ρ = 0 :=
      (hasDerivWithinAt_const ρ (Set.Icc (-1 : ℝ) 1) (1 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ρ hρ)
    rw [hd, zero_mul, zero_add, one_mul, doubleWellSecondDeriv_def]
    nlinarith [hρ.1, hρ.2]
  obtain ⟨Φ₁, Φhalf₁, h1_init, h1_traj, h1_bd, _⟩ :=
    exists_cnTrajectory_unconditional (LΩ := 1) (T := 1) (ε := 1 / 2) (M := 2)
      (S₁ := 2) (S₂ := 9 / 4) (L := 1) ptNonunif one_pos (by norm_num)
      hmob₁_cd (fun _ _ ↦ zero_le_one) hS₁_const (fun _ _ ↦ le_rfl) (by norm_num)
      Φ₀ (by linarith)
  obtain ⟨Φ₂, Φhalf₂, h2_init, h2_traj, h2_bd, _⟩ :=
    exists_cnTrajectory_unconditional (LΩ := 1) (T := 1) (ε := 1 / 2) (M := 2)
      (S₁ := 4 / 5) (S₂ := 36 / 25) (L := 1) ptNonunif one_pos (by norm_num)
      hmob₂_cd hmob₂_nn hS₁_deg hmob₂_le (by norm_num) Φ₀ (by linarith)
  exact ⟨hnorm0, hE0, hS₁_deg, ⟨Φ₁, Φhalf₁, h1_init, h1_traj, h1_bd⟩,
    ⟨Φ₂, Φhalf₂, h2_init, h2_traj, h2_bd⟩⟩

/-- Sharpness counterexample for the conditional MBP time-step restriction when `S₂ = 0`: on
`M = 2`, `LΩ = 2` (`h = 1`), `ε = 4`, `mob ≡ 1` (`L = 1`), `S₁ = 2`, `S₂ = 0`, and
`Φ₀ p = if p = (0, 0) then -1 else 1` (`‖Φ₀‖_∞ = 1`), choosing `τ = 2 > 1 / 33` violates
`τ ≤ 2 / (S₁ + 4 * L * ε^2 / h^2)` and produces a valid CN step `(Φ₀, Φhalf, Φnext)` with
`1 < Φnext (0, 0)` (hence `1 < ‖Φnext‖_∞`). -/
theorem cn_mbp_conditional_sharpness_witness :
    let Φ₀ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then -1 else 1
    let u₀ : ℝ := 919 / 2345
    let u₁ : ℝ := 35 / 67
    let u₂ : ℝ := 1321 / 2345
    let Φhalf : Fin 2 × Fin 2 → ℝ := fun p ↦
      if p = (0, 0) then u₀ else if p = (1, 1) then u₂ else u₁
    let r₀ : ℝ := 65 / 2 + 3 * u₀ - u₀ ^ 3
    let r₁ : ℝ := -33 / 2 + 3 * u₁ - u₁ ^ 3
    let r₂ : ℝ := -1 / 2 + 3 * u₂ - u₂ ^ 3
    let v₀ : ℝ := (2240 * r₁ + 1426 * r₀ + 1024 * r₂) / 7035
    let v₁ : ℝ := (35 * v₀ - 2 * r₀) / 32
    let v₂ : ℝ := v₀ - 2 * (r₀ - r₂) / 35
    let Φnext : Fin 2 × Fin 2 → ℝ := fun p ↦
      if p = (0, 0) then v₀ else if p = (1, 1) then v₂ else v₁
    NumericalAnalysis.gridLinftyNorm Φ₀ = 1 ∧
      ¬ ((2 : ℝ) ≤ 2 / (2 + 4 * 1 * 4 ^ 2 / (2 / (2 : ℝ)) ^ 2)) ∧
      IsCNStep 2 1 4 (fun _ ↦ 1) 2 0 2 Φ₀ Φhalf Φnext ∧
      1 < NumericalAnalysis.gridLinftyNorm Φnext := by
  intro Φ₀ u₀ u₁ u₂ Φhalf r₀ r₁ r₂ v₀ v₁ v₂ Φnext
  have hnorm0 : NumericalAnalysis.gridLinftyNorm Φ₀ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [NumericalAnalysis.gridLinftyNorm_le_iff zero_le_one]
      intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [Φ₀]
    · have h0 := NumericalAnalysis.abs_apply_le_gridLinftyNorm Φ₀ (0, 0)
      simpa [Φ₀] using h0
  have htau_fail : ¬ ((2 : ℝ) ≤ 2 / (2 + 4 * 1 * 4 ^ 2 / (2 / (2 : ℝ)) ^ 2)) := by norm_num
  have hstep : IsCNStep 2 1 4 (fun _ ↦ 1) 2 0 2 Φ₀ Φhalf Φnext := by
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        (simp [NumericalAnalysis.neumannLaplacian2DApply_apply,
          NumericalAnalysis.staggeredDiv_apply, NumericalAnalysis.staggeredGradX_apply,
          NumericalAnalysis.staggeredGradY_apply, allenCahnReaction_def, doubleWellDeriv_def,
          Φ₀, Φhalf, u₀, u₁, u₂]
         norm_num)
    · rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        (simp [NumericalAnalysis.neumannLaplacian2DApply_apply,
          NumericalAnalysis.staggeredDiv_apply, NumericalAnalysis.staggeredGradX_apply,
          NumericalAnalysis.staggeredGradY_apply, allenCahnReaction_def, doubleWellDeriv_def,
          Φ₀, Φhalf, Φnext, v₀, v₁, v₂, r₀, r₁, r₂, u₀, u₁, u₂]
         norm_num)
  have hv0_gt : 1 < v₀ := by
    dsimp only [v₀, r₀, r₁, r₂, u₀, u₁, u₂]
    norm_num
  have hnorm_next : 1 < NumericalAnalysis.gridLinftyNorm Φnext := by
    have h0 := NumericalAnalysis.abs_apply_le_gridLinftyNorm Φnext (0, 0)
    have heq : Φnext (0, 0) = v₀ := rfl
    rw [heq] at h0
    linarith [le_abs_self v₀]
  exact ⟨hnorm0, htau_fail, hstep, hnorm_next⟩

end Papers.arxiv_2310_19663
