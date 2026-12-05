module

public import Papers.arxiv_2308_05615.ParabolicOperator

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Section 5 Parabolic Lyapunov Functional and Comparison-System Stability

Formalizes the Lyapunov construction `\eqref{LF}`–`\eqref{DLF}` and comparison-system asymptotic
stability in Section 5 (`revision.tex:520-588`) of Bivziuk–Dashkovskiy–Slynko (`arXiv:2308.05615`):
- Uniform jump-contraction factor `ρ ∈ [0, 1)` across perturbations `‖G‖ ≤ ω` under `repairedMIneq`.
- Parabolic Lyapunov functional `parabolicRealLyapunov` (`\eqref{LF}`) and its complexification
  `parabolicLyapunov`, with uniform quadratic coercivity on `[0, θ]`.
- Spectral-theorem diagonalization + 1D Poincaré/Friedrichs estimate along `parabolicMatrixFlow`,
  yielding `parabolicLyapunov` monotonicity `\eqref{DLF}` along `semigroupOfPazy`.
- Exponential decay and asymptotic stability `comparison_asympStable_of_repairedMIneq` of the
  comparison system `\eqref{CS-1}`–`\eqref{CS-2}`.

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal InnerProductSpace Matrix Real

/-! ### 1. Uniform Jump Contraction Under `repairedMIneq` -/

section UniformJumpContraction

private lemma exp_smul_mul_exp_neg_lyap {n : ℕ} (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (s • M) * NormedSpace.exp (-s • M) = 1 := by
  rw [neg_smul, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))

private lemma exists_pos_sub_smul_posDef_lyap {n : ℕ} {D H : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hH : H.IsHermitian) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (D - t • H).PosDef := by
  let f : ℝ → selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := fun t ↦
    ⟨D - t • H, hD.isHermitian.sub (hH.smul (isSelfAdjoint_iff.mpr (star_trivial t)))⟩
  have hf : Continuous f :=
    .subtype_mk (continuous_const.sub (continuous_id.smul continuous_const)) _
  have hmem0 : (0 : ℝ) ∈ f ⁻¹' {x : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) |
      (x : Matrix (Fin n) (Fin n) ℝ).PosDef} := by
    simpa [f] using hD
  obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp
    ((Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf).mem_nhds hmem0)
  refine ⟨min (1 / 2) (ε / 2), ⟨lt_min (by norm_num) (half_pos hε),
    (min_le_left _ _).trans_lt (by norm_num)⟩, hmem ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (half_pos hε))]
  exact (min_le_right _ _).trans_lt (half_lt_self hε)

/-- Uniform jump-contraction constant `ρ ∈ [0, 1)` valid simultaneously for every perturbation
matrix `G` with `matL2Norm G ≤ ω`. -/
theorem exists_uniform_rho_of_repairedMIneq {n : ℕ}
    {A_mat B_mat P₀ : Matrix (Fin n) (Fin n) ℝ} {ℓ μ θ ω : ℝ}
    (hP₀ : P₀.PosDef) (hω : 0 ≤ ω) (hM : repairedMIneq A_mat B_mat P₀ ℓ μ θ ω) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ G : Matrix (Fin n) (Fin n) ℝ, matL2Norm G ≤ ω →
      ∀ v : EuclideanSpace ℝ (Fin n),
        ⟪(B_mat + G).toEuclideanLin v, P₀.toEuclideanLin ((B_mat + G).toEuclideanLin v)⟫_ℝ ≤
          ρ * ⟪v, (parabolicMatrixFlow A_mat P₀ ℓ μ θ).toEuclideanLin v⟫_ℝ := by
  set Q := parabolicMatrixFlow A_mat P₀ ℓ μ θ
  set M₀ := B_matᵀ * P₀ * B_mat +
    (2 * ω * matL2Norm (B_matᵀ * P₀) + ω ^ 2 * matL2Norm P₀) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hcongr : (Q - M₀).PosDef := by
    rw [repairedMIneq_iff] at hM
    set E := NormedSpace.exp (θ • A_mat); set Einv := NormedSpace.exp (-θ • A_mat)
    have hEE : E * Einv = 1 := exp_smul_mul_exp_neg_lyap θ A_mat
    have hET : Einvᵀ * Eᵀ = 1 := by rw [← Matrix.transpose_mul, hEE, Matrix.transpose_one]
    convert (hM.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
      (Matrix.isUnit_exp (-θ • A_mat)))).smul
      (Real.exp_pos (2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2)) using 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [Q, M₀]
    rw [parabolicMatrixFlow_def,
      ← Matrix.transpose_smul θ A_mat, ← Matrix.transpose_smul (-θ) A_mat, Matrix.exp_transpose,
      Matrix.exp_transpose, Matrix.mul_sub, Matrix.sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc,
      smul_smul, show Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) * Real.exp
        (-2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) = 1 by rw [← Real.exp_add]; ring_nf; simp,
      one_smul, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul]
    congr 2
    · rw [show Einvᵀ * (Eᵀ * B_matᵀ * P₀ * (B_mat * E)) * Einv =
          (Einvᵀ * Eᵀ) * B_matᵀ * P₀ * B_mat * (E * Einv) by simp only [Matrix.mul_assoc],
        hET, hEE, one_mul, mul_one]
    · simp only [mul_smul_comm, smul_mul_assoc]; congr 1
      rw [show Einvᵀ * (Eᵀ * E) * Einv = (Einvᵀ * Eᵀ) * (E * Einv) by
          simp only [Matrix.mul_assoc], hET, hEE, one_mul]
  obtain ⟨t, ⟨ht0, ht1⟩, hD⟩ := exists_pos_sub_smul_posDef_lyap hcongr
    (parabolicMatrixFlow_posDef A_mat hP₀ ℓ μ θ).isHermitian
  refine ⟨1 - t, ⟨sub_nonneg.mpr ht1.le, sub_lt_self _ ht0⟩, fun G hG v ↦ ?_⟩
  have hGv : ‖G.toEuclideanLin v‖ ≤ ω * ‖v‖ :=
    (norm_toEuclideanLin_le G v).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  have h1 : ⟪B_mat.toEuclideanLin v, P₀.toEuclideanLin (B_mat.toEuclideanLin v)⟫_ℝ =
      ⟪v, (B_matᵀ * P₀ * B_mat).toEuclideanLin v⟫_ℝ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) B_mat P₀ v
  have htrans : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (u w : EuclideanSpace ℝ (Fin n)),
      ⟪M.toEuclideanLin u, w⟫_ℝ = ⟪u, Mᵀ.toEuclideanLin w⟫_ℝ := fun M u w ↦ by
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
      ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have h2 : ⟪B_mat.toEuclideanLin v, P₀.toEuclideanLin (G.toEuclideanLin v)⟫_ℝ ≤
      ω * matL2Norm (B_matᵀ * P₀) * ‖v‖ ^ 2 := by
    rw [htrans B_mat, show B_matᵀ.toEuclideanLin (P₀.toEuclideanLin (G.toEuclideanLin v)) =
        (B_matᵀ * P₀).toEuclideanLin (G.toEuclideanLin v) by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
    exact (le_abs_self _).trans ((abs_inner_toEuclideanLin_le _ _ _).trans <|
      (mul_le_mul_of_nonneg_left hGv (mul_nonneg (matL2Norm_nonneg _) (norm_nonneg _))).trans_eq
        (by ring))
  have h3 : ⟪G.toEuclideanLin v, P₀.toEuclideanLin (B_mat.toEuclideanLin v)⟫_ℝ =
      ⟪B_mat.toEuclideanLin v, P₀.toEuclideanLin (G.toEuclideanLin v)⟫_ℝ := by
    rw [real_inner_comm, htrans P₀, ← Matrix.conjTranspose_eq_transpose_of_trivial P₀,
      hP₀.isHermitian.eq]
  have h4 : ⟪G.toEuclideanLin v, P₀.toEuclideanLin (G.toEuclideanLin v)⟫_ℝ ≤
      ω ^ 2 * matL2Norm P₀ * ‖v‖ ^ 2 :=
    (le_abs_self _).trans ((abs_inner_toEuclideanLin_le _ _ _).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left hGv (matL2Norm_nonneg _)) hGv (norm_nonneg _)
        (mul_nonneg (matL2Norm_nonneg _) (mul_nonneg hω (norm_nonneg _)))).trans_eq (by ring))
  have hquad := hD.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  rw [show Q - M₀ - t • Q = (1 - t) • Q - M₀ by rw [sub_smul, one_smul]; abel,
    ← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply] at hquad
  simp only [M₀, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, inner_add_left, inner_add_right, inner_sub_right, inner_smul_right,
    h1, h3, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    star_trivial, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq] at hquad ⊢
  linarith

end UniformJumpContraction

/-! ### 2. Parabolic Lyapunov Functional `\eqref{LF}` and Coercivity -/

section LyapunovFunctional

/-- Real Lyapunov functional `V₀(s, v) = ∫₀^ℓ v(y)ᵀ P(s) v(y) dy` (`\eqref{LF}`). -/
def parabolicRealLyapunov {n : ℕ} (A_mat P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ s : ℝ)
    (v : ParabolicL2Space n ℓ) : ℝ :=
  ⟪v, matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ s) v⟫_ℝ

/-- Complexified parabolic Lyapunov functional `V(s, z) = V₀(s, Re z) + V₀(s, Im z)`. -/
def parabolicLyapunov {n : ℕ} (A_mat P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ s : ℝ)
    (z : ParabolicComplexL2 n ℓ) : ℝ :=
  parabolicRealLyapunov A_mat P₀ ℓ μ s z.ofLp.re + parabolicRealLyapunov A_mat P₀ ℓ μ s z.ofLp.im

lemma parabolicRealLyapunov_def {n : ℕ} (A_mat P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ s : ℝ)
    (v : ParabolicL2Space n ℓ) :
    parabolicRealLyapunov A_mat P₀ ℓ μ s v =
      ⟪v, matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ s) v⟫_ℝ := by rfl

lemma parabolicLyapunov_def {n : ℕ} (A_mat P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ s : ℝ)
    (z : ParabolicComplexL2 n ℓ) :
    parabolicLyapunov A_mat P₀ ℓ μ s z =
      parabolicRealLyapunov A_mat P₀ ℓ μ s z.ofLp.re +
        parabolicRealLyapunov A_mat P₀ ℓ μ s z.ofLp.im := by rfl

lemma parabolicRealLyapunov_eq_setIntegral {n : ℕ} (A_mat P₀ : Matrix (Fin n) (Fin n) ℝ)
    (ℓ μ s : ℝ) (v : ParabolicL2Space n ℓ) :
    parabolicRealLyapunov A_mat P₀ ℓ μ s v =
      ∫ y in (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1))),
        (v y).ofLp ⬝ᵥ (parabolicMatrixFlow A_mat P₀ ℓ μ s) *ᵥ (v y).ofLp :=
  matLpOp_inner_eq_setIntegral ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ s) v v

lemma parabolicLyapunov_realEmbL2 {n : ℕ} (A_mat P₀ : Matrix (Fin n) (Fin n) ℝ)
    (ℓ μ s : ℝ) (v : ParabolicL2Space n ℓ) :
    parabolicLyapunov A_mat P₀ ℓ μ s (realEmbL2 n ℓ v) =
      parabolicRealLyapunov A_mat P₀ ℓ μ s v := by
  simp [parabolicLyapunov_def, parabolicRealLyapunov_def]

lemma exists_coercivity_parabolicLyapunov {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) {ℓ μ θ : ℝ} :
    ∃ (cLo cHi : ℝ), 0 < cLo ∧ 0 < cHi ∧
      ∀ s ∈ Set.Icc (0 : ℝ) θ, ∀ z : ParabolicComplexL2 n ℓ,
        cLo * ‖z‖ ^ 2 ≤ parabolicLyapunov A_mat P₀ ℓ μ s z ∧
          parabolicLyapunov A_mat P₀ ℓ μ s z ≤ cHi * ‖z‖ ^ 2 := by
  obtain ⟨δ₀, ⟨hδ₀_pos, _⟩, hδ₀_pd⟩ :=
    exists_pos_sub_smul_posDef_lyap hP₀ (Matrix.isHermitian_one (n := Fin n) (α := ℝ))
  have hδ₀_pt (w : EuclideanSpace ℝ (Fin n)) : δ₀ * ‖w‖ ^ 2 ≤ ⟪w, P₀.toEuclideanLin w⟫_ℝ := by
    have hnn := hδ₀_pd.posSemidef.dotProduct_mulVec_nonneg w.ofLp
    rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply] at hnn
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      inner_smul_right, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      star_trivial, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq] at hnn
    linarith
  let cLo : ℝ := δ₀ * Real.exp (-(2 * θ * matL2Norm A_mat))
  let cHi : ℝ := Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) *
    Real.exp (2 * θ * matL2Norm A_mat) * matL2Norm P₀ + 1
  have hcLo_pos : 0 < cLo := mul_pos hδ₀_pos (Real.exp_pos _)
  have hcHi_pos : 0 < cHi :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (matL2Norm_nonneg _))
      one_pos
  have hreal_bd (s : ℝ) (hs : s ∈ Set.Icc 0 θ) (v : ParabolicL2Space n ℓ) :
      cLo * ‖v‖ ^ 2 ≤ parabolicRealLyapunov A_mat P₀ ℓ μ s v ∧
        parabolicRealLyapunov A_mat P₀ ℓ μ s v ≤ cHi * ‖v‖ ^ 2 := by
    let μm := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
    have hnorm_exp (r : ℝ) (hr : |r| ≤ θ) :
        matL2Norm (NormedSpace.exp (r • A_mat)) ≤ Real.exp (θ * matL2Norm A_mat) := by
      rw [matL2Norm_def]
      let a := Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
      have hmap : Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (r • A_mat)) =
          NormedSpace.exp (r • a) := by
        let c := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        have hsum := (NormedSpace.expSeries_summable' (𝕂 := ℝ) (c (r • A_mat))).hasSum.map
          c.symm Matrix.continuous_toEuclideanCLM_symm
        simp only [Function.comp_def, map_smul, map_pow, StarAlgEquiv.symm_apply_apply] at hsum
        rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (r • A_mat),
          congrFun (NormedSpace.exp_eq_tsum ℝ) (r • a), hsum.tsum_eq,
          StarAlgEquiv.apply_symm_apply]
      rw [hmap]
      let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
        .restrictScalars ℚ ℝ _
      calc ‖NormedSpace.exp (r • a)‖
          ≤ Real.exp ‖r • a‖ := TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _
        _ = Real.exp (|r| * matL2Norm A_mat) := by
            rw [norm_smul, Real.norm_eq_abs, matL2Norm_def]
        _ ≤ Real.exp (θ * matL2Norm A_mat) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (matL2Norm_nonneg _))
    have hE_neg : matL2Norm (NormedSpace.exp (-s • A_mat)) ≤ Real.exp (θ * matL2Norm A_mat) :=
      hnorm_exp (-s) (by rw [abs_neg, abs_of_nonneg hs.1]; exact hs.2)
    have hE_pos : matL2Norm (NormedSpace.exp (s • A_mat)) ≤ Real.exp (θ * matL2Norm A_mat) :=
      hnorm_exp s (by rw [abs_of_nonneg hs.1]; exact hs.2)
    have hexp_mul : NormedSpace.exp (s • A_mat) * NormedSpace.exp (-s • A_mat) = 1 :=
      exp_smul_mul_exp_neg_lyap s A_mat
    have hlo_pt (w : EuclideanSpace ℝ (Fin n)) :
        cLo * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (parabolicMatrixFlow A_mat P₀ ℓ μ s) *ᵥ w.ofLp := by
      let u := (NormedSpace.exp (-s • A_mat)).toEuclideanLin w
      have hw_eq : (NormedSpace.exp (s • A_mat)).toEuclideanLin u = w := by
        dsimp only [u]
        rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
          ← mul_apply_eq_comp, ← map_mul, hexp_mul, map_one, one_apply_eq_self]
      have hwu : ‖w‖ ≤ Real.exp (θ * matL2Norm A_mat) * ‖u‖ := by
        calc ‖w‖ = ‖(NormedSpace.exp (s • A_mat)).toEuclideanLin u‖ := by rw [hw_eq]
          _ ≤ matL2Norm (NormedSpace.exp (s • A_mat)) * ‖u‖ := norm_toEuclideanLin_le _ u
          _ ≤ Real.exp (θ * matL2Norm A_mat) * ‖u‖ :=
              mul_le_mul_of_nonneg_right hE_pos (norm_nonneg u)
      have hu_sq : Real.exp (-(2 * θ * matL2Norm A_mat)) * ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg w) hwu 2
        rw [mul_pow, ← Real.exp_nat_mul] at hsq
        rw [show -(2 * θ * matL2Norm A_mat) = -((2 : ℕ) * (θ * matL2Norm A_mat)) by
          push_cast; ring, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
        exact hsq
      have hquad : ⟪u, P₀.toEuclideanLin u⟫_ℝ =
          w.ofLp ⬝ᵥ (NormedSpace.exp (-s • A_matᵀ) * P₀ * NormedSpace.exp (-s • A_mat)) *ᵥ
            w.ofLp := by
        rw [show u = (NormedSpace.exp (-s • A_mat)).toEuclideanLin w from rfl,
          Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
          ← Matrix.exp_transpose, Matrix.transpose_smul, ← Matrix.inner_toEuclideanCLM,
          Matrix.toEuclideanCLM_apply]
      have hscalar : 1 ≤ Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * s / ℓ ^ 2) :=
        Real.one_le_exp (div_nonneg (mul_nonneg (by positivity) hs.1) (sq_nonneg ℓ))
      have hinner : δ₀ * Real.exp (-(2 * θ * matL2Norm A_mat)) * ‖w‖ ^ 2 ≤
          ⟪u, P₀.toEuclideanLin u⟫_ℝ := by
        calc δ₀ * Real.exp (-(2 * θ * matL2Norm A_mat)) * ‖w‖ ^ 2
            = δ₀ * (Real.exp (-(2 * θ * matL2Norm A_mat)) * ‖w‖ ^ 2) := by ring
          _ ≤ δ₀ * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hu_sq hδ₀_pos.le
          _ ≤ ⟪u, P₀.toEuclideanLin u⟫_ℝ := hδ₀_pt u
      rw [parabolicMatrixFlow_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hquad]
      calc cLo * ‖w‖ ^ 2 = 1 * (δ₀ * Real.exp (-(2 * θ * matL2Norm A_mat)) * ‖w‖ ^ 2) := by
            dsimp only [cLo]; ring
        _ ≤ Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * s / ℓ ^ 2) * ⟪u, P₀.toEuclideanLin u⟫_ℝ :=
            mul_le_mul hscalar hinner (by positivity) (Real.exp_pos _).le
    have hhi_P : matL2Norm (parabolicMatrixFlow A_mat P₀ ℓ μ s) ≤ cHi := by
      rw [parabolicMatrixFlow_def, matL2Norm_def, map_smul, norm_smul, Real.norm_of_nonneg
        (Real.exp_pos _).le]
      rw [← matL2Norm_def]
      have hm1 : matL2Norm (NormedSpace.exp (-s • A_matᵀ) * P₀ * NormedSpace.exp (-s • A_mat)) ≤
          Real.exp (θ * matL2Norm A_mat) * matL2Norm P₀ * Real.exp (θ * matL2Norm A_mat) := by
        have hET : matL2Norm (NormedSpace.exp (-s • A_matᵀ)) =
            matL2Norm (NormedSpace.exp (-s • A_mat)) := by
          rw [← Matrix.transpose_smul, Matrix.exp_transpose, matL2Norm_def, matL2Norm_def,
            ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
            LinearIsometryEquiv.norm_map]
        calc matL2Norm (NormedSpace.exp (-s • A_matᵀ) * P₀ * NormedSpace.exp (-s • A_mat))
            ≤ matL2Norm (NormedSpace.exp (-s • A_matᵀ) * P₀) *
                matL2Norm (NormedSpace.exp (-s • A_mat)) := matL2Norm_mul_le _ _
          _ ≤ (matL2Norm (NormedSpace.exp (-s • A_matᵀ)) * matL2Norm P₀) *
                matL2Norm (NormedSpace.exp (-s • A_mat)) :=
              mul_le_mul_of_nonneg_right (matL2Norm_mul_le _ _) (matL2Norm_nonneg _)
          _ ≤ (Real.exp (θ * matL2Norm A_mat) * matL2Norm P₀) *
                Real.exp (θ * matL2Norm A_mat) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hET ▸ hE_neg) (matL2Norm_nonneg _)) hE_neg
                (matL2Norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (matL2Norm_nonneg _))
      have he_s : Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * s / ℓ ^ 2) ≤
          Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs.2 (by positivity)) (sq_nonneg ℓ))
      have he_2 : Real.exp (θ * matL2Norm A_mat) * Real.exp (θ * matL2Norm A_mat) =
          Real.exp (2 * θ * matL2Norm A_mat) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * s / ℓ ^ 2) *
              matL2Norm (NormedSpace.exp (-s • A_matᵀ) * P₀ * NormedSpace.exp (-s • A_mat))
          ≤ Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) *
              (Real.exp (θ * matL2Norm A_mat) * matL2Norm P₀ * Real.exp (θ * matL2Norm A_mat)) :=
            mul_le_mul he_s hm1 (matL2Norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) *
              Real.exp (2 * θ * matL2Norm A_mat) * matL2Norm P₀ := by
            rw [← he_2]; ring
        _ ≤ cHi := by dsimp only [cHi]; linarith
    refine ⟨?_, ?_⟩
    · have hint_v : Integrable (fun y ↦ cLo * ‖v y‖ ^ 2) μm :=
        ((L2.integrable_inner (𝕜 := ℝ) v v).congr
          (Eventually.of_forall fun y ↦ real_inner_self_eq_norm_sq (v y))).const_mul cLo
      have hint_P : Integrable (fun y ↦ (v y).ofLp ⬝ᵥ
          (parabolicMatrixFlow A_mat P₀ ℓ μ s) *ᵥ (v y).ofLp) μm := by
        rw [show (fun y ↦ (v y).ofLp ⬝ᵥ (parabolicMatrixFlow A_mat P₀ ℓ μ s) *ᵥ (v y).ofLp) =
            fun y ↦ ⟪v y, (parabolicMatrixFlow A_mat P₀ ℓ μ s).toEuclideanLin (v y)⟫_ℝ from
          funext fun y ↦ by rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]]
        have heq :
            (fun y ↦ ⟪v y, (parabolicMatrixFlow A_mat P₀ ℓ μ s).toEuclideanLin (v y)⟫_ℝ) =ᵐ[μm]
            fun y ↦ ⟪v y, (matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ s) v) y⟫_ℝ := by
          filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ)
            (parabolicMatrixFlow A_mat P₀ ℓ μ s)).coeFn_compLpL v] with y hy
          have hy' : (matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ s) v) y =
              (parabolicMatrixFlow A_mat P₀ ℓ μ s).toEuclideanLin (v y) := by
            simpa [matLpOp_def] using hy
          rw [hy']
        exact (L2.integrable_inner (𝕜 := ℝ) v _).congr heq.symm
      rw [parabolicRealLyapunov_eq_setIntegral, ← integral_norm_sq_coeFn (𝕜 := ℝ) v,
        ← integral_const_mul]
      exact integral_mono hint_v hint_P fun y ↦ hlo_pt (v y)
    · rw [parabolicRealLyapunov_def]
      calc ⟪v, matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ s) v⟫_ℝ
          ≤ ‖v‖ * ‖matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ s) v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ s)‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ ≤ ‖v‖ * (cHi * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              ((norm_matLpOp_le ℓ _).trans hhi_P) (norm_nonneg v)) (norm_nonneg v)
        _ = cHi * ‖v‖ ^ 2 := by ring
  refine ⟨cLo, cHi, hcLo_pos, hcHi_pos, fun s hs z ↦ ?_⟩
  have h1 := hreal_bd s hs z.ofLp.re
  have h2 := hreal_bd s hs z.ofLp.im
  rw [parabolicLyapunov_def, WithLp.complexification_norm_sq_eq]
  exact ⟨by linarith, by linarith⟩

end LyapunovFunctional

/-! ### 3. Spectral Diagonalization, Friedrichs Estimate, and Flow Derivative `\eqref{DLF}` -/

section FlowMonotonicity

private lemma inner_matLpOp_diagonal {n : ℕ} (ℓ : ℝ) (lam : Fin n → ℝ)
    (w₁ w₂ : ParabolicL2Space n ℓ) :
    ⟪w₁, matLpOp ℓ (Matrix.diagonal lam) w₂⟫_ℝ =
      ∑ i : Fin n, lam i * ⟪lpCoord w₁ i, lpCoord w₂ i⟫_ℝ := by
  let μm := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
  rw [← (lpEuclideanEquiv ℝ μm n).inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hof (w : ParabolicL2Space n ℓ) :
      ((lpEuclideanEquiv ℝ μm n w).ofLp i) = lpCoord w i := (lpCoord_def w i).symm
  rw [hof, hof, lpCoord_matLpOp, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Matrix.diagonal_apply_ne lam hj.symm, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq, real_inner_smul_right]

/-- Matrix-weighted Friedrichs inequality on `dom(Δ_n)` via unitary spectral diagonalization of a
positive definite matrix `Q` and 1D `poincare_dirichletLaplacianL2`. -/
lemma inner_matLpOp_posDef_vecDirichletLaplacianL2_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (v : (vecDirichletLaplacianL2 n ℓ).domain) :
    ⟪(v : ParabolicL2Space n ℓ), matLpOp ℓ Q (vecDirichletLaplacianL2 n ℓ v)⟫_ℝ ≤
      -((Real.pi / ℓ) ^ 2) *
        ⟪(v : ParabolicL2Space n ℓ), matLpOp ℓ Q (v : ParabolicL2Space n ℓ)⟫_ℝ := by
  have hQh := hQ.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hQh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hQh.eigenvalues
  have hspec : Q = U * Matrix.diagonal lam * Uᵀ := by
    have h := hQh.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hu_mem : matLpOp ℓ Uᵀ (v : ParabolicL2Space n ℓ) ∈ (vecDirichletLaplacianL2 n ℓ).domain :=
    matLpOp_mem_vecDirichletLaplacianL2_domain ℓ Uᵀ v.2
  let u : (vecDirichletLaplacianL2 n ℓ).domain := ⟨matLpOp ℓ Uᵀ (v : ParabolicL2Space n ℓ), hu_mem⟩
  have hcomm : vecDirichletLaplacianL2 n ℓ u = matLpOp ℓ Uᵀ (vecDirichletLaplacianL2 n ℓ v) :=
    vecDirichletLaplacianL2_matLpOp ℓ Uᵀ v
  have hquad (w : ParabolicL2Space n ℓ) :
      ⟪(v : ParabolicL2Space n ℓ), matLpOp ℓ Q w⟫_ℝ =
        ∑ i : Fin n,
          lam i * ⟪lpCoord (u : ParabolicL2Space n ℓ) i, lpCoord (matLpOp ℓ Uᵀ w) i⟫_ℝ := by
    conv_lhs => rw [hspec]
    rw [matLpOp_mul, matLpOp_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, matLpOp_adjoint, inner_matLpOp_diagonal]
  rw [hquad (vecDirichletLaplacianL2 n ℓ v), hquad (v : ParabolicL2Space n ℓ), ← hcomm,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlam_pos : 0 < lam i := hQ.eigenvalues_pos i
  change lam i * ⟪lpCoord (u : ParabolicL2Space n ℓ) i,
      lpCoord (vecDirichletLaplacianL2 n ℓ u) i⟫_ℝ ≤
    -(Real.pi / ℓ) ^ 2 *
      (lam i * ⟪lpCoord (u : ParabolicL2Space n ℓ) i, lpCoord (u : ParabolicL2Space n ℓ) i⟫_ℝ)
  rw [lpCoord_vecDirichletLaplacianL2, real_inner_comm]
  have hi_mem : lpCoord (u : ParabolicL2Space n ℓ) i ∈
      (dirichletLaplacianL2 (intervalDomain 0 ℓ)).domain :=
    (mem_vecDirichletLaplacianL2_domain_iff ℓ u.1).mp u.2 i
  have hpoin := poincare_dirichletLaplacianL2 hℓ ⟨lpCoord (u : ParabolicL2Space n ℓ) i, hi_mem⟩
  have hstep : ⟪dirichletLaplacianL2 (intervalDomain 0 ℓ)
      ⟨lpCoord (u : ParabolicL2Space n ℓ) i, hi_mem⟩, lpCoord (u : ParabolicL2Space n ℓ) i⟫_ℝ ≤
      -((Real.pi / ℓ) ^ 2) *
        ⟪lpCoord (u : ParabolicL2Space n ℓ) i, lpCoord (u : ParabolicL2Space n ℓ) i⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    linarith
  exact (mul_le_mul_of_nonneg_left hstep hlam_pos.le).trans_eq (by ring)

private lemma parabolicRealLyapunov_antitone {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) {ℓ μ θ : ℝ}
    (hℓ : 0 < ℓ) (hθ : 0 < θ) (fv : ℝ → ParabolicL2Space n ℓ)
    (hmem : ∀ t : ℝ, 0 ≤ t → fv t ∈ (vecDirichletLaplacianL2 n ℓ).domain)
    (hderiv : ∀ (t : ℝ) (ht : 0 ≤ t), HasDerivWithinAt fv
      (matLpOp ℓ A_mat (fv t) + μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht⟩)
      (Set.Ici 0) t)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) θ) :
    parabolicRealLyapunov A_mat P₀ ℓ μ s (fv s) ≤
      parabolicRealLyapunov A_mat P₀ ℓ μ 0 (fv 0) := by
  let g : ℝ → ℝ := fun t ↦ parabolicRealLyapunov A_mat P₀ ℓ μ t (fv t)
  let fP : ℝ → (ParabolicL2Space n ℓ →L[ℝ] ParabolicL2Space n ℓ) :=
    fun t ↦ matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ t)
  let c : ℝ := Real.pi ^ 2 * μ ^ 2 / ℓ ^ 2
  let compL : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (ParabolicL2Space n ℓ →L[ℝ] ParabolicL2Space n ℓ) :=
    ContinuousLinearMap.compLpL₂ 2
      (volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1))))
      (ContinuousLinearMap.id ℝ _)
  have hcomp_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      compL (Matrix.toEuclideanCLM (𝕜 := ℝ) M) = matLpOp ℓ M := fun M ↦ by
    ext1 u
    rw [matLpOp_def, ContinuousLinearMap.compLpL₂_apply_apply]
    rfl
  have hP_deriv (t : ℝ) : HasDerivAt fP
      (matLpOp ℓ (-((A_mat - c • 1)ᵀ * parabolicMatrixFlow A_mat P₀ ℓ μ t +
        parabolicMatrixFlow A_mat P₀ ℓ μ t * (A_mat - c • 1)))) t := by
    have hm := hasDerivAt_toEuclideanCLM_parabolicMatrixFlow A_mat P₀ ℓ μ t
    dsimp only at hm
    have hfn : (compL ∘ fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (parabolicMatrixFlow A_mat P₀ ℓ μ r)) = fP :=
      funext fun r ↦ hcomp_eq _
    have hc := compL.hasFDerivAt.comp_hasDerivAt t hm
    rw [hfn, hcomp_eq] at hc
    exact hc
  have hg_cont : ContinuousOn g (Set.Icc 0 θ) := by
    change ContinuousOn (fun t ↦ ⟪fv t, fP t (fv t)⟫_ℝ) (Set.Icc 0 θ)
    intro t ht
    have hPt : ContinuousWithinAt fP (Set.Icc 0 θ) t :=
      (hP_deriv t).continuousAt.continuousWithinAt
    have hvt : ContinuousWithinAt fv (Set.Icc 0 θ) t :=
      (hderiv t ht.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    exact hvt.inner (hPt.clm_apply hvt)
  let f' : ℝ → ℝ := fun t ↦
    if ht0 : 0 ≤ t then
      2 * μ ^ 2 * ⟪fv t, matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ t)
          (vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht0⟩)⟫_ℝ +
        2 * c * ⟪fv t, matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ t) (fv t)⟫_ℝ
    else 0
  have hg_deriv : ∀ t ∈ interior (Set.Icc 0 θ),
      HasDerivWithinAt g (f' t) (interior (Set.Icc 0 θ)) t := by
    intro t ht
    have ht_ge : 0 ≤ t := (interior_subset ht).1
    have hsub : interior (Set.Icc 0 θ) ⊆ Set.Ici 0 :=
      interior_subset.trans Set.Icc_subset_Ici_self
    have hP_w := (hP_deriv t).hasDerivWithinAt (s := interior (Set.Icc 0 θ))
    have hv_w := (hderiv t ht_ge).mono hsub
    let P := parabolicMatrixFlow A_mat P₀ ℓ μ t
    have hPv : HasDerivWithinAt (fun r ↦ fP r (fv r))
        (matLpOp ℓ (-((A_mat - c • 1)ᵀ * P + P * (A_mat - c • 1))) (fv t) +
          fP t (matLpOp ℓ A_mat (fv t) +
            μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩))
        (interior (Set.Icc 0 θ)) t :=
      hP_w.clm_apply hv_w
    have hgin : HasDerivWithinAt g
        (⟪fv t, matLpOp ℓ (-((A_mat - c • 1)ᵀ * P + P * (A_mat - c • 1))) (fv t) +
            fP t (matLpOp ℓ A_mat (fv t) +
              μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩)⟫_ℝ +
          ⟪matLpOp ℓ A_mat (fv t) +
              μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩,
            fP t (fv t)⟫_ℝ)
        (interior (Set.Icc 0 θ)) t :=
      hv_w.inner ℝ hPv
    refine hgin.congr_deriv ?_
    dsimp only [f']
    rw [dite_eq_left ht_ge]
    have hP₀_symm : P₀.IsSymm :=
      (Matrix.conjTranspose_eq_transpose_of_trivial P₀).symm.trans hP₀.isHermitian.eq
    have hPsym : ContinuousLinearMap.adjoint (matLpOp ℓ P) = matLpOp ℓ P := by
      rw [matLpOp_adjoint, (parabolicMatrixFlow_isSymm hP₀_symm ℓ μ t).eq]
    have h1a : ⟪matLpOp ℓ A_mat (fv t), matLpOp ℓ P (fv t)⟫_ℝ =
        ⟪fv t, matLpOp ℓ (A_matᵀ * P) (fv t)⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, matLpOp_adjoint, matLpOp_mul,
        ContinuousLinearMap.comp_apply]
    have h1b : ⟪vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩, matLpOp ℓ P (fv t)⟫_ℝ =
        ⟪fv t, matLpOp ℓ P (vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩)⟫_ℝ := by
      rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hPsym]
    have h1 : ⟪matLpOp ℓ A_mat (fv t) +
          μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩,
        matLpOp ℓ P (fv t)⟫_ℝ =
        ⟪fv t, matLpOp ℓ (A_matᵀ * P) (fv t)⟫_ℝ +
          μ ^ 2 *
            ⟪fv t, matLpOp ℓ P (vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩)⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, h1a, h1b]
    have h2 : ⟪fv t, matLpOp ℓ P (matLpOp ℓ A_mat (fv t) +
          μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩)⟫_ℝ =
        ⟪fv t, matLpOp ℓ (P * A_mat) (fv t)⟫_ℝ +
          μ ^ 2 *
            ⟪fv t, matLpOp ℓ P (vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩)⟫_ℝ := by
      rw [map_add, map_smul, inner_add_right, real_inner_smul_right, matLpOp_mul,
        ContinuousLinearMap.comp_apply]
    have h3 : -((A_mat - c • 1)ᵀ * P + P * (A_mat - c • 1)) + A_matᵀ * P + P * A_mat =
        (2 * c) • P := by
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, sub_mul,
        mul_sub, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, neg_add, neg_sub]
      ext i j; simp; ring
    have h4 : matLpOp ℓ (-((A_mat - c • 1)ᵀ * P + P * (A_mat - c • 1))) (fv t) +
          matLpOp ℓ (A_matᵀ * P) (fv t) + matLpOp ℓ (P * A_mat) (fv t) =
        (2 * c) • matLpOp ℓ P (fv t) := by
      rw [← add_apply, ← add_apply, ← matLpOp_add, ← matLpOp_add, h3, matLpOp_smul, smul_apply]
    have hsum : ⟪fv t, matLpOp ℓ (-((A_mat - c • 1)ᵀ * P + P * (A_mat - c • 1))) (fv t) +
            matLpOp ℓ P (matLpOp ℓ A_mat (fv t) +
              μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩)⟫_ℝ +
          ⟪matLpOp ℓ A_mat (fv t) +
              μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩,
            matLpOp ℓ P (fv t)⟫_ℝ =
        2 * μ ^ 2 * ⟪fv t, matLpOp ℓ P
          (vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩)⟫_ℝ +
        ⟪fv t, matLpOp ℓ (-((A_mat - c • 1)ᵀ * P + P * (A_mat - c • 1))) (fv t) +
          matLpOp ℓ (A_matᵀ * P) (fv t) + matLpOp ℓ (P * A_mat) (fv t)⟫_ℝ := by
      rw [inner_add_right, h2, h1, inner_add_right, inner_add_right]
      ring
    change ⟪fv t, matLpOp ℓ (-((A_mat - c • 1)ᵀ * P + P * (A_mat - c • 1))) (fv t) +
          matLpOp ℓ P (matLpOp ℓ A_mat (fv t) +
            μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩)⟫_ℝ +
        ⟪matLpOp ℓ A_mat (fv t) +
            μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩,
          matLpOp ℓ P (fv t)⟫_ℝ = _
    rw [hsum, h4, real_inner_smul_right]
  have hderiv_nonpos : ∀ t ∈ interior (Set.Icc 0 θ), f' t ≤ 0 := by
    intro t ht
    have ht_ge : 0 ≤ t := (interior_subset ht).1
    dsimp only [f']
    rw [dite_eq_left ht_ge]
    have hpoin := inner_matLpOp_posDef_vecDirichletLaplacianL2_le hℓ
      (parabolicMatrixFlow_posDef A_mat hP₀ ℓ μ t) ⟨fv t, hmem t ht_ge⟩
    have hmul : 2 * μ ^ 2 * ⟪fv t, matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ t)
        (vecDirichletLaplacianL2 n ℓ ⟨fv t, hmem t ht_ge⟩)⟫_ℝ ≤
        -(2 * c) * ⟪fv t, matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ t) (fv t)⟫_ℝ := by
      have h1 := mul_le_mul_of_nonneg_left hpoin (by positivity : 0 ≤ 2 * μ ^ 2)
      exact h1.trans_eq (by dsimp only [c]; ring)
    linarith
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 θ) hg_cont hg_deriv
    hderiv_nonpos ⟨le_rfl, hθ.le⟩ hs hs.1

/-- Monotonicity `\eqref{DLF}` of the Lyapunov functional `parabolicLyapunov` along the semigroup
generated by `parabolicComplexOp`: `V(s, T_s z₀) ≤ V(0, z₀)` for all `s ∈ [0, θ]` and
`z₀ ∈ D(A)`. -/
theorem parabolicLyapunov_semigroup_le {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) {ℓ μ θ : ℝ}
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hθ : 0 < θ)
    (z₀ : (parabolicComplexOp A_mat ℓ μ).domain) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) θ) :
    let hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
    parabolicLyapunov A_mat P₀ ℓ μ s
        ((semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA).realOperator s
          (z₀ : ParabolicComplexL2 n ℓ)) ≤
      parabolicLyapunov A_mat P₀ ℓ μ 0 (z₀ : ParabolicComplexL2 n ℓ) := by
  intro hA
  let S := semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA
  let z₀_S : S.domain := ⟨(z₀ : ParabolicComplexL2 n ℓ),
    (mem_semigroupOfPazy_domain_iff (parabolicComplexOp A_mat ℓ μ) hA _).mpr z₀.2⟩
  have hcl := S.isClassicalSolution_realOperator z₀_S
  let z : ℝ → ParabolicComplexL2 n ℓ := fun t ↦ S.realOperator t (z₀ : ParabolicComplexL2 n ℓ)
  have hz_mem (t : ℝ) : z t ∈ (parabolicComplexOp A_mat ℓ μ).domain :=
    (mem_semigroupOfPazy_domain_iff (parabolicComplexOp A_mat ℓ μ) hA _).mp
      (S.realOperator_mem_domain z₀_S.2)
  have hproj_re_mem (t : ℝ) (_ : 0 ≤ t) :
      rePartL2 n ℓ (z t) ∈ (vecDirichletLaplacianL2 n ℓ).domain := by
    rw [rePartL2_apply, ← parabolicRealOp_domain A_mat ℓ μ]
    exact ((LinearPMap.mem_complexifyL2_domain _ _).mp
      ((parabolicComplexOp_def A_mat ℓ μ) ▸ hz_mem t)).1
  have hproj_im_mem (t : ℝ) (_ : 0 ≤ t) :
      imPartL2 n ℓ (z t) ∈ (vecDirichletLaplacianL2 n ℓ).domain := by
    rw [imPartL2_apply, ← parabolicRealOp_domain A_mat ℓ μ]
    exact ((LinearPMap.mem_complexifyL2_domain _ _).mp
      ((parabolicComplexOp_def A_mat ℓ μ) ▸ hz_mem t)).2
  have hre := parabolicRealLyapunov_antitone A_mat hP₀ (μ := μ) hℓ hθ
    (fun t ↦ rePartL2 n ℓ (z t)) hproj_re_mem (fun t ht ↦ by
      have hz_d := hcl.hasDerivWithinAt ht
      have hcomp := (rePartL2 n ℓ).hasFDerivAt.comp_hasDerivWithinAt t hz_d
      have hz_c : z t ∈ (parabolicRealOp A_mat ℓ μ).complexifyL2.domain :=
        (parabolicComplexOp_def A_mat ℓ μ) ▸ hz_mem t
      have hz' := (LinearPMap.mem_complexifyL2_domain _ _).mp hz_c
      have hmemS : z t ∈ S.domain := S.realOperator_mem_domain (s := t) z₀_S.2
      have hgen := LinearPMap.congr_fun_restrictScalars ℝ
        (generator_semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA)
        (by rw [S.generator_domain]; exact hmemS) (hz_mem t)
      have hz_re_dl : (z t).ofLp.re ∈ (vecDirichletLaplacianL2 n ℓ).domain :=
        (parabolicRealOp_domain A_mat ℓ μ) ▸ hz'.1
      have hder : rePartL2 n ℓ (S.generator ⟨z t, by
            rw [S.generator_domain]; exact hmemS⟩) =
          matLpOp ℓ A_mat (rePartL2 n ℓ (z t)) +
            μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨rePartL2 n ℓ (z t), hproj_re_mem t ht⟩ := by
        rw [hgen, rePartL2_apply, LinearPMap.congr_fun (parabolicComplexOp_def A_mat ℓ μ)
          (hz_mem t) hz_c, LinearPMap.complexifyL2_apply_re,
          LinearPMap.congr_fun (parabolicRealOp_def A_mat ℓ μ) hz'.1 hz_re_dl,
          LinearPMap.vadd_apply, LinearPMap.smul_apply, ContinuousLinearMap.coe_coe]
        congr 1
        · exact congrArg (matLpOp ℓ A_mat) (rePartL2_apply n ℓ (z t)).symm
        · exact congrArg (fun u ↦ μ ^ 2 • vecDirichletLaplacianL2 n ℓ u)
            (Subtype.ext (rePartL2_apply n ℓ (z t)).symm)
      exact hcomp.congr_deriv hder) hs
  have him := parabolicRealLyapunov_antitone A_mat hP₀ (μ := μ) hℓ hθ
    (fun t ↦ imPartL2 n ℓ (z t)) hproj_im_mem (fun t ht ↦ by
      have hz_d := hcl.hasDerivWithinAt ht
      have hcomp := (imPartL2 n ℓ).hasFDerivAt.comp_hasDerivWithinAt t hz_d
      have hz_c : z t ∈ (parabolicRealOp A_mat ℓ μ).complexifyL2.domain :=
        (parabolicComplexOp_def A_mat ℓ μ) ▸ hz_mem t
      have hz' := (LinearPMap.mem_complexifyL2_domain _ _).mp hz_c
      have hmemS : z t ∈ S.domain := S.realOperator_mem_domain (s := t) z₀_S.2
      have hgen := LinearPMap.congr_fun_restrictScalars ℝ
        (generator_semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA)
        (by rw [S.generator_domain]; exact hmemS) (hz_mem t)
      have hz_im_dl : (z t).ofLp.im ∈ (vecDirichletLaplacianL2 n ℓ).domain :=
        (parabolicRealOp_domain A_mat ℓ μ) ▸ hz'.2
      have hder : imPartL2 n ℓ (S.generator ⟨z t, by
            rw [S.generator_domain]; exact hmemS⟩) =
          matLpOp ℓ A_mat (imPartL2 n ℓ (z t)) +
            μ ^ 2 • vecDirichletLaplacianL2 n ℓ ⟨imPartL2 n ℓ (z t), hproj_im_mem t ht⟩ := by
        rw [hgen, imPartL2_apply, LinearPMap.congr_fun (parabolicComplexOp_def A_mat ℓ μ)
          (hz_mem t) hz_c, LinearPMap.complexifyL2_apply_im,
          LinearPMap.congr_fun (parabolicRealOp_def A_mat ℓ μ) hz'.2 hz_im_dl,
          LinearPMap.vadd_apply, LinearPMap.smul_apply, ContinuousLinearMap.coe_coe]
        congr 1
        · exact congrArg (matLpOp ℓ A_mat) (imPartL2_apply n ℓ (z t)).symm
        · exact congrArg (fun u ↦ μ ^ 2 • vecDirichletLaplacianL2 n ℓ u)
            (Subtype.ext (imPartL2_apply n ℓ (z t)).symm)
      exact hcomp.congr_deriv hder) hs
  have hz0 : z 0 = (z₀ : ParabolicComplexL2 n ℓ) := S.realOperator_zero_apply z₀_S
  rw [parabolicLyapunov_def, parabolicLyapunov_def]
  have hre' : parabolicRealLyapunov A_mat P₀ ℓ μ s (z s).ofLp.re ≤
      parabolicRealLyapunov A_mat P₀ ℓ μ 0 (z₀ : ParabolicComplexL2 n ℓ).ofLp.re := by
    simpa only [hz0, rePartL2_apply] using hre
  have him' : parabolicRealLyapunov A_mat P₀ ℓ μ s (z s).ofLp.im ≤
      parabolicRealLyapunov A_mat P₀ ℓ μ 0 (z₀ : ParabolicComplexL2 n ℓ).ofLp.im := by
    simpa only [hz0, imPartL2_apply] using him
  exact add_le_add hre' him'

end FlowMonotonicity

/-! ### 4. Asymptotic Stability of the Comparison System `\eqref{CS-1}`–`\eqref{CS-2}` -/

section ComparisonStability

private lemma parabolicLyapunov_jump_le {n : ℕ}
    {A_mat B_mat P₀ G : Matrix (Fin n) (Fin n) ℝ} {ℓ μ θ ρ : ℝ}
    (hG : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪(B_mat + G).toEuclideanLin v, P₀.toEuclideanLin ((B_mat + G).toEuclideanLin v)⟫_ℝ ≤
        ρ * ⟪v, (parabolicMatrixFlow A_mat P₀ ℓ μ θ).toEuclideanLin v⟫_ℝ)
    (w : ParabolicComplexL2 n ℓ) :
    parabolicLyapunov A_mat P₀ ℓ μ 0 (matComplexLpOp ℓ (B_mat + G) w) ≤
      ρ * parabolicLyapunov A_mat P₀ ℓ μ θ w := by
  let μm := volume.restrict (intervalDomain 0 ℓ : Set (EuclideanSpace ℝ (Fin 1)))
  have hreal (v : ParabolicL2Space n ℓ) :
      parabolicRealLyapunov A_mat P₀ ℓ μ 0 (matLpOp ℓ (B_mat + G) v) ≤
        ρ * parabolicRealLyapunov A_mat P₀ ℓ μ θ v := by
    rw [parabolicRealLyapunov_eq_setIntegral, parabolicRealLyapunov_eq_setIntegral,
      parabolicMatrixFlow_zero, ← integral_const_mul]
    have hL : (fun y ↦ ((matLpOp ℓ (B_mat + G) v) y).ofLp ⬝ᵥ
        P₀ *ᵥ ((matLpOp ℓ (B_mat + G) v) y).ofLp) =ᵐ[μm]
        fun y ↦ ⟪(B_mat + G).toEuclideanLin (v y),
          P₀.toEuclideanLin ((B_mat + G).toEuclideanLin (v y))⟫_ℝ := by
      filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (B_mat + G)).coeFn_compLpL v] with y hy
      have hy' : (matLpOp ℓ (B_mat + G) v) y = (B_mat + G).toEuclideanLin (v y) := by
        simpa [matLpOp_def] using hy
      rw [hy', ← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
    have hR : (fun y ↦ ρ * ((v y).ofLp ⬝ᵥ
        (parabolicMatrixFlow A_mat P₀ ℓ μ θ) *ᵥ (v y).ofLp)) =ᵐ[μm]
        fun y ↦ ρ * ⟪v y, (parabolicMatrixFlow A_mat P₀ ℓ μ θ).toEuclideanLin (v y)⟫_ℝ :=
      Eventually.of_forall fun y ↦ by
        dsimp only
        rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    have hint1 : Integrable (fun y ↦ ((matLpOp ℓ (B_mat + G) v) y).ofLp ⬝ᵥ
        P₀ *ᵥ ((matLpOp ℓ (B_mat + G) v) y).ofLp) μm := by
      have hint1_eq :
          (fun y ↦ ((matLpOp ℓ (B_mat + G) v) y).ofLp ⬝ᵥ
            P₀ *ᵥ ((matLpOp ℓ (B_mat + G) v) y).ofLp) =
          fun y ↦ ⟪(matLpOp ℓ (B_mat + G) v) y,
            P₀.toEuclideanLin ((matLpOp ℓ (B_mat + G) v) y)⟫_ℝ :=
        funext fun y ↦ by
          dsimp only; rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      rw [hint1_eq]
      refine (L2.integrable_inner (𝕜 := ℝ) (matLpOp ℓ (B_mat + G) v)
        (matLpOp ℓ P₀ (matLpOp ℓ (B_mat + G) v))).congr ?_
      filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) P₀).coeFn_compLpL
        (matLpOp ℓ (B_mat + G) v)] with y hy
      have hy' : (matLpOp ℓ P₀ (matLpOp ℓ (B_mat + G) v)) y =
          P₀.toEuclideanLin ((matLpOp ℓ (B_mat + G) v) y) := by
        simpa [matLpOp_def] using hy
      rw [hy']
    have hint2 : Integrable (fun y ↦ ρ * ((v y).ofLp ⬝ᵥ
        (parabolicMatrixFlow A_mat P₀ ℓ μ θ) *ᵥ (v y).ofLp)) μm := by
      refine Integrable.const_mul ?_ ρ
      have hint2_eq :
          (fun y ↦ (v y).ofLp ⬝ᵥ (parabolicMatrixFlow A_mat P₀ ℓ μ θ) *ᵥ (v y).ofLp) =
          fun y ↦ ⟪v y, (parabolicMatrixFlow A_mat P₀ ℓ μ θ).toEuclideanLin (v y)⟫_ℝ :=
        funext fun y ↦ by
          dsimp only; rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      rw [hint2_eq]
      refine (L2.integrable_inner (𝕜 := ℝ) v
        (matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ θ) v)).congr ?_
      filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ)
        (parabolicMatrixFlow A_mat P₀ ℓ μ θ)).coeFn_compLpL v] with y hy
      have hy' : (matLpOp ℓ (parabolicMatrixFlow A_mat P₀ ℓ μ θ) v) y =
          (parabolicMatrixFlow A_mat P₀ ℓ μ θ).toEuclideanLin (v y) := by
        simpa [matLpOp_def] using hy
      rw [hy']
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [hL, hR] with y hLy hRy
    rw [hLy, hRy]
    exact hG (v y)
  have h1 := hreal w.ofLp.re
  have h2 := hreal w.ofLp.im
  rw [parabolicLyapunov_def, parabolicLyapunov_def]
  simp only [matComplexLpOp_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
  linarith

/-- Asymptotic stability of the comparison system `\eqref{CS-1}`–`\eqref{CS-2}` on
`ParabolicComplexL2 n ℓ` under `repairedMIneq`. -/
theorem comparison_asympStable_of_repairedMIneq {n : ℕ}
    (A_mat B_mat P₀ : Matrix (Fin n) (Fin n) ℝ) {ℓ μ θ χmax : ℝ}
    {τ : ℕ → ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) (hτ : IsADTSchedule τ θ χmax)
    (hP₀ : P₀.PosDef) (hM : repairedMIneq A_mat B_mat P₀ ℓ μ θ (matOmega B_mat A_mat χmax)) :
    let hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
    let hAB := hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ
    let hwp := hadamardSeriesWellPosed_of_bound hA
      (hasNestedCommutatorBound_parabolicComplexOp A_mat B_mat hℓ hμ)
    IsImpulsiveAsympStable (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA)
      (comparisonJumpSeq (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ)
        hA hAB hwp τ θ χmax)
      (jumpPreservesDomain_comparisonJumpSeq (parabolicComplexOp A_mat ℓ μ)
        (parabolicJumpComplexOp B_mat ℓ) hA hAB hwp τ θ χmax)
      (periodicSchedule θ) (tendsto_periodicSchedule hτ.theta_pos) := by
  intro hA hAB hwp
  set A := parabolicComplexOp A_mat ℓ μ
  set B := parabolicJumpComplexOp B_mat ℓ
  set S := semigroupOfPazy A hA
  set J_CS := comparisonJumpSeq A B hA hAB hwp τ θ χmax
  set hJ_CS := jumpPreservesDomain_comparisonJumpSeq A B hA hAB hwp τ θ χmax
  set ω := matOmega B_mat A_mat χmax
  have hω_nn : 0 ≤ ω := matOmega_nonneg B_mat A_mat hτ.chiMax_nonneg
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hG_contr⟩ :=
    exists_uniform_rho_of_repairedMIneq hP₀ hω_nn hM
  obtain ⟨cLo, cHi, hcLo_pos, hcHi_pos, hcoer⟩ :=
    exists_coercivity_parabolicLyapunov A_mat hP₀
  have hstep_post (z₀ : S.domain) (k : ℕ) :
      parabolicLyapunov A_mat P₀ ℓ μ 0
          (tvImpulsivePostJump S J_CS hJ_CS (periodicSchedule θ) z₀ k :
            ParabolicComplexL2 n ℓ) ≤
        ρ ^ k * parabolicLyapunov A_mat P₀ ℓ μ 0 (z₀ : ParabolicComplexL2 n ℓ) := by
    induction k with
    | zero => simp [tvImpulsivePostJump_zero]
    | succ k ih =>
      rw [tvImpulsivePostJump_succ, periodicSchedule_step]
      set zk := tvImpulsivePostJump S J_CS hJ_CS (periodicSchedule θ) z₀ k
      set wk := S.realOperator θ (zk : ParabolicComplexL2 n ℓ)
      have hJ_eq : J_CS k ⟨wk, (hJ_CS.apply k (S.realOperator_mem_domain zk.2)).1⟩ =
          matComplexLpOp ℓ (B_mat + hadamardMatrixTail B_mat A_mat
            (χmax + chiSeq τ θ (k + 2))) wk := by
        rw [LinearPMap.congr_fun (comparisonJumpSeq_def A B hA hAB hwp τ θ χmax k)
          (hJ_CS.apply k (S.realOperator_mem_domain zk.2)).1
          ((hadamardSeriesOp_domain A B hA hAB _ _).symm ▸
            S.realOperator_mem_domain zk.2)]
        exact hadamardSeriesOp_parabolicComplexOp_apply A_mat B_mat hℓ hμ _ _
      have hs_bd : |χmax + chiSeq τ θ (k + 2)| ≤ 2 * χmax := by
        have h1 := abs_le.mp (hτ.abs_chiSeq_le (k + 2))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hG_bd : matL2Norm (hadamardMatrixTail B_mat A_mat (χmax + chiSeq τ θ (k + 2))) ≤ ω :=
        norm_hadamardMatrixTail_le B_mat A_mat hs_bd
      have hjump := parabolicLyapunov_jump_le
        (hG_contr (hadamardMatrixTail B_mat A_mat (χmax + chiSeq τ θ (k + 2))) hG_bd) wk
      have hzk_A : (zk : ParabolicComplexL2 n ℓ) ∈ A.domain :=
        (mem_semigroupOfPazy_domain_iff A hA _).mp zk.2
      have hflow := parabolicLyapunov_semigroup_le A_mat hP₀ hℓ hμ hτ.theta_pos
        ⟨(zk : ParabolicComplexL2 n ℓ), hzk_A⟩ ⟨hτ.theta_pos.le, le_rfl⟩
      rw [hJ_eq]
      calc parabolicLyapunov A_mat P₀ ℓ μ 0
              (matComplexLpOp ℓ (B_mat + hadamardMatrixTail B_mat A_mat
                (χmax + chiSeq τ θ (k + 2))) wk)
          ≤ ρ * parabolicLyapunov A_mat P₀ ℓ μ θ wk := hjump
        _ ≤ ρ * parabolicLyapunov A_mat P₀ ℓ μ 0 (zk : ParabolicComplexL2 n ℓ) :=
            mul_le_mul_of_nonneg_left hflow hρ0
        _ ≤ ρ * (ρ ^ k * parabolicLyapunov A_mat P₀ ℓ μ 0 (z₀ : ParabolicComplexL2 n ℓ)) :=
            mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * parabolicLyapunov A_mat P₀ ℓ μ 0 (z₀ : ParabolicComplexL2 n ℓ) := by
            rw [pow_succ']; ring
  have hsol_bd (z₀ : S.domain) {t : ℝ} (ht : 0 ≤ t) :
      ∃ k : ℕ, (t = 0 → k = 0) ∧ (0 < t → (k : ℝ) * θ < t ∧ t ≤ ((k : ℝ) + 1) * θ) ∧
        cLo * ‖tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
          (tendsto_periodicSchedule hτ.theta_pos) z₀ t‖ ^ 2 ≤
          ρ ^ k * (cHi * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ ^ 2) := by
    have hV0 : parabolicLyapunov A_mat P₀ ℓ μ 0 (z₀ : ParabolicComplexL2 n ℓ) ≤
        cHi * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ ^ 2 :=
      (hcoer 0 ⟨le_rfl, hτ.theta_pos.le⟩ (z₀ : ParabolicComplexL2 n ℓ)).2
    rcases ht.eq_or_lt with rfl | ht_pos
    · refine ⟨0, fun _ ↦ rfl, fun h0 ↦ absurd rfl h0.ne', ?_⟩
      have hz0_sol : tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
          (tendsto_periodicSchedule hτ.theta_pos) z₀ 0 = (z₀ : ParabolicComplexL2 n ℓ) := by
        have h := tvImpulsiveSol_apply_tau_zero S J_CS hJ_CS (periodicSchedule θ)
          (tendsto_periodicSchedule hτ.theta_pos) z₀
        rwa [periodicSchedule_zero] at h
      rw [hz0_sol, pow_zero, one_mul]
      exact (hcoer 0 ⟨le_rfl, hτ.theta_pos.le⟩ _).1.trans hV0
    · let τp := periodicSchedule θ
      have hτp_mono : StrictMono τp := strictMono_periodicSchedule hτ.theta_pos
      have hτp_top : Tendsto τp atTop atTop := tendsto_periodicSchedule hτ.theta_pos
      let k := impulseIdx hτp_top t
      have hlt : τp k < t := tau_impulseIdx_lt hτp_top (by simpa [τp] using ht_pos)
      have hle : t ≤ τp (k + 1) := le_tau_impulseIdx_succ hτp_top t
      have hsub : t - τp k ∈ Set.Icc (0 : ℝ) θ := by
        simp only [τp, periodicSchedule_def, Nat.cast_add, Nat.cast_one] at hlt hle ⊢
        exact ⟨by linarith, by linarith⟩
      refine ⟨k, fun h0 ↦ absurd h0 ht_pos.ne', fun _ ↦
        ⟨by simpa [τp, periodicSchedule_def] using hlt,
          by simpa [τp, periodicSchedule_def, Nat.cast_add, Nat.cast_one] using hle⟩, ?_⟩
      rw [tvImpulsiveSol_apply_Ioc S J_CS hJ_CS hτp_mono hτp_top z₀ hlt hle]
      set zk := tvImpulsivePostJump S J_CS hJ_CS τp z₀ k
      have hzk_A : (zk : ParabolicComplexL2 n ℓ) ∈ A.domain :=
        (mem_semigroupOfPazy_domain_iff A hA _).mp zk.2
      have h1 := (hcoer (t - τp k) hsub (S.realOperator (t - τp k) (zk : ParabolicComplexL2 n ℓ))).1
      have h2 := parabolicLyapunov_semigroup_le A_mat hP₀ hℓ hμ hτ.theta_pos
        ⟨(zk : ParabolicComplexL2 n ℓ), hzk_A⟩ hsub
      have h3 := hstep_post z₀ k
      exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_left hV0 (pow_nonneg hρ0 k))))
  rw [isImpulsiveAsympStable_iff, isImpulsiveLyapStable_iff, isImpulsiveAttractive_iff]
  refine ⟨?_, ?_⟩
  · intro ε hε
    let K : ℝ := Real.sqrt (cHi / cLo) + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK_pos, fun z₀ hz₀ t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by simpa using ht
    obtain ⟨k, _, _, hbd⟩ := hsol_bd z₀ ht0
    have hρk : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1.le
    have hV_nonneg : 0 ≤ cHi * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ ^ 2 := by positivity
    have hsq : ‖tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
        (tendsto_periodicSchedule hτ.theta_pos) z₀ t‖ ^ 2 ≤
        (cHi / cLo) * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ ^ 2 := by
      have h1 := hbd.trans (mul_le_of_le_one_left hV_nonneg hρk)
      rw [mul_comm (cHi / cLo), ← mul_div_assoc, le_div_iff₀ hcLo_pos]
      linarith
    have hnorm : ‖tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
        (tendsto_periodicSchedule hτ.theta_pos) z₀ t‖ ≤
        Real.sqrt (cHi / cLo) * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ := by
      have hsq' : ‖tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
          (tendsto_periodicSchedule hτ.theta_pos) z₀ t‖ ^ 2 ≤
          (Real.sqrt (cHi / cLo) * ‖(z₀ : ParabolicComplexL2 n ℓ)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hcHi_pos.le hcLo_pos.le)]
        exact hsq
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
    calc ‖tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
            (tendsto_periodicSchedule hτ.theta_pos) z₀ t‖
        ≤ Real.sqrt (cHi / cLo) * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ := hnorm
      _ ≤ K * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hz₀ hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  · intro z₀
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M₀ : ℝ := (cHi / cLo) * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ ^ 2 + 1
    have hM₀_pos : 0 < M₀ := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
      (ε ^ 2 / M₀) (div_pos (sq_pos_of_pos hε) hM₀_pos)
    refine ⟨((N + 1 : ℕ) : ℝ) * θ + 1, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := by nlinarith [hτ.theta_pos]
    obtain ⟨k, _, hIoc, hbd⟩ := hsol_bd z₀ ht_pos.le
    have hk_lt := hIoc ht_pos
    have hkN : N ≤ k := by
      have h1 : ((N + 1 : ℕ) : ℝ) * θ < ((k : ℝ) + 1) * θ := by
        linarith [hk_lt.2]
      have h2 : ((N + 1 : ℕ) : ℝ) < (k : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hτ.theta_pos.le
      have h3 : (N : ℝ) + 1 < (k : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using h2
      exact_mod_cast (by linarith : (N : ℝ) < (k : ℝ)).le
    have hρ_lt : ρ ^ k < ε ^ 2 / M₀ := by
      have hd := hN k hkN
      rwa [dist_zero_right, Real.norm_of_nonneg (pow_nonneg hρ0 k)] at hd
    have hsq_lt : ‖tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
        (tendsto_periodicSchedule hτ.theta_pos) z₀ t‖ ^ 2 < ε ^ 2 := by
      have h1 : cLo * ‖tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
          (tendsto_periodicSchedule hτ.theta_pos) z₀ t‖ ^ 2 ≤
          ρ ^ k * (cHi * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ ^ 2) := hbd
      have h2 : ‖tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
          (tendsto_periodicSchedule hτ.theta_pos) z₀ t‖ ^ 2 ≤ ρ ^ k * M₀ := by
        have h1' : ‖tvImpulsiveSol S J_CS hJ_CS (periodicSchedule θ)
            (tendsto_periodicSchedule hτ.theta_pos) z₀ t‖ ^ 2 ≤
            ρ ^ k * ((cHi / cLo) * ‖(z₀ : ParabolicComplexL2 n ℓ)‖ ^ 2) :=
          ((le_div_iff₀' hcLo_pos).mpr h1).trans_eq (by ring)
        exact h1'.trans (mul_le_mul_of_nonneg_left (by dsimp only [M₀]; linarith)
          (pow_nonneg hρ0 k))
      exact h2.trans_lt ((mul_lt_mul_of_pos_right hρ_lt hM₀_pos).trans_eq
        (div_mul_cancel₀ (ε ^ 2) hM₀_pos.ne'))
    rw [dist_zero_right]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt

end ComparisonStability

end Papers.arxiv_2308_05615
end
