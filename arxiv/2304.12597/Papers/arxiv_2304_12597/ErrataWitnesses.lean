module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Davide Palitta, "A New
   ParaDiag Time-Parallel Time Integration Method", arXiv:2304.12597,
   https://arxiv.org/abs/2304.12597, DOI: https://doi.org/10.1137/23m1568028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12597.FourierDFT
public import Papers.arxiv_2304_12597.ParaDiagSMW
public import Papers.arxiv_2304_12597.InnerSpectral
public import Papers.arxiv_2304_12597.AlphaAcceleration
public import Papers.arxiv_2304_12597.HigherOrderBDF

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses and Compiling Source-Errata Counterexamples

Non-vacuity joint-hypothesis witnesses on genuinely non-diagonal SPD matrices (`heat2DKFin 2`
for backward Euler and BDF2) together with compiling counterexamples for the mathematical errata
documented in `README.md#formalization-notes` across Sections 2, 4, 5, and the Appendix of
`paper_revisionI.tex`. (Section 3 errata witnesses live in
`Papers/arxiv-2304.12597/KrylovGalerkin.lean`.)

## Main declarations

- `heat2D_fin_two_non_vacuity_witness`: non-diagonal `4 × 4` SPD stiffness matrix `heat2DKFin 2`
  at `ℓ = 3, τ = 1` jointly verifying `PosDef`, `shiftedBlock` invertibility, `J₃.PosDef`,
  `paradiag_smw_exact_real`, and `κ₂(J₃) ≤ 19 / 18`.
- `bdf2_heat2D_non_vacuity_witness`: Section 5 BDF2 (`s = 2, ℓ = 3, m = 1, n = 4`) witness on
  `heat2DKFin 2` jointly verifying `bdfSubdiagOp_eq_circulant_sub`, `IsBlockArnoldiRel` with
  `t_next = -9 • 1 ≠ 0`, `bdfP` invertibility, and `blockProj_galerkin_iff`.
- `erratum_sec2_discrete_prob_II_counterexample`, `erratum_sec4_u2_sign_counterexample`,
  `erratum_sec4_innersystem_alpha_counterexample`, `erratum_sec5_bdfAlphaMat_row2_counterexample`,
  `erratum_sec5_bdfSubdiag_gt_counterexample`, `erratum_sec5_dft_order_counterexample`,
  `erratum_sec5_gamma_missing_transpose_counterexample`,
  `erratum_sec5_blockshifted_tau_beta_counterexample`,
  `erratum_appendix_re_inv_formula_counterexample`,
  `erratum_appendix_w_hat_min_bound_counterexample`,
  `erratum_appendix_denom_sum_lower_bound_counterexample`,
  `erratum_appendix_cond_ratio_step_counterexample`.
-/

public section

namespace Papers.arxiv_2304_12597

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ### 1. Non-Vacuity Intended-Domain Witnesses (`heat2DKFin 2`, `4 × 4` Non-Diagonal SPD) -/

private lemma heat2DKFin_two_eq :
    heat2DKFin 2 = !![36, -9, -9, 0; -9, 36, 0, -9; -9, 0, 36, -9; 0, -9, -9, 36] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [heat2DKFin_apply, heat2DK_apply, Matrix.dirichletLaplacian1D_apply,
      Matrix.poissonTridiag_apply, finProdFinEquiv, Fin.modNat, Fin.divNat] <;> norm_num

/-- Non-vacuity witness on the genuinely non-diagonal `4 × 4` 2D Dirichlet heat stiffness matrix
`K = heat2DKFin 2` with `ℓ = 3` and `τ = 1`: all standing hypotheses of Sections 2–3 and
Theorem `th:alg_galerkin` hold jointly, yielding a unique nonzero real solution and
`κ₂(J₃) ≤ 19 / 18`. -/
theorem heat2D_fin_two_non_vacuity_witness :
    let K := heat2DKFin 2
    let R := beRhs (fun a : Fin 4 ↦ if a = 0 then 1 else 0) (fun (_ : Fin 3) (_ : Fin 4) ↦ 0) 1
    K.PosDef ∧ K ≠ Matrix.diagonal (fun a : Fin 4 ↦ K a a) ∧
      (∀ i : Fin 3, IsUnit (shiftedBlock K 1 3 i)) ∧
      (innerOperator K 1 3).PosDef ∧
      (heat2DK_posDef 2).isHermitian.isSymm.minEigenvalue = 18 ∧
      (innerOperator K 1 3).l2CondNumber ≤ 19 / 18 ∧
      ∃ U : Matrix (Fin 4) (Fin 3) ℝ, U ≠ 0 ∧
        (1 + (1 : ℝ) • K) * U - U * (Matrix.subdiagShift 3 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = R := by
  dsimp only; set K := heat2DKFin 2
  set R := beRhs (fun a : Fin 4 ↦ if a = 0 then 1 else 0) (fun (_ : Fin 3) (_ : Fin 4) ↦ 0) 1
  have hK : K.PosDef := heat2DKFin_posDef 2
  have hnonDiag : K ≠ Matrix.diagonal (fun a : Fin 4 ↦ K a a) := by
    intro heq
    have h01 := congrFun (congrFun heq (finProdFinEquiv (0, 0))) (finProdFinEquiv (0, 1))
    simp [K, heat2DKFin_apply, heat2DK_apply, Matrix.dirichletLaplacian1D_apply,
      Matrix.poissonTridiag_apply] at h01
    norm_num at h01
  have hP : ∀ i : Fin 3, IsUnit (shiftedBlock K 1 3 i) := isUnit_shiftedBlock_of_posDef hK one_pos
  have hJ : (innerOperator K 1 3).PosDef := innerOperator_posDef hK one_pos
  have hmin : (heat2DK_posDef 2).isHermitian.isSymm.minEigenvalue = 18 := by
    rw [heat2DK_minEigenvalue 2 (by omega)]
    rw [show Real.pi / (2 * (((2 : ℕ) : ℝ) + 1)) = Real.pi / 6 by norm_num, Real.sin_pi_div_six]
    norm_num
  have hbound : (innerOperator K 1 3).l2CondNumber ≤ 19 / 18 := by
    have hle := heat2D_innerOperator_l2CondNumber_le (n := 2) (ℓ := 3) (by omega) one_pos
    rw [show Real.pi / (2 * (((2 : ℕ) : ℝ) + 1)) = Real.pi / 6 by norm_num,
      Real.sin_pi_div_six] at hle
    linarith
  have hJdet := (innerOperator K 1 3).isUnit_iff_isUnit_det.mp hJ.isUnit
  have hx : innerOperator K 1 3 *ᵥ
      ((innerOperator K 1 3)⁻¹ *ᵥ paradiagInnerRhs (paradiagStepL K 1 R)) =
      paradiagInnerRhs (paradiagStepL K 1 R) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJdet, Matrix.one_mulVec]
  obtain ⟨_, hsol, _⟩ := paradiag_smw_exact_real K 1 R hP hJ.isUnit hx
  refine ⟨hK, hnonDiag, hP, hJ, hmin, hbound, _, fun h0 ↦ ?_, hsol⟩
  rw [h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hsol
  have hR00 := congrFun (congrFun hsol 0) 0
  simp [R] at hR00

private lemma paradiagEig_three_re :
    (paradiagEig 3 1).re = -1 / 2 ∧ (paradiagEig 3 2).re = -1 / 2 := by
  have hpi0 : paradiagEig 3 0 = 1 := paradiagEig_zero 3
  have hsum : (∑ j : Fin 3, paradiagEig 3 j) = 0 := by
    simpa [pow_one] using sum_paradiagEig_pow (ℓ := 3) 1
  have hstar : paradiagEig 3 2 = star (paradiagEig 3 1) := by rw [star_paradiagEig]; rfl
  rw [Fin.sum_univ_three, hpi0, hstar] at hsum
  have hsumRe := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
    Complex.zero_re] at hsumRe
  have hre1 : (paradiagEig 3 1).re = -1 / 2 := by linarith
  have hre2 : (paradiagEig 3 2).re = -1 / 2 := by
    rw [hstar, Complex.star_def, Complex.conj_re, hre1]
  exact ⟨hre1, hre2⟩

private lemma bdf2_eig_re_le_one {i : Fin 3} : (bdfEig 3 2 (bdfTabAlpha 2) i).re ≤ 1 := by
  obtain ⟨hre1, hre2⟩ := paradiagEig_three_re
  have hpi0 : paradiagEig 3 0 = 1 := paradiagEig_zero 3
  have hp1 : (paradiagEig 3 1) ^ 2 = paradiagEig 3 2 := by
    rw [paradiagEig_eq_omega_pow, paradiagEig_eq_omega_pow, ← pow_mul, Fin.val_one, one_mul,
      Fin.val_two]
  have hp2 : (paradiagEig 3 2) ^ 2 = paradiagEig 3 1 := by
    rw [paradiagEig_eq_omega_pow, paradiagEig_eq_omega_pow, ← pow_mul]
    have hpow3 : (paradiagOmega 3) ^ 3 = 1 := by
      simpa [paradiagEig_eq_omega_pow] using paradiagEig_pow_eq_one (ℓ := 3) 1
    calc (paradiagOmega 3) ^ ((2 : Fin 3).1 * 2) = (paradiagOmega 3) ^ 3 * paradiagOmega 3 := by
          simp; ring
      _ = paradiagOmega 3 := by rw [hpow3, one_mul]
      _ = (paradiagOmega 3) ^ (1 : Fin 3).1 := by simp
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [bdfEig_def, hIcc, Finset.sum_pair (by norm_num)]
  simp only [pow_one, bdfTabAlpha_def]
  fin_cases i
  · simp [hpi0]; norm_num
  · dsimp only
    rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, hp1]
    simp [hre1, hre2]; norm_num
  · dsimp only
    rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, hp2]
    simp [hre1, hre2]; norm_num

private lemma isUnit_bdfBlockOp_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {τ β : ℝ} (hτβ : 0 < τ * β) {z : ℂ} (hz : z.re ≤ 1) : IsUnit (bdfBlockOp τ β A z) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
  by_contra hne
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
  have h0 : bdfBlockOp τ β A z *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hpos : 0 < (star (u - v) ⬝ᵥ (bdfBlockOp τ β A z *ᵥ (u - v))).re := by
    have hHerm : (A.map Complex.ofReal).IsHermitian := by
      ext a b; simp [Matrix.conjTranspose_apply, hA.isHermitian.isSymm.apply b a]
    have hAC : (A.map Complex.ofReal).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun w hw ↦ ?_
      have hre : 0 < (star w ⬝ᵥ (A.map Complex.ofReal *ᵥ w)).re := by
        let xr : Fin m → ℝ := fun a ↦ (w a).re
        let xi : Fin m → ℝ := fun a ↦ (w a).im
        have hdot : (star w ⬝ᵥ (A.map Complex.ofReal *ᵥ w)).re =
            xr ⬝ᵥ (A *ᵥ xr) + xi ⬝ᵥ (A *ᵥ xi) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
            Complex.re_sum, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [xr, xi, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        have hx : xr ≠ 0 ∨ xi ≠ 0 := by
          by_contra hc; rw [not_or, not_ne_iff, not_ne_iff] at hc; apply hw; ext a
          exact Complex.ext (congrFun hc.1 a) (congrFun hc.2 a)
        have h0r : 0 ≤ xr ⬝ᵥ (A *ᵥ xr) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg xr
        have h0i : 0 ≤ xi ⬝ᵥ (A *ᵥ xi) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg xi
        rw [hdot]; rcases hx with h | h
        · have hp : 0 < xr ⬝ᵥ (A *ᵥ xr) := by simpa using hA.dotProduct_mulVec_pos h
          linarith
        · have hp : 0 < xi ⬝ᵥ (A *ᵥ xi) := by simpa using hA.dotProduct_mulVec_pos h
          linarith
      have him : (star w ⬝ᵥ (A.map Complex.ofReal *ᵥ w)).im = 0 := by
        have hsum : (star w ⬝ᵥ (A.map Complex.ofReal *ᵥ w)).im =
            ∑ a : Fin m, ∑ b : Fin m, A a b * ((w a).re * (w b).im - (w a).im * (w b).re) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
            Complex.im_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        have hswap : (∑ a : Fin m, ∑ b : Fin m,
              A a b * ((w a).re * (w b).im - (w a).im * (w b).re)) =
            -(∑ a : Fin m, ∑ b : Fin m,
              A a b * ((w a).re * (w b).im - (w a).im * (w b).re)) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hA.isHermitian.isSymm.apply b a]; ring
        linarith
      exact Complex.pos_iff.mpr ⟨hre, him.symm⟩
    have hsplit : (star (u - v) ⬝ᵥ (bdfBlockOp τ β A z *ᵥ (u - v))).re =
        ((1 - z) * (star (u - v) ⬝ᵥ (u - v))).re +
          (((τ * β : ℝ) : ℂ) * (star (u - v) ⬝ᵥ (A.map Complex.ofReal *ᵥ (u - v)))).re := by
      rw [bdfBlockOp_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, Complex.add_re]
    have hzz : star (u - v) ⬝ᵥ (u - v) = ((∑ a : Fin m, ‖(u - v) a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum]
      push_cast; rfl
    have h1 : 0 ≤ ((1 - z) * (star (u - v) ⬝ᵥ (u - v))).re := by
      rw [hzz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.sub_re, Complex.one_re]
      exact mul_nonneg (sub_nonneg.mpr hz) (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
    have hApos : 0 < (star (u - v) ⬝ᵥ (A.map Complex.ofReal *ᵥ (u - v))).re :=
      (Complex.pos_iff.mp (hAC.dotProduct_mulVec_pos hsub)).1
    have h2 : 0 < (((τ * β : ℝ) : ℂ) * (star (u - v) ⬝ᵥ (A.map Complex.ofReal *ᵥ (u - v)))).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hτβ hApos
    linarith
  rw [h0, dotProduct_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Section 5 BDF2 non-vacuity witness (`s = 2, ℓ = 3, m = 1, n = 4`) on `K = heat2DKFin 2`,
`τ = 1`, `β = bdfTabBeta 2 = 2/3`: jointly verifies `bdfSubdiagOp_eq_circulant_sub`, block
Arnoldi `IsBlockArnoldiRel` with nonzero `t_next = -9 • 1`, `bdfP` and shifted block
invertibility, and the repaired block projection `blockProj_galerkin_iff`. -/
theorem bdf2_heat2D_non_vacuity_witness :
    let K := heat2DKFin 2
    let V₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun a j ↦ if (a : ℕ) = (j : ℕ) then 1 else 0
    let V_next : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun a j ↦ if (a : ℕ) = (j : ℕ) + 2 then 1 else 0
    let T₁ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := !![36, -9; -9, 36]
    let t_next : Matrix (Fin 2) (Fin 2) ℝ := (-9 : ℝ) • 1
    let β := bdfTabBeta 2
    let α := bdfTabAlpha 2
    bdfSubdiagOp 3 2 α = bdfCirculantOp 3 2 α - bdfTopEmb 3 2 * bdfAlphaMat 2 α * (bdfBotEmb 3 2)ᵀ ∧
      IsBlockArnoldiRel (s := 2) (m := 1) K V₁ T₁ V_next t_next ∧ t_next ≠ 0 ∧
      (∀ i : Fin 3, IsUnit (bdfBlockOp 1 β K (bdfEig 3 2 α i))) ∧
      (∀ i : Fin 3, IsUnit (bdfBlockOp 1 β T₁ (bdfEig 3 2 α i))) ∧
      IsUnit (bdfP 3 2 α 1 β K) ∧
      ∀ (y₁ : Fin 2 × Fin 2 → ℂ),
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (V₁.map Complex.ofReal)ᵀ) *ᵥ
            (bdfInnerOperator 3 2 α 1 β K *ᵥ ((1 ⊗ₖ V₁.map Complex.ofReal) *ᵥ y₁) -
              (V₁.map Complex.ofReal).vec) = 0 ↔
          (1 + blockProjT_m 3 2 4 1 α 1 β K V₁ V_next T₁ t_next) *ᵥ y₁ =
            (blockSelector ℂ 1 2 0 * (1 : Matrix (Fin 2) (Fin 2) ℂ)).vec) := by
  dsimp only
  set K := heat2DKFin 2
  set V₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun a j ↦ if (a : ℕ) = (j : ℕ) then 1 else 0
  set V_next : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun a j ↦ if (a : ℕ) = (j : ℕ) + 2 then 1 else 0
  set T₁ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := !![36, -9; -9, 36]
  set t_next : Matrix (Fin 2) (Fin 2) ℝ := (-9 : ℝ) • 1
  set β := bdfTabBeta 2; set α := bdfTabAlpha 2
  have hsplit := bdfSubdiagOp_eq_circulant_sub (ℓ := 3) (s := 2) (by omega) α
  have hArn : IsBlockArnoldiRel (n := 4) (s := 2) (m := 1) K V₁ T₁ V_next t_next := by
    rw [isBlockArnoldiRel_def]; refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [V₁, Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [V₁, V_next, Matrix.mul_apply, Fin.sum_univ_four]
    · have hsel : blockSelector ℝ 1 2 ⟨1 - 1, Nat.sub_lt (NeZero.pos 1) one_pos⟩ = 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      rw [hsel, Matrix.transpose_one, Matrix.mul_one, show K = heat2DKFin 2 from rfl,
        heat2DKFin_two_eq]
      ext a j; fin_cases a <;> fin_cases j <;>
        simp [V₁, V_next, T₁, t_next, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  have hT_pos : T₁.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
      fun x hx ↦ ?_
    have hneq : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hc; rw [not_or, not_ne_iff, not_ne_iff] at hc
      exact hx (funext fun i ↦ by fin_cases i; exacts [hc.1, hc.2])
    have hdot : star x ⬝ᵥ (T₁ *ᵥ x) =
        27 * x 0 ^ 2 + 27 * x 1 ^ 2 + 9 * (x 0 - x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, T₁, Fin.sum_univ_two]; ring
    rw [hdot]; rcases hneq with h0 | h1
    · positivity
    · positivity
  have hβ : (0 : ℝ) < 1 * β := by norm_num [β, bdfTabBeta_def]
  have hK_unit : ∀ i : Fin 3, IsUnit (bdfBlockOp 1 β K (bdfEig 3 2 α i)) := fun i ↦
    isUnit_bdfBlockOp_of_posDef (heat2DKFin_posDef 2) hβ bdf2_eig_re_le_one
  have hT_unit : ∀ i : Fin 3, IsUnit (bdfBlockOp 1 β T₁ (bdfEig 3 2 α i)) := fun i ↦
    isUnit_bdfBlockOp_of_posDef hT_pos hβ bdf2_eig_re_le_one
  have hP_unit : IsUnit (bdfP 3 2 α 1 β K) := (isUnit_bdfP_iff 3 2 α 1 β K).mpr hK_unit
  have ht_ne : t_next ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [t_next] at h00
  have hV₁ : V₁ * blockSelector ℝ 1 2 0 = V₁ := by
    have hsel : blockSelector ℝ 1 2 0 = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hsel, Matrix.mul_one]
  refine ⟨hsplit, hArn, ht_ne, hK_unit, hT_unit, hP_unit, fun y₁ ↦ ?_⟩
  exact blockProj_galerkin_iff 3 2 4 1 α 1 β hArn hK_unit hT_unit hV₁ (Matrix.mul_one _).symm y₁

/-! ### 2. Compiling Counterexamples for Sections 2, 4, 5, and Appendix Errata -/

/-- Section 2, line 218 (`\label{eq:discrete_prob_II}`): omitting `\tau` on `\mathbf{f}_j` fails
for `n = 1, ℓ = 2, K = 1, τ = 2, u₀ = 0, f = 1`. -/
theorem erratum_sec2_discrete_prob_II_counterexample :
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2 / 3, 8 / 9]]
    let u0 : Fin 1 → ℝ := fun _ ↦ 0
    let f : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    (1 + (2 : ℝ) • K) * U - U * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
        beRhs u0 f 2 ∧
      (1 + (2 : ℝ) • K) * U - U * (Matrix.twistedShift 2 (1 : ℝ))ᵀ +
          U * Matrix.vecMulVec (Pi.single (1 : Fin 2) (1 : ℝ)) (Pi.single (0 : Fin 2) (1 : ℝ)) ≠
        beRhs u0 f 1 := by
  dsimp only
  set K : Matrix (Fin 1) (Fin 1) ℝ := 1
  set U : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2 / 3, 8 / 9]]
  set u0 : Fin 1 → ℝ := fun _ ↦ 0
  set f : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hsol : (1 + (2 : ℝ) • K) * U - U * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      beRhs u0 f 2 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [K, U, u0, f, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        TauCeti.superdiagonalShift_apply] <;> norm_num
  refine ⟨hsol, fun hbad ↦ ?_⟩
  have hsplit := beAllAtOnce_circulant_rankOne K U (2 : ℝ) (ℓ := 2)
  rw [hsol] at hsplit
  have he1 : (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) one_pos⟩ : Fin 2) = 1 := rfl
  rw [he1] at hsplit
  rw [← hsplit] at hbad
  have h00 := congrFun (congrFun hbad 0) 0
  simp [u0, f] at h00

/-- Section 4, line 673: omitting the leading minus sign on `U₂` in `U = U₁ + U₂` fails to solve
the all-at-once backward Euler system (`n = 1, ℓ = 2, K = 1, τ = 1, α = 1/4, R = [1, 0]`). -/
theorem erratum_sec4_u2_sign_counterexample :
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R := beRhs (fun _ : Fin 1 ↦ (1 : ℝ)) (fun (_ : Fin 2) (_ : Fin 1) ↦ (0 : ℝ)) 1
    let L := alphaStepL K 1 (1 / 4) R
    let x := (alphaInnerOperator K 1 2 (1 / 4))⁻¹ *ᵥ alphaInnerRhs L
    let W := alphaStepW K 1 2 (1 / 4) x
    let U₁ := alphaU1 L (1 / 4)
    let U₂ := alphaU2 W (1 / 4)
    (1 + (1 : ℂ) • K.map Complex.ofReal) * (U₁ + U₂) -
        (U₁ + U₂) * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = R.map Complex.ofReal ∧
      (1 + (1 : ℂ) • K.map Complex.ofReal) * (U₁ - U₂) -
        (U₁ - U₂) * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ ≠ R.map Complex.ofReal := by
  dsimp only
  set K : Matrix (Fin 1) (Fin 1) ℝ := 1
  set R := beRhs (fun _ : Fin 1 ↦ (1 : ℝ)) (fun (_ : Fin 2) (_ : Fin 1) ↦ (0 : ℝ)) 1
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hsqrt : (1 / 4 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpi1 : paradiagEig 2 1 = -1 := by
    rw [paradiagEig_def, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show -2 * (Real.pi : ℂ) * Complex.I / 2 = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hB : ∀ i : Fin 2, alphaShiftedBlock K 1 2 (1 / 4) i =
      Matrix.diagonal (fun _ : Fin 1 ↦ if i = 0 then (3 / 2 : ℂ) else (5 / 2 : ℂ)) := fun i ↦ by
    ext a b; fin_cases a; fin_cases b
    fin_cases i <;> simp [alphaShiftedBlock_apply, alphaEig_def, K, hpi1] <;> norm_num
  have hP : ∀ i : Fin 2, IsUnit (alphaShiftedBlock K 1 2 (1 / 4) i) := fun i ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, hB i, Matrix.det_diagonal]
    fin_cases i <;> norm_num
  have hBinv : ∀ i : Fin 2, (alphaShiftedBlock K 1 2 (1 / 4) i)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ if i = 0 then (2 / 3 : ℂ) else (2 / 5 : ℂ)) := fun i ↦ by
    refine Matrix.inv_eq_right_inv ?_; rw [hB i, Matrix.diagonal_mul_diagonal]
    ext a b; fin_cases a; fin_cases b; fin_cases i <;> simp
  have hJ_eq : alphaInnerOperator K 1 2 (1 / 4) = Matrix.diagonal ![16 / 15] := by
    rw [alphaInnerOperator_def, hsqrt, Fin.sum_univ_two, paradiagGamma_def, paradiagGamma_def,
      paradiagEig_zero, hpi1, hBinv 0, hBinv 1]
    ext a b; fin_cases a; fin_cases b; simp; norm_num
  have hJ : IsUnit (alphaInnerOperator K 1 2 (1 / 4)) := by
    rw [Matrix.isUnit_iff_isUnit_det, hJ_eq, Matrix.det_diagonal]; norm_num
  have hJdet := (alphaInnerOperator K 1 2 (1 / 4)).isUnit_iff_isUnit_det.mp hJ
  have hx : alphaInnerOperator K 1 2 (1 / 4) *ᵥ ((alphaInnerOperator K 1 2 (1 / 4))⁻¹ *ᵥ
      alphaInnerRhs (alphaStepL K 1 (1 / 4) R)) = alphaInnerRhs (alphaStepL K 1 (1 / 4) R) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJdet, Matrix.one_mulVec]
  obtain ⟨hsol, _⟩ := alpha_paradiag_exact K 1 hα R hP hJ hx
  rw [alphaReconU_eq_alphaU1_add_alphaU2, Complex.ofReal_one] at hsol
  refine ⟨hsol, fun hbad ↦ ?_⟩
  set L := alphaStepL K 1 (1 / 4) R
  set x := (alphaInnerOperator K 1 2 (1 / 4))⁻¹ *ᵥ alphaInnerRhs L
  set W := alphaStepW K 1 2 (1 / 4) x
  set U₁ := alphaU1 L (1 / 4); set U₂ := alphaU2 W (1 / 4)
  have h2 : (U₁ + U₂) - (U₁ - U₂) = (2 : ℂ) • U₂ := by
    ext a j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsub : (1 + (1 : ℂ) • K.map Complex.ofReal) * ((2 : ℂ) • U₂) -
      ((2 : ℂ) • U₂) * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = 0 := by
    calc (1 + (1 : ℂ) • K.map Complex.ofReal) * ((2 : ℂ) • U₂) -
          ((2 : ℂ) • U₂) * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
        = ((1 + (1 : ℂ) • K.map Complex.ofReal) * (U₁ + U₂) -
            (U₁ + U₂) * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) -
          ((1 + (1 : ℂ) • K.map Complex.ofReal) * (U₁ - U₂) -
            (U₁ - U₂) * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) := by
          rw [← h2, Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = 0 := by rw [hsol, hbad, sub_self]
  have hU₂_0 : U₂ = 0 := by
    have h00 : U₂ 0 0 = 0 := by
      simpa [K, Matrix.mul_apply, TauCeti.superdiagonalShift_apply] using
        congrFun (congrFun hsub 0) 0
    have h01 : U₂ 0 1 = 0 := by
      simpa [K, Matrix.mul_apply, TauCeti.superdiagonalShift_apply, h00] using
        congrFun (congrFun hsub 0) 1
    ext a j; fin_cases a; fin_cases j <;> [exact h00; exact h01]
  rw [hU₂_0, add_zero] at hsol
  have hU1 := alpha_U1_residual K 1 hα R hP; dsimp only at hU1
  rw [Complex.ofReal_one, sub_eq_zero.mpr hsol] at hU1
  have hc := alpha_U1_circulant_eq K 1 hα R hP; dsimp only at hc
  have hU1_eq : alphaU1 (alphaStepL K 1 (1 / 4) R) (1 / 4) = U₁ := rfl
  rw [hU1_eq] at hU1 hc
  have hr00 : U₁ 0 1 = 0 := by
    simpa [K, R, Matrix.mul_apply, alphaCirculant_apply, Matrix.vecMulVec_apply] using
      congrFun (congrFun hU1 0) 0
  have hc01 : U₁ 0 0 = 0 := by
    simpa [K, R, Matrix.mul_apply, alphaCirculant_apply, hr00] using
      congrFun (congrFun hc 0) 1
  have hc00 := congrFun (congrFun hc 0) 0
  simp [K, R, Matrix.mul_apply, alphaCirculant_apply, hr00, hc01] at hc00

/-- Section 4, line 685 (`\label{eq:innersystem_alpha}`): using unscaled eigenvalues `π_i`
instead of `α^{1/ℓ} π_i` inside `P` yields `7/6 ≠ 16/15` for `ℓ = 2, n = 1, K = 1, τ = 1,
α = 1/4`. -/
theorem erratum_sec4_innersystem_alpha_counterexample :
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    (1 : Matrix (Fin 1) (Fin 1) ℂ) + Complex.ofReal ((1 / 4 : ℝ) ^ (1 / ((2 : ℕ) : ℝ))) •
        ∑ i : Fin 2, paradiagGamma 2 i • (shiftedBlock K 1 2 i)⁻¹ ≠
      alphaInnerOperator K 1 2 (1 / 4) := by
  dsimp only; set K : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hsqrt : (1 / 4 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpi1 : paradiagEig 2 1 = -1 := by
    rw [paradiagEig_def, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show -2 * (Real.pi : ℂ) * Complex.I / 2 = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hSinv (i : Fin 2) : (shiftedBlock K 1 2 i)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ if i = 0 then (1 : ℂ) else (3 : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a; fin_cases b; fin_cases i <;> simp [K, hpi1]; norm_num
  have hAinv (i : Fin 2) : (alphaShiftedBlock K 1 2 (1 / 4) i)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ if i = 0 then (2 / 3 : ℂ) else (2 / 5 : ℂ)) := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a; fin_cases b
    fin_cases i <;> simp [alphaShiftedBlock_apply, alphaEig_def, K, hpi1] <;> norm_num
  intro hbad
  have h00 := congrFun (congrFun hbad 0) 0
  rw [alphaInnerOperator_def] at h00
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, hsqrt,
    Fin.sum_univ_two, paradiagGamma_def, paradiagEig_zero, hpi1, hSinv, hAinv] at h00
  norm_num at h00

/-- Section 5, line 834 (`\boldsymbol{\alpha}_s`): the literal printed row 2 ending in `\alpha_1`
instead of `\alpha_2` fails `Σ₃ = C₃ - E_top M E_botᵀ` for `s = 3, ℓ = 4` (BDF3), whereas the
repaired Toeplitz matrix `bdfAlphaMat 3 (bdfTabAlpha 3)` succeeds. -/
theorem erratum_sec5_bdfAlphaMat_row2_counterexample :
    let α := bdfTabAlpha 3
    let M_lit : Matrix (Fin 3) (Fin 3) ℝ :=
      !![α 3, α 2, α 1; 0, α 3, α 1; 0, 0, α 3]
    bdfSubdiagOp 4 3 α = bdfCirculantOp 4 3 α - bdfTopEmb 4 3 * bdfAlphaMat 3 α * (bdfBotEmb 4 3)ᵀ ∧
      bdfSubdiagOp 4 3 α ≠ bdfCirculantOp 4 3 α - bdfTopEmb 4 3 * M_lit * (bdfBotEmb 4 3)ᵀ := by
  dsimp only; set α := bdfTabAlpha 3
  set M_lit : Matrix (Fin 3) (Fin 3) ℝ := !![α 3, α 2, α 1; 0, α 3, α 1; 0, 0, α 3]
  refine ⟨bdfSubdiagOp_eq_circulant_sub (ℓ := 4) (s := 3) (by omega) α, fun hbad ↦ ?_⟩
  have h13 := congrFun (congrFun hbad 1) 3
  rw [Matrix.sub_apply, bdfSubdiagOp_apply, bdfCirculantOp_apply_of_lt (by omega),
    Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (1 : Fin 3)
      (fun k _ hk ↦ by fin_cases k <;> simp at hk ⊢) (by simp)] at h13
  simp only [bdfTopEmb_apply, Fin.val_one, ↓reduceIte, one_mul, Matrix.mul_apply,
    Matrix.transpose_apply, bdfBotEmb_apply, Fin.sum_univ_three] at h13
  norm_num [α, M_lit, bdfTabAlpha_def] at h13

/-- Section 5, line 832: `Σ_s = C_s - E_top α_s E_botᵀ` requires `s ≤ ℓ`; at `s = 3, ℓ = 2`
(`s > ℓ`), entry `(0, 1)` disagrees (`0 ≠ α₃ = 2/11`). -/
theorem erratum_sec5_bdfSubdiag_gt_counterexample :
    let α := bdfTabAlpha 3
    bdfSubdiagOp 2 3 α ≠
      bdfCirculantOp 2 3 α - bdfTopEmb 2 3 * bdfAlphaMat 3 α * (bdfBotEmb 2 3)ᵀ := by
  dsimp only; set α := bdfTabAlpha 3
  intro hbad
  have h01 := congrFun (congrFun hbad 0) 1
  have hC01 : bdfCirculantOp 2 3 α 0 1 = α 1 + α 3 := by
    rw [bdfCirculantOp_def, Matrix.twistedCirculantPoly_def]
    simp [Finset.sum_range_succ, pow_succ, Matrix.mul_apply, Matrix.twistedShift_apply]
  simp [Matrix.sub_apply, hC01, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three,
    α, bdfTabAlpha_def] at h01
  norm_num at h01

/-- Section 5, line 844 (`C_s := F \Pi_s F^{-1}`): inverted DFT order disagrees with `C_s` at
`ℓ = 3, s = 1`, whereas `F^{-1} \Pi_s F = C_s`. -/
theorem erratum_sec5_dft_order_counterexample :
    let α := bdfTabAlpha 1
    (bdfCirculantOp 3 1 α).map Complex.ofReal =
        (fourierMat 3)⁻¹ * Matrix.diagonal (bdfEig 3 1 α) * fourierMat 3 ∧
      fourierMat 3 * Matrix.diagonal (bdfEig 3 1 α) * (fourierMat 3)⁻¹ ≠
        (bdfCirculantOp 3 1 α).map Complex.ofReal := by
  dsimp only; set α := bdfTabAlpha 1
  refine ⟨bdfCirculantOp_eq_inv_fourierMat_mul 1 α, fun hbad ↦ ?_⟩
  have hdet := (fourierMat 3).isUnit_iff_isUnit_det.mp (isUnit_fourierMat 3)
  have hmul := congrArg (· * fourierMat 3) hbad
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one] at hmul
  have h11 := congrFun (congrFun hmul 1) 1
  have hF11 : (fourierMat 3 * Matrix.diagonal (bdfEig 3 1 α)) 1 1 =
      (paradiagEig 3 1) ^ 2 := by
    rw [Matrix.mul_diagonal, fourierMat_apply, bdfEig_one]
    simp only [α, bdfTabAlpha_def, Complex.ofReal_one, one_mul, paradiagEig_def, Fin.val_one,
      Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hC11 : ((bdfCirculantOp 3 1 α).map Complex.ofReal * fourierMat 3) 1 1 = 1 := by
    have hC1 : bdfCirculantOp 3 1 α = Matrix.twistedShift 3 (1 : ℝ) := by
      rw [bdfCirculantOp_def, Matrix.twistedCirculantPoly_def]
      simp [Finset.sum_range_succ, α, bdfTabAlpha_def]
    rw [hC1, Matrix.mul_apply, Fin.sum_univ_three]
    simp [Matrix.twistedShift_apply, fourierMat_apply]
  have hpi2 : (paradiagEig 3 1) ^ 2 = paradiagEig 3 2 := by
    rw [paradiagEig_eq_omega_pow, paradiagEig_eq_omega_pow, ← pow_mul, Fin.val_one, one_mul,
      Fin.val_two]
  rw [hF11, hC11, hpi2, ← paradiagEig_zero 3] at h11
  have h20 := paradiagEig_injective h11
  simp at h20

/-- Section 5, line 867: omitting the transpose on `\boldsymbol{\alpha}_s` in
`F^{-T} E_bot \boldsymbol{\alpha}_s` disagrees with `F^{-T} E_bot \boldsymbol{\alpha}_s^T`
at `s = 2, ℓ = 3` (BDF2). -/
theorem erratum_sec5_gamma_missing_transpose_counterexample :
    let α := bdfTabAlpha 2
    (fourierMat 3)⁻¹ᵀ * (bdfBotEmb 3 2 * bdfAlphaMat 2 α).map Complex.ofReal ≠
      (fourierMat 3)⁻¹ᵀ * (bdfBotEmb 3 2 * (bdfAlphaMat 2 α)ᵀ).map Complex.ofReal := by
  dsimp only; set α := bdfTabAlpha 2
  intro hbad
  have hdet := (fourierMat 3).isUnit_iff_isUnit_det.mp (isUnit_fourierMat 3)
  have hFT : (fourierMat 3)ᵀ * (fourierMat 3)⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one]
  have hmul := congrArg ((fourierMat 3)ᵀ * ·) hbad
  simp only [← Matrix.mul_assoc, hFT, Matrix.one_mul] at hmul
  have h20 := Complex.ofReal_inj.mp (congrFun (congrFun hmul 2) 0)
  simp [Matrix.mul_apply, Fin.sum_univ_two, α, bdfTabAlpha_def] at h20
  norm_num at h20

/-- Section 5, lines 942–943 (`\label{eq:blockshiftedArnoldi}`): omitting the scalar factor
`\tau \beta` on `t_{m+1,m}` fails for `n = 4, s = 2, m = 1, ℓ = 2, τ = 1/2, β = 2/3` on the
block Arnoldi pair for `K = heat2DKFin 2`. -/
theorem erratum_sec5_blockshifted_tau_beta_counterexample :
    let K := heat2DKFin 2
    let V₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun a j ↦ if (a : ℕ) = (j : ℕ) then 1 else 0
    let V_next : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun a j ↦ if (a : ℕ) = (j : ℕ) + 2 then 1 else 0
    let T₁ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := !![36, -9; -9, 36]
    let t_next : Matrix (Fin 2) (Fin 2) ℝ := (-9 : ℝ) • 1
    let τ : ℝ := 1 / 2
    let β := bdfTabBeta 2
    IsBlockArnoldiRel (s := 2) (m := 1) K V₁ T₁ V_next t_next ∧
      bdfBlockOp τ β K (bdfEig 2 2 (bdfTabAlpha 2) 0) * V₁.map Complex.ofReal ≠
        V₁.map Complex.ofReal * bdfBlockOp τ β T₁ (bdfEig 2 2 (bdfTabAlpha 2) 0) +
          V_next.map Complex.ofReal * t_next.map Complex.ofReal *
            (blockSelector ℂ 1 2 0)ᵀ := by
  dsimp only
  set K := heat2DKFin 2
  set V₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun a j ↦ if (a : ℕ) = (j : ℕ) then 1 else 0
  set V_next : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun a j ↦ if (a : ℕ) = (j : ℕ) + 2 then 1 else 0
  set T₁ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := !![36, -9; -9, 36]
  set t_next : Matrix (Fin 2) (Fin 2) ℝ := (-9 : ℝ) • 1
  have hArn : IsBlockArnoldiRel (n := 4) (s := 2) (m := 1) K V₁ T₁ V_next t_next := by
    rw [isBlockArnoldiRel_def]; refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [V₁, Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [V₁, V_next, Matrix.mul_apply, Fin.sum_univ_four]
    · have hsel : blockSelector ℝ 1 2 ⟨1 - 1, Nat.sub_lt (NeZero.pos 1) one_pos⟩ = 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      rw [hsel, Matrix.transpose_one, Matrix.mul_one, show K = heat2DKFin 2 from rfl,
        heat2DKFin_two_eq]
      ext a j; fin_cases a <;> fin_cases j <;>
        simp [V₁, V_next, T₁, t_next, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  refine ⟨hArn, fun hbad ↦ ?_⟩
  have h20 := congrFun (congrFun hbad 2) 0
  rw [bdfBlockOp_def, bdfBlockOp_def, show K = heat2DKFin 2 from rfl, heat2DKFin_two_eq] at h20
  simp [V₁, V_next, T₁, t_next, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
    bdfTabBeta_def] at h20
  norm_num at h20

/-- Appendix, line 1515 (`\label{eq:realpart_pi}`): replacing the quadratic-form minimum by
`1 + (1/ℓ) ∑ Re(π_i) / (1 - Re(π_i) + τ λ_max(K))` fails for `ℓ = 3, n = 1, K = ![1], τ = 1`
(`8/7 ≠ 6/5`). -/
theorem erratum_appendix_re_inv_formula_counterexample :
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let z : Fin 1 → ℂ := ![1]
    (star z ⬝ᵥ (innerOperator K 1 3 *ᵥ z)).re = 8 / 7 ∧
      1 + (3 : ℝ)⁻¹ * ∑ i : Fin 3,
          (paradiagEig 3 i).re / (1 - (paradiagEig 3 i).re + 1 * 1) = 6 / 5 ∧
      (star z ⬝ᵥ (innerOperator K 1 3 *ᵥ z)).re ≠
        1 + (3 : ℝ)⁻¹ * ∑ i : Fin 3,
          (paradiagEig 3 i).re / (1 - (paradiagEig 3 i).re + 1 * 1) := by
  dsimp only; set K : Matrix (Fin 1) (Fin 1) ℝ := 1; set z : Fin 1 → ℂ := ![1]
  obtain ⟨hre1, hre2⟩ := paradiagEig_three_re
  have hB (i : Fin 3) : shiftedBlock K 1 3 i =
      (((1 : ℂ) - paradiagEig 3 i + (1 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext a b; fin_cases a; fin_cases b; simp [K]
  have hBinv (i : Fin 3) : (shiftedBlock K 1 3 i)⁻¹ =
      (((1 : ℂ) - paradiagEig 3 i + (1 : ℂ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    have hne : (1 : ℂ) - paradiagEig 3 i + (1 : ℂ) ≠ 0 := by
      intro h0
      have hnorm : ‖paradiagEig 3 i‖ = 2 := by
        rw [show paradiagEig 3 i = 2 by linear_combination -h0]; norm_num
      have h1 := norm_paradiagEig 3 i
      linarith
    refine Matrix.inv_eq_right_inv ?_
    rw [hB i, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hne,
      one_smul]
  have hJ1 : innerOperator K 1 3 = ((8 / 7 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [innerOperator_def]
    simp_rw [hBinv, smul_smul, ← div_eq_mul_inv, ← Finset.sum_smul]
    have hsum := one_add_sum_paradiagGamma_div (ℓ := 3) (x := 1) one_pos
    have hsum1 : ((1 : Matrix (Fin 1) (Fin 1) ℂ) +
        (∑ i : Fin 3, paradiagGamma 3 i / ((1 : ℂ) - paradiagEig 3 i + (1 : ℂ))) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        ((1 : ℂ) + ∑ i : Fin 3, paradiagGamma 3 i / ((1 : ℂ) - paradiagEig 3 i + (1 : ℂ))) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [add_smul, one_smul]
    rw [hsum1, show ((1 : ℂ) + ∑ i : Fin 3, paradiagGamma 3 i /
          ((1 : ℂ) - paradiagEig 3 i + (1 : ℂ))) =
        (((1 : ℝ) + 1 / ((1 + 1 : ℝ) ^ 3 - 1) : ℝ) : ℂ) by simpa using hsum]
    norm_num
  have hzJ : (star z ⬝ᵥ (innerOperator K 1 3 *ᵥ z)).re = 8 / 7 := by
    rw [hJ1, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp [z, dotProduct]
  have hRhs : 1 + (3 : ℝ)⁻¹ * ∑ i : Fin 3,
      (paradiagEig 3 i).re / (1 - (paradiagEig 3 i).re + 1 * 1) = 6 / 5 := by
    rw [Fin.sum_univ_three, paradiagEig_zero, Complex.one_re, hre1, hre2]; norm_num
  refine ⟨hzJ, hRhs, by rw [hzJ, hRhs]; norm_num⟩

/-- Appendix, line 1556 (`\label{eq:minmax}`): `\min_{j \in \mathfrak{J}} \hat{w}(\pi_j) \ge
1 / (\ell \tau \lambda_{\max}(K))` fails at `ℓ = 4` (`Re(π₁) = 0 ≥ 0`, so `1 ∈ \mathfrak{J}`,
yet `1 / (4(1 + τ λ_max)) < 1 / (4 τ λ_max)`). -/
theorem erratum_appendix_w_hat_min_bound_counterexample :
    let lamMax : ℝ := 1
    let τ : ℝ := 1
    0 ≤ (paradiagEig 4 1).re ∧
      1 / (4 * (1 - (paradiagEig 4 1).re + τ * lamMax)) < 1 / (4 * τ * lamMax) := by
  dsimp only
  have hpi1 : (paradiagEig 4 1).re = 0 := by
    rw [paradiagEig_def, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show -2 * (Real.pi : ℂ) * Complex.I / 4 = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_two]
  rw [hpi1]; constructor <;> norm_num

/-- Appendix, line 1606 (denominator bound): `1 + |∑ γ_i z^* ((1 - π_i) I + τ K)⁻¹ z| ≥
1 + ℓ min_i |z^* ((1 - π_i) I + τ K)⁻¹ z|` fails at `ℓ = 2, n = 1, K = 1, τ = 1, z = ![1]`
(`4/3 < 5/3`). -/
theorem erratum_appendix_denom_sum_lower_bound_counterexample :
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let z : Fin 1 → ℂ := ![1]
    1 + ‖∑ i : Fin 2, paradiagGamma 2 i * (star z ⬝ᵥ ((shiftedBlock K 1 2 i)⁻¹ *ᵥ z))‖ <
      1 + (2 : ℝ) * min ‖star z ⬝ᵥ ((shiftedBlock K 1 2 0)⁻¹ *ᵥ z)‖
        ‖star z ⬝ᵥ ((shiftedBlock K 1 2 1)⁻¹ *ᵥ z)‖ := by
  dsimp only; set K : Matrix (Fin 1) (Fin 1) ℝ := 1; set z : Fin 1 → ℂ := ![1]
  have hpi1 : paradiagEig 2 1 = -1 := by
    rw [paradiagEig_def, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show -2 * (Real.pi : ℂ) * Complex.I / 2 = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hBinv (i : Fin 2) : (shiftedBlock K 1 2 i)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ if i = 0 then (1 : ℂ) else (3 : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a; fin_cases b; fin_cases i <;> simp [K, hpi1]; norm_num
  have h0 : star z ⬝ᵥ ((shiftedBlock K 1 2 0)⁻¹ *ᵥ z) = 1 := by
    rw [hBinv 0]; simp [z, dotProduct, Matrix.mulVec]
  have h1 : star z ⬝ᵥ ((shiftedBlock K 1 2 1)⁻¹ *ᵥ z) = 3⁻¹ := by
    rw [hBinv 1]; simp [z, dotProduct, Matrix.mulVec]
  have hsum : ∑ i : Fin 2, paradiagGamma 2 i * (star z ⬝ᵥ ((shiftedBlock K 1 2 i)⁻¹ *ᵥ z)) =
      (1 / 3 : ℂ) := by
    rw [Fin.sum_univ_two, h0, h1, paradiagGamma_def, paradiagGamma_def, paradiagEig_zero, hpi1]
    norm_num
  rw [h0, h1, hsum]
  have hnorm_sum : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hnorm3 : ‖(3 : ℂ)⁻¹‖ = 1 / 3 := by
    rw [norm_inv, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), one_div]
  rw [hnorm_sum, hnorm1, hnorm3]
  norm_num

/-- Appendix, lines 1604–1609: the claimed intermediate inequality
`κ(J_ℓ) ≤ (1 + 1/(τ λ_min(K))) / (1 + ℓ / (2 + τ λ_max(K)))` fails at `ℓ = 4, n = 1, K = 1,
τ = 1` (`1 > 6/7`), even though the final Theorem `th:alg_galerkin` bound `≤ 1 + 1/(τ λ_min(K))`
holds. -/
theorem erratum_appendix_cond_ratio_step_counterexample :
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    (1 + 1 / ((1 : ℝ) * 1)) / (1 + (4 : ℝ) / (2 + (1 : ℝ) * 1)) <
      (innerOperator K 1 4).l2CondNumber := by
  dsimp only; set K : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hKpos : K.PosDef := Matrix.PosDef.one
  have hleast := isLeast_spectrum_innerOperator (ℓ := 4) hKpos one_pos
  have hgreat := isGreatest_spectrum_innerOperator (ℓ := 4) hKpos one_pos
  have heig_min : hKpos.isHermitian.isSymm.minEigenvalue = 1 := by
    obtain ⟨v, hv1, heig⟩ := hKpos.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have hv0 : v 0 ≠ 0 := fun h0 ↦ by simp [dotProduct, h0] at hv1
    have h0 : v 0 = hKpos.isHermitian.isSymm.minEigenvalue * v 0 := by
      simpa [K] using congrFun heig 0
    exact mul_left_cancel₀ hv0 (by linear_combination -h0)
  have heig_max : hKpos.isHermitian.isSymm.maxEigenvalue = 1 := by
    obtain ⟨v, hv1, heig⟩ := hKpos.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    have hv0 : v 0 ≠ 0 := fun h0 ↦ by simp [dotProduct, h0] at hv1
    have h0 : v 0 = hKpos.isHermitian.isSymm.maxEigenvalue * v 0 := by
      simpa [K] using congrFun heig 0
    exact mul_left_cancel₀ hv0 (by linear_combination -h0)
  rw [(innerOperator_posDef (ℓ := 4) hKpos one_pos).l2CondNumber_eq_div_of_isLeast_isGreatest
      hleast hgreat, heig_min, heig_max]
  norm_num

end Papers.arxiv_2304_12597
