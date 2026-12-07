module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Garai, Bankim C. Mandal, "Linear
   and Nonlinear Parareal Methods for the Cahn-Hilliard Equation", arXiv:2304.14074,
   https://arxiv.org/abs/2304.14074v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.PararealContraction
public import Papers.arxiv_2304_14074.DiscreteCahnHilliard
public import Papers.arxiv_2304_14074.NonlinearPararealDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_14074.NonlinearPararealConvergence
import Papers.arxiv_2304_14074.NonlinearPararealLTE

/-!
# Counterexamples and Multi-Mode Witness for Nonlinear Parareal (`NPA-I` and `NPA-II`)

Explicit multi-node (`Nx = 4`, `2 × 2` tridiagonal, `h = 1`) counterexamples for all `1 ≤ J`
(including `2 ≤ J`) refuting uniform-in-`ΔT` `O(ΔT²)` local truncation error, stability, and
contraction bounds for the linearized coarse propagators (`P_1`, `P_3^m`, and literal
`coOpNpa2Lit`), refuting `‖P_3‖`-Lipschitz contraction of the literal `ε²`-omitted operator
(Eq. (3.19), `Parareal_for_CH.tex:515`), refuting global nonexpansiveness of the unlinearized
coarse scheme `npaIIPureCoarseOp`, and refuting the literal binomial product formula in Remark
item 4, together with a multi-mode `Nx = 4` (`2 × 2`) intended-domain non-vacuity witness for
Gobinda Garai and Bankim C. Mandal, "Linear and Nonlinear Parareal Methods for the Cahn-Hilliard
Equation" (`arXiv:2304.14074v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_14074.coOpNpa2Lit_ne_coOpNpa2_fin2`,
  `Papers.arxiv_2304_14074.npaIICoarseOpLit_not_lipschitz_P3_fin2`: genuine `Nx = 4` (`2 × 2`)
  counterexamples showing `coOpNpa2Lit` differs from `coOpNpa2` for `ε = 1 / 4 ∈ (0, 1)` and
  violates Lemma 3.18 (`Parareal_for_CH.tex:525–532`, `‖G u₁ - G u₂‖ ≤ ‖P_3‖ * ‖u₁ - u₂‖`)
  at `ε = 2 > 0`.
* `Papers.arxiv_2304_14074.npaI_not_quadratic_lte`,
  `Papers.arxiv_2304_14074.npaII_not_quadratic_lte`,
  `Papers.arxiv_2304_14074.npaII_lit_not_quadratic_lte`: explicit `Nx = 4`, `h = 1`, `ε = 1 / 4`
  counterexamples for all `1 ≤ J` showing the linearized coarse propagators satisfy only `O(ΔT)`
  (not `O(ΔT²)`) LTE difference bounds against `nonlinApprox1FineOp`.
* `Papers.arxiv_2304_14074.not_npaIIPureCoarseOp_nonexpansive`: `Nx = 4` counterexample showing
  the unlinearized coarse operator `npaIIPureCoarseOp` fails global nonexpansiveness.
* `Papers.arxiv_2304_14074.npaI_not_uniform_quadratic_stab`,
  `Papers.arxiv_2304_14074.npaII_not_uniform_quadratic_stab`,
  `Papers.arxiv_2304_14074.npaI_not_uniform_quadratic_conv`,
  `Papers.arxiv_2304_14074.npaII_not_uniform_quadratic_conv`: `Nx = 4` counterexamples for all
  `1 ≤ J` refuting `ΔT`-uniform `O(ΔT²)` stability and Gander–Vandewalle contraction bounds for
  `NPA-I` and `NPA-II`.
* `Papers.arxiv_2304_14074.not_remark4_binomial_formula`: counterexample at `N = 3`, `k = 1`
  refuting the printed falling-factorial formula `((k + 1)! : ℝ)⁻¹ * ∏ j < k, (N - j)` in
  Remark item 4.
* `Papers.arxiv_2304_14074.npaI_npaII_fin2_witness`: non-vacuity witness on a genuine
  multi-mode `Nx = 4` (`2 × 2`) discrete system.

## Source correspondence

* `Parareal_for_CH.tex` (`arXiv:2304.14074v1`, Section 3, `Parareal_for_CH.tex:430–567`):
  * Lemma 3.14 (`Parareal_for_CH.tex:430–446`): `npaI_not_quadratic_lte`
  * Theorem 3.15 (`Parareal_for_CH.tex:449–466`): `npaI_not_uniform_quadratic_stab`
  * Theorem 3.16 (`Parareal_for_CH.tex:467–504`): `npaI_not_uniform_quadratic_conv`
  * Eq. (3.19) & Lemma 3.18 (`Parareal_for_CH.tex:514–532`):
    `coOpNpa2Lit_ne_coOpNpa2_fin2`, `npaIICoarseOpLit_not_lipschitz_P3_fin2`
  * Lemma 3.19 (`Parareal_for_CH.tex:533–540`): `npaII_not_quadratic_lte`,
    `npaII_lit_not_quadratic_lte`, `not_npaIIPureCoarseOp_nonexpansive`
  * Theorem 3.20 (`Parareal_for_CH.tex:542–548`): `npaII_not_uniform_quadratic_stab`
  * Theorem 3.21 (`Parareal_for_CH.tex:549–556`): `npaII_not_uniform_quadratic_conv`
  * Remark item 4 (`Parareal_for_CH.tex:564–566`): `not_remark4_binomial_formula`

## Formalization Notes

* Every `O(ΔT²)` LTE, stability, and convergence statement in Section 3 with linearized coarse
  operators `P_1` or `P_3^m` fails uniformly in `ΔT` on multi-node grids `Nx = 4` for all `1 ≤ J`
  (`npaI_not_quadratic_lte`, `npaII_not_quadratic_lte`, `npaII_lit_not_quadratic_lte`,
  `npaI_not_uniform_quadratic_stab`, `npaII_not_uniform_quadratic_stab`,
  `npaI_not_uniform_quadratic_conv`, `npaII_not_uniform_quadratic_conv`), while the unlinearized
  `npaIIPureCoarseOp` violates global nonexpansiveness (`not_npaIIPureCoarseOp_nonexpansive`), and
  omitting `ε²` in Eq. (3.19) (`Parareal_for_CH.tex:515`) alters the operator
  (`coOpNpa2Lit_ne_coOpNpa2_fin2`) and violates `‖P_3‖`-Lipschitzness when `ε > 1`
  (`npaIICoarseOpLit_not_lipschitz_P3_fin2`).
* Remark item 4 (`Parareal_for_CH.tex:564–566`) prints `\frac{1}{(k+1)!}\prod_{j=0}^{k-1}(N-j)`
  for `\binom{N-1}{k+1}`, which fails already at `N = 3, k = 1` (`not_remark4_binomial_formula`,
  `1 ≠ 3 / 2`).
-/

public section

namespace Papers.arxiv_2304_14074

open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Multi-Node (`Nx = 4`, `2 × 2` Tridiagonal) Counterexamples and Remark 4 -/

section Counterexamples

private def vec2 (a : ℝ) : EuclideanSpace ℝ (Fin (4 - 2)) := WithLp.toLp 2 ![a, a]

private lemma vec2_zero (a : ℝ) : vec2 a 0 = a := rfl

private lemma vec2_one (a : ℝ) : vec2 a 1 = a := rfl

private lemma vec2_sub (x y : ℝ) : vec2 x - vec2 y = vec2 (x - y) := by
  apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [vec2]

private lemma vec2_add (x y : ℝ) : vec2 x + vec2 y = vec2 (x + y) := by
  apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [vec2]

private lemma norm_vec2 (a : ℝ) : ‖vec2 a‖ = Real.sqrt 2 * |a| := by
  have hsq : ‖vec2 a‖ ^ 2 = (Real.sqrt 2 * |a|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    ring
  have hnn : 0 ≤ Real.sqrt 2 * |a| := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq

private lemma laplacian_fin2 (w : EuclideanSpace ℝ (Fin (4 - 2))) :
    (discreteLaplacian 4 1).toEuclideanLin w 0 = -2 * w 0 + w 1 ∧
      (discreteLaplacian 4 1).toEuclideanLin w 1 = w 0 - 2 * w 1 := by
  constructor
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      discreteLaplacian_apply]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      discreteLaplacian_apply]
    ring

private lemma laplacian_sq_fin2 (w : EuclideanSpace ℝ (Fin (4 - 2))) :
    (discreteLaplacian 4 1 ^ 2).toEuclideanLin w 0 = 5 * w 0 - 4 * w 1 ∧
      (discreteLaplacian 4 1 ^ 2).toEuclideanLin w 1 = -4 * w 0 + 5 * w 1 := by
  have hsq : (discreteLaplacian 4 1 ^ 2).toEuclideanLin w =
      (discreteLaplacian 4 1).toEuclideanLin ((discreteLaplacian 4 1).toEuclideanLin w) := by
    apply WithLp.ofLp_injective 2; simp [sq, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hsq]
  have h1 := laplacian_fin2 w
  have h2 := laplacian_fin2 ((discreteLaplacian 4 1).toEuclideanLin w)
  exact ⟨by linarith [h1.1, h1.2, h2.1], by linarith [h1.1, h1.2, h2.2]⟩

private lemma coarseAmplification_four_one {ΔT ε : ℝ} (hΔT : 0 ≤ ΔT) (i : ℕ) (a : ℝ) :
    (coarseAmplification 4 1 ΔT ε i).toEuclideanLin (vec2 a) = vec2 (gFun ΔT ε i 1 * a) := by
  let u := vec2 a
  let den : ℝ := 1 + (i : ℝ) * ΔT + ε ^ 2 * ΔT
  have hden_pos : 0 < den := by dsimp [den]; positivity
  have hden_det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_polyDenomMatrix 4 1 hΔT ε i)
  have hD := laplacian_fin2 u
  have hD2 := laplacian_sq_fin2 u
  have hDu_vec : discreteLaplacian 4 1 *ᵥ u.ofLp = (-1 : ℝ) • u.ofLp := by
    ext j; fin_cases j
    · have g := hD.1; simp only [Matrix.toLpLin_apply] at g
      have hu0 : u.ofLp 0 = a := rfl; have hu1 : u.ofLp 1 = a := rfl
      simp [g, hu0, hu1]; ring
    · have g := hD.2; simp only [Matrix.toLpLin_apply] at g
      have hu0 : u.ofLp 0 = a := rfl; have hu1 : u.ofLp 1 = a := rfl
      simp [g, hu0, hu1]; ring
  have hD2u_vec : (discreteLaplacian 4 1 ^ 2) *ᵥ u.ofLp = u.ofLp := by
    ext j; fin_cases j
    · have g := hD2.1; simp only [Matrix.toLpLin_apply] at g
      have hu0 : u.ofLp 0 = a := rfl; have hu1 : u.ofLp 1 = a := rfl
      simp [g, hu0, hu1]; ring
    · have g := hD2.2; simp only [Matrix.toLpLin_apply] at g
      have hu0 : u.ofLp 0 = a := rfl; have hu1 : u.ofLp 1 = a := rfl
      simp [g, hu0, hu1]; ring
  have hP_mul : (polyDenomMatrix 4 1 ΔT ε i).toEuclideanLin u = den • u := by
    apply WithLp.ofLp_injective 2
    simp only [polyDenomMatrix_def, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, hDu_vec, hD2u_vec, WithLp.ofLp_smul]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; dsimp [den]; ring
  have hinv_u : (polyDenomMatrix 4 1 ΔT ε i)⁻¹.toEuclideanLin u = den⁻¹ • u := by
    have h1 : (polyDenomMatrix 4 1 ΔT ε i).toEuclideanLin (den⁻¹ • u) = u := by
      rw [map_smul, hP_mul, smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul]
    conv_lhs => rw [← h1]
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hden_det,
      Matrix.one_mulVec]
  have hrhs : (1 - ((i : ℝ) * ΔT) • discreteLaplacian 4 1).toEuclideanLin u =
      (1 + (i : ℝ) * ΔT) • u := by
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      hDu_vec, WithLp.ofLp_smul]
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcomp : ((polyDenomMatrix 4 1 ΔT ε i)⁻¹ *
      (1 - ((i : ℝ) * ΔT) • discreteLaplacian 4 1)).toEuclideanLin u =
      (polyDenomMatrix 4 1 ΔT ε i)⁻¹.toEuclideanLin
        ((1 - ((i : ℝ) * ΔT) • discreteLaplacian 4 1).toEuclideanLin u) := by
    apply WithLp.ofLp_injective 2; simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [coarseAmplification_def, hcomp, hrhs, map_smul, hinv_u, smul_smul]
  have hscalar : (1 + (i : ℝ) * ΔT) * den⁻¹ = gFun ΔT ε i 1 := by
    rw [gFun_def, div_eq_mul_inv]
    dsimp [den]
    ring
  rw [hscalar]
  apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [u, vec2]

private lemma coarseAmplification_pow_four_one {ΔT ε : ℝ} (hΔT : 0 ≤ ΔT) (i m : ℕ) (a : ℝ) :
    ((coarseAmplification 4 1 ΔT ε i) ^ m).toEuclideanLin (vec2 a) =
      vec2 ((gFun ΔT ε i 1) ^ m * a) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have hcomp : ((coarseAmplification 4 1 ΔT ε i) ^ (m + 1)).toEuclideanLin (vec2 a) =
        (coarseAmplification 4 1 ΔT ε i).toEuclideanLin
          (((coarseAmplification 4 1 ΔT ε i) ^ m).toEuclideanLin (vec2 a)) := by
      rw [pow_succ']
      apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply]
    rw [hcomp, ih a, coarseAmplification_four_one hΔT i, pow_succ', mul_assoc]

/-- On the `Nx = 4` (`2 × 2` tridiagonal) grid with `h = 1`, `ΔT = 1`, `ε = 1 / 4 ∈ (0, 1)`, and
`m = 1`, the literal `ε²`-omitted coarse matrix `coOpNpa2Lit 4 1 1 1` differs from the
`ε²`-retaining matrix `coOpNpa2 4 1 1 (1 / 4) 1`. -/
theorem coOpNpa2Lit_ne_coOpNpa2_fin2 :
    coOpNpa2Lit 4 1 1 1 ≠ coOpNpa2 4 1 1 (1 / 4) 1 := by
  intro heq
  have hval := congr_arg (fun M : Matrix (Fin (4 - 2)) (Fin (4 - 2)) ℝ ↦
    (M.toEuclideanLin (vec2 1)) 0) heq
  simp only [coOpNpa2Lit_eq_coOpNpa2_one, coOpNpa2_def,
    coarseAmplification_pow_four_one zero_le_one, vec2_zero, gFun_def] at hval
  norm_num at hval

/-- On the `Nx = 4` (`2 × 2` tridiagonal) grid with `h = 1`, `ΔT = 1`, `ε = 2 > 0`, and `m = 1`,
the literal `ε²`-omitted coarse operator `npaIICoarseOpLit 4 1 1 1` is not Lipschitz with constant
`‖coarseAmplification 4 1 1 2 3‖`. -/
theorem npaIICoarseOpLit_not_lipschitz_P3_fin2 :
    ¬ (∀ u₁ u₂ : EuclideanSpace ℝ (Fin (4 - 2)),
      ‖npaIICoarseOpLit 4 1 1 1 u₁ - npaIICoarseOpLit 4 1 1 1 u₂‖ ≤
        ‖coarseAmplification 4 1 1 2 3‖ * ‖u₁ - u₂‖) := by
  intro hlip
  have heig0 : -laplacianEig 4 1 0 = 1 := by
    rw [laplacianEig_def]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, one_mul]
    rw [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num, Real.cos_pi_div_three]
    norm_num
  have hP3_le : ‖coarseAmplification 4 1 1 2 3‖ ≤ 1 / 2 := by
    rw [coarseAmplification_eq_dstOneMatrix_mul_diagonal 4 1 zero_le_one 2 3,
      l2_opNorm_dstOneMatrix_mul_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun p ↦ ?_
    have hy1 : 1 ≤ -laplacianEig 4 1 p := by
      fin_cases p
      · exact heig0.ge
      · have hlt := laplacianEig_strictAnti 4 one_ne_zero (show (0 : Fin 2) < 1 by decide)
        dsimp
        linarith
    have hg_pos : 0 < gFun 1 2 3 (-laplacianEig 4 1 p) :=
      gFun_pos zero_le_one 2 3 (by linarith)
    rw [Real.norm_eq_abs, abs_of_pos hg_pos, gFun_def, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (by linarith : 0 ≤ 4 * (-laplacianEig 4 1 p) + 1)]
  have hspec := hlip (vec2 1) 0
  have hlit0 : npaIICoarseOpLit 4 1 1 1 0 = 0 := by simp [npaIICoarseOpLit_def]
  have hlit1 : npaIICoarseOpLit 4 1 1 1 (vec2 1) = vec2 (4 / 5) := by
    rw [npaIICoarseOpLit_eq_npaIICoarseOp_one, npaIICoarseOp_def, coOpNpa2_def,
      coarseAmplification_pow_four_one zero_le_one 3 1 1]
    congr 1; norm_num [gFun_def]
  rw [hlit1, hlit0, sub_zero, sub_zero, norm_vec2, norm_vec2,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5), abs_one, mul_one] at hspec
  have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmul := mul_le_mul_of_nonneg_right hP3_le hrt2.le
  nlinarith

private lemma step_fin2_symm {dt : ℝ} (hdt : 0 < dt) (a : ℝ) :
    let v := nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)
    v 1 = v 0 := by
  set v := nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)
  have hspec := nonlinApprox1Step_spec 4 one_ne_zero hdt (by norm_num : (0 : ℝ) < 1 / 4) (vec2 a)
  have hv_def : nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a) = v := rfl
  have h0 := congr_fun (congr_arg WithLp.ofLp hspec) 0
  have h1 := congr_fun (congr_arg WithLp.ofLp hspec) 1
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hv_def] at h0 h1
  have hDc := laplacian_fin2 (entryCube v); have hDu := laplacian_fin2 (vec2 a)
  have hD2v := laplacian_sq_fin2 v
  have hsub : (v 0 - v 1) + 3 * dt * (v 0 ^ 3 - v 1 ^ 3) + (9 / 16) * dt * (v 0 - v 1) = 0 := by
    have hc0 : entryCube v 0 = v 0 ^ 3 := entryCube_apply v 0
    have hc1 : entryCube v 1 = v 1 ^ 3 := entryCube_apply v 1
    rw [hDc.1, hDu.1, hD2v.1, hc0, hc1, vec2_zero, vec2_one] at h0
    rw [hDc.2, hDu.2, hD2v.2, hc0, hc1, vec2_zero, vec2_one] at h1
    linarith
  let denom : ℝ := 1 + 3 * dt * ((v 0) ^ 2 + v 0 * v 1 + (v 1) ^ 2) + (9 / 16) * dt
  have hprod : (v 0 - v 1) * denom = 0 := by dsimp [denom]; rw [← hsub]; ring
  have hdenom_pos : 0 < denom := by
    dsimp [denom]; nlinarith [sq_nonneg (v 0 + v 1 / 2), sq_nonneg (v 1)]
  rcases mul_eq_zero.mp hprod with hdiff | h0_den
  · linarith
  · exact absurd h0_den hdenom_pos.ne'

private lemma step_fin2_eq_vec2 {dt : ℝ} (hdt : 0 < dt) (a : ℝ) :
    nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a) =
      vec2 ((nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)) 0) := by
  have hsym := step_fin2_symm hdt a
  apply WithLp.ofLp_injective 2; ext j; fin_cases j
  · rfl
  · exact hsym

private lemma iter_step_fin2_eq_vec2 {dt : ℝ} (hdt : 0 < dt) :
    ∀ (r : ℕ) (a : ℝ),
      (nonlinApprox1Step 4 1 dt (1 / 4))^[r] (vec2 a) =
        vec2 ((fun x ↦ (nonlinApprox1Step 4 1 dt (1 / 4) (vec2 x)) 0)^[r] a)
  | 0, _ => rfl
  | r + 1, a => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_step_fin2_eq_vec2 hdt r a]
    conv_lhs => rw [step_fin2_eq_vec2 hdt]

private lemma step2_eq {dt : ℝ} (hdt : 0 < dt) (a : ℝ) :
    let s := (nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)) 0
    s + dt * s ^ 3 + (1 / 16) * dt * s = (1 + dt) * a := by
  set v := nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)
  have hsymm : v 1 = v 0 := step_fin2_symm hdt a
  have hspec := nonlinApprox1Step_spec 4 one_ne_zero hdt (by norm_num : (0 : ℝ) < 1 / 4) (vec2 a)
  have hv_def : nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a) = v := rfl
  have h0 := congr_fun (congr_arg WithLp.ofLp hspec) 0
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hv_def] at h0
  have hDc := (laplacian_fin2 (entryCube v)).1
  have hDu := (laplacian_fin2 (vec2 a)).1
  have hD2v := (laplacian_sq_fin2 v).1
  have hc0 : entryCube v 0 = v 0 ^ 3 := entryCube_apply v 0
  have hc1 : entryCube v 1 = v 1 ^ 3 := entryCube_apply v 1
  rw [hDc, hDu, hD2v, hc0, hc1, vec2_zero, vec2_one, hsymm] at h0
  linarith

private lemma step2_bounds {dt a : ℝ} (hdt : 0 < dt) (ha : 0 ≤ a) :
    let s := (nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)) 0
    0 ≤ s ∧ s ≤ (1 + dt) * a := by
  intro s
  have heq := step2_eq hdt a
  change s + dt * s ^ 3 + (1 / 16) * dt * s = (1 + dt) * a at heq
  have hs_nn : 0 ≤ s := by
    by_contra hneg; rw [not_le] at hneg
    have h1 : dt * s ^ 3 < 0 := by nlinarith [sq_nonneg s, mul_neg_of_pos_of_neg hdt hneg]
    have h2 : (1 / 16 : ℝ) * dt * s < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith [mul_nonneg (by positivity : 0 ≤ 1 + dt) ha]
  have hs_ub : s ≤ (1 + dt) * a := by
    nlinarith [mul_nonneg hdt.le (pow_nonneg hs_nn 3),
      mul_nonneg (by positivity : 0 ≤ (1 / 16 : ℝ) * dt) hs_nn]
  exact ⟨hs_nn, hs_ub⟩

private lemma step2_inc {dt a : ℝ} (hdt : 0 < dt) (hdt_le : dt ≤ 1 / 32)
    (ha_ge : 1 / 4 ≤ a) (ha_le : a ≤ 5 / 16)
    (hs_le : (nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)) 0 ≤ 5 / 16) :
    let s := (nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)) 0
    a + (1 / 8) * dt ≤ s := by
  intro s
  have heq := step2_eq hdt a
  change s + dt * s ^ 3 + (1 / 16) * dt * s = (1 + dt) * a at heq
  let denom : ℝ := 1 + dt * (s ^ 2 + s * a + a ^ 2) + (1 / 16) * dt
  have hfac : (s - a) * denom = dt * a * (15 / 16 - a ^ 2) := by
    dsimp [denom]; linarith [show s ^ 3 - a ^ 3 = (s - a) * (s ^ 2 + s * a + a ^ 2) by ring]
  have hs_nn : 0 ≤ s := (step2_bounds hdt (by linarith)).1
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  have hdenom_le : denom ≤ 3 / 2 := by
    dsimp [denom]
    nlinarith [hdt_le, mul_le_mul_of_nonneg_left (show s ^ 2 + s * a + a ^ 2 ≤ 3 * (5 / 16) ^ 2 by
      nlinarith) hdt.le]
  have hrhs_ge : (3 / 16 : ℝ) * dt ≤ dt * a * (15 / 16 - a ^ 2) := by
    have hpoly : 3 / 4 ≤ 15 / 16 - a ^ 2 := by nlinarith
    nlinarith [show (1 / 4 : ℝ) * (3 / 4) ≤ a * (15 / 16 - a ^ 2) by nlinarith]
  have hsa_nn : 0 ≤ s - a := by
    by_contra hneg; rw [not_le] at hneg; nlinarith [mul_neg_of_neg_of_pos hneg hdenom_pos]
  linarith [mul_le_mul_of_nonneg_left hdenom_le hsa_nn]

private lemma step2_diff_bounds {dt a b : ℝ} (hdt : 0 < dt) (hdt_le : dt ≤ 1 / 32)
    (hb : 0 ≤ b) (hba : b ≤ a)
    (hsa_le : (nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)) 0 ≤ 5 / 16) :
    let sa := (nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)) 0
    let sb := (nonlinApprox1Step 4 1 dt (1 / 4) (vec2 b)) 0
    (1 + (1 / 4) * dt) * (a - b) ≤ sa - sb ∧ sa - sb ≤ (1 + dt) * (a - b) := by
  intro sa sb
  have hsa_nn : 0 ≤ sa := (step2_bounds hdt (hb.trans hba)).1
  have hsb_nn : 0 ≤ sb := (step2_bounds hdt hb).1
  have heqa := step2_eq hdt a; have heqb := step2_eq hdt b
  change sa + dt * sa ^ 3 + (1 / 16) * dt * sa = (1 + dt) * a at heqa
  change sb + dt * sb ^ 3 + (1 / 16) * dt * sb = (1 + dt) * b at heqb
  let denom : ℝ := 1 + dt * (sa ^ 2 + sa * sb + sb ^ 2) + (1 / 16) * dt
  have hfac : (sa - sb) * denom = (1 + dt) * (a - b) := by
    dsimp [denom]; linarith [show sa ^ 3 - sb ^ 3 = (sa - sb) * (sa ^ 2 + sa * sb + sb ^ 2) by ring]
  have hdenom_ge : 1 ≤ denom := by
    dsimp [denom]; nlinarith [show 0 ≤ sa ^ 2 + sa * sb + sb ^ 2 by positivity]
  have hsab_nn : 0 ≤ sa - sb := by
    by_contra hneg; rw [not_le] at hneg
    linarith [mul_neg_of_neg_of_pos hneg (by linarith : 0 < denom),
      mul_nonneg (by positivity : 0 ≤ 1 + dt) (sub_nonneg.mpr hba)]
  have hsb_le : sb ≤ 5 / 16 := by linarith
  have hdenom_le : denom ≤ 1 + (1 / 2) * dt := by
    dsimp [denom]
    nlinarith [mul_le_mul_of_nonneg_left (show sa ^ 2 + sa * sb + sb ^ 2 ≤ 3 * (5 / 16) ^ 2 by
      nlinarith) hdt.le]
  have hlb_fac : (1 + (1 / 4) * dt) * denom ≤ 1 + dt :=
    (mul_le_mul_of_nonneg_left hdenom_le (by positivity)).trans
      (by nlinarith [mul_nonneg hdt.le (by linarith : 0 ≤ 1 / 4 - (1 / 8) * dt)])
  have hlb : (1 + (1 / 4) * dt) * (a - b) ≤ sa - sb := by
    have h3 : ((1 + (1 / 4) * dt) * (a - b)) * denom ≤ (sa - sb) * denom := by
      rw [show ((1 + (1 / 4) * dt) * (a - b)) * denom =
        ((1 + (1 / 4) * dt) * denom) * (a - b) by ring]
      linarith [mul_le_mul_of_nonneg_right hlb_fac (sub_nonneg.mpr hba)]
    exact le_of_mul_le_mul_right h3 (by linarith)
  exact ⟨hlb, by linarith [le_mul_of_one_le_right hsab_nn hdenom_ge]⟩

private lemma fine2_multi_step {ΔT : ℝ} (hΔT : 0 < ΔT) (hΔT_le : ΔT ≤ 1 / 32)
    {J : ℕ} (hJ : 1 ≤ J) :
    let dt := ΔT / (J : ℝ)
    let f : ℝ → ℝ := fun a ↦ (nonlinApprox1Step 4 1 dt (1 / 4) (vec2 a)) 0
    let F_sc : ℝ → ℝ := f^[J]
    1 / 4 + (1 / 8) * ΔT ≤ F_sc (1 / 4) ∧ F_sc (1 / 4) ≤ 5 / 16 ∧
      (∀ r ≤ J, f^[r] (F_sc (1 / 4)) ≤ 5 / 16) ∧
      (∀ {a b : ℝ}, 0 ≤ b → b ≤ a → (∀ r ≤ J, f^[r] a ≤ 5 / 16) →
        (1 + (1 / 4) * ΔT) * (a - b) ≤ F_sc a - F_sc b ∧ F_sc a - F_sc b ≤ 2 * (a - b)) := by
  intro dt f F_sc
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have h1J : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hdt : 0 < dt := div_pos hΔT hJ_pos
  have hdt_ΔT : dt ≤ ΔT := (div_le_div_of_nonneg_left hΔT.le one_pos h1J).trans_eq (div_one ΔT)
  have hdt_le : dt ≤ 1 / 32 := hdt_ΔT.trans hΔT_le
  have hJ_dt : (J : ℝ) * dt = ΔT := mul_div_cancel₀ ΔT hJ_pos.ne'
  have hf_nn : ∀ (r : ℕ) {x : ℝ}, 0 ≤ x → 0 ≤ f^[r] x := by
    intro r
    induction r with
    | zero => intro x hx; exact hx
    | succ r ih => intro x hx; rw [Function.iterate_succ_apply']; exact (step2_bounds hdt (ih hx)).1
  have hf_ub : ∀ r ≤ 2 * J, f^[r] (1 / 4) ≤ 1 / 4 + (r : ℝ) * dt := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hr_le : (r : ℝ) * dt ≤ 1 / 16 := by
        have hr2 : (r : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * J)
        calc (r : ℝ) * dt ≤ (2 * (J : ℝ)) * dt := mul_le_mul_of_nonneg_right hr2 hdt.le
          _ = 2 * ΔT := by rw [mul_assoc, hJ_dt]
          _ ≤ 1 / 16 := by linarith
      have hx_ub : f^[r] (1 / 4) ≤ 1 := by linarith [ih (by omega)]
      have hx_nn : 0 ≤ f^[r] (1 / 4) := hf_nn r (by norm_num)
      have hstep := (step2_bounds hdt hx_nn).2
      rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      nlinarith [ih (by omega)]
  have hf_516 : ∀ r ≤ 2 * J, f^[r] (1 / 4) ≤ 5 / 16 := fun r hr ↦ by
    have hr2 : (r : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hr
    have hrdt : (r : ℝ) * dt ≤ 1 / 16 := by
      calc (r : ℝ) * dt ≤ (2 * (J : ℝ)) * dt := mul_le_mul_of_nonneg_right hr2 hdt.le
        _ = 2 * ΔT := by rw [mul_assoc, hJ_dt]
        _ ≤ 1 / 16 := by linarith
    linarith [hf_ub r hr]
  have hf_lb : ∀ r ≤ J, 1 / 4 + (1 / 8) * ((r : ℝ) * dt) ≤ f^[r] (1 / 4) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hr_ih := ih (by omega)
      have h_ge : 1 / 4 ≤ f^[r] (1 / 4) := by
        nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)), hdt.le]
      have hinc := step2_inc hdt hdt_le h_ge (hf_516 r (by omega))
        (by simpa only [Function.iterate_succ_apply'] using hf_516 (r + 1) (by omega))
      rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      linarith
  have hF14_lb : 1 / 4 + (1 / 8) * ΔT ≤ F_sc (1 / 4) := by
    simpa [F_sc, hJ_dt] using hf_lb J le_rfl
  have hF14_516 : F_sc (1 / 4) ≤ 5 / 16 := hf_516 J (by omega)
  have hFF_516 : ∀ r ≤ J, f^[r] (F_sc (1 / 4)) ≤ 5 / 16 := fun r hr ↦ by
    dsimp [F_sc]
    rw [← Function.iterate_add_apply]
    exact hf_516 (r + J) (by omega)
  refine ⟨hF14_lb, hF14_516, hFF_516, fun {a b} hb hba hfa ↦ ?_⟩
  have hiter_diff : ∀ r ≤ J,
      (1 + (1 / 4) * ((r : ℝ) * dt)) * (a - b) ≤ f^[r] a - f^[r] b ∧
        f^[r] a - f^[r] b ≤ (1 + 2 * ((r : ℝ) * dt)) * (a - b) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨ih_lb, ih_ub⟩ := ih (by omega)
      have hrb_nn : 0 ≤ f^[r] b := hf_nn r hb
      have hr_ba : f^[r] b ≤ f^[r] a := by
        have hpos : 0 ≤ (1 + (1 / 4) * ((r : ℝ) * dt)) * (a - b) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hba)
        linarith
      have hstep := step2_diff_bounds hdt hdt_le hrb_nn hr_ba
        (by simpa only [Function.iterate_succ_apply'] using hfa (r + 1) hr)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      constructor
      · have hmul := mul_le_mul_of_nonneg_left ih_lb (by positivity : 0 ≤ 1 + (1 / 4) * dt)
        have hdt2_nn : 0 ≤ ((r : ℝ) * dt * dt) * (a - b) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hba)
        linarith [hstep.1, show (1 + (1 / 4) * dt) * ((1 + (1 / 4) * ((r : ℝ) * dt)) * (a - b)) =
          (1 + (1 / 4) * (((r : ℝ) + 1) * dt)) * (a - b) +
            (1 / 16) * (((r : ℝ) * dt * dt) * (a - b)) by ring]
      · have hmul := mul_le_mul_of_nonneg_left ih_ub (by positivity : 0 ≤ 1 + dt)
        have hrdt_le : (r : ℝ) * dt ≤ 1 / 2 := by
          have hrJ : (r : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : r ≤ J)
          calc (r : ℝ) * dt ≤ (J : ℝ) * dt := mul_le_mul_of_nonneg_right hrJ hdt.le
            _ = ΔT := hJ_dt
            _ ≤ 1 / 2 := by linarith
        have hrem : (2 * ((r : ℝ) * dt)) * dt * (a - b) ≤ dt * (a - b) :=
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left hdt.le (by linarith)) (sub_nonneg.mpr hba)
        linarith [hstep.2, show (1 + dt) * ((1 + 2 * ((r : ℝ) * dt)) * (a - b)) =
          (1 + 2 * ((r : ℝ) * dt)) * (a - b) + dt * (a - b) +
            (2 * ((r : ℝ) * dt)) * dt * (a - b) by ring,
          show (1 + 2 * (((r : ℝ) + 1) * dt)) * (a - b) =
            (1 + 2 * ((r : ℝ) * dt)) * (a - b) + 2 * (dt * (a - b)) by ring]
  obtain ⟨hlb_J, hub_J⟩ := hiter_diff J le_rfl
  rw [hJ_dt] at hlb_J hub_J
  exact ⟨hlb_J, hub_J.trans (by nlinarith [sub_nonneg.mpr hba])⟩

private lemma fine2_sub_scalar_contraction {ΔT : ℝ} (hΔT : 0 < ΔT) (hΔT_le : ΔT ≤ 1 / 32)
    {J : ℕ} (hJ : 1 ≤ J)
    (G : EuclideanSpace ℝ (Fin (4 - 2)) → EuclideanSpace ℝ (Fin (4 - 2)))
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hG : ∀ a : ℝ, G (vec2 a) = vec2 (g * a)) :
    let u₀ := vec2 (1 / 4)
    let F := nonlinApprox1FineOp 4 1 ΔT (1 / 4) J
    let E01 := F u₀ - G u₀
    let E02 := F (F u₀) - G (G u₀)
    let E12 := F (F u₀) - (G (F u₀) + F (G u₀) - G (G u₀))
    (Real.sqrt 2 * (1 / 8)) * ΔT ≤ ‖E01‖ ∧ 0 < ‖E01‖ ∧ ‖E02‖ ≤ 4 * ‖E01‖ ∧
      (1 / 16 : ℝ) * ΔT * max ‖E01‖ ‖E02‖ ≤ ‖E12‖ := by
  intro u₀ F E01 E02 E12
  obtain ⟨hinc, hf1_le, hff_le, hdiff⟩ := fine2_multi_step hΔT hΔT_le hJ
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hdt : 0 < ΔT / (J : ℝ) := div_pos hΔT hJ_pos
  let f : ℝ → ℝ := fun a ↦ (nonlinApprox1Step 4 1 (ΔT / (J : ℝ)) (1 / 4) (vec2 a)) 0
  let F_sc : ℝ → ℝ := f^[J]
  have hF_vec : ∀ a : ℝ, F (vec2 a) = vec2 (F_sc a) := fun a ↦ by
    dsimp [F, F_sc, f]; rw [nonlinApprox1FineOp_def]; exact iter_step_fin2_eq_vec2 hdt J a
  have hF0 : F u₀ = vec2 (F_sc (1 / 4)) := hF_vec (1 / 4)
  have hFF0 : F (F u₀) = vec2 (F_sc (F_sc (1 / 4))) := by rw [hF0]; exact hF_vec _
  have hGu0 : G u₀ = vec2 (g * (1 / 4)) := hG (1 / 4)
  have hFGu0 : F (G u₀) = vec2 (F_sc (g * (1 / 4))) := by rw [hGu0]; exact hF_vec _
  have hGFu0 : G (F u₀) = vec2 (g * F_sc (1 / 4)) := by rw [hF0]; exact hG _
  have hGGu0 : G (G u₀) = vec2 (g * (g * (1 / 4))) := by rw [hGu0]; exact hG _
  have hg_nn : 0 ≤ g * (1 / 4 : ℝ) := mul_nonneg hg0 (by norm_num)
  have h_e01_val : (1 / 8 : ℝ) * ΔT ≤ F_sc (1 / 4) - g * (1 / 4) := by nlinarith
  have h_e01_pos : 0 < F_sc (1 / 4) - g * (1 / 4) := by linarith
  have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h_norm_e01 : ‖E01‖ = Real.sqrt 2 * (F_sc (1 / 4) - g * (1 / 4)) := by
    dsimp [E01]; rw [hF0, hGu0, vec2_sub, norm_vec2, abs_of_pos h_e01_pos]
  have hdiff1 := hdiff (b := 1 / 4) (a := F_sc (1 / 4)) (by norm_num) (by linarith) hff_le
  have hdiff2 := hdiff (b := g * (1 / 4)) (a := F_sc (1 / 4)) hg_nn (by linarith) hff_le
  have he02_nn : 0 ≤ F_sc (F_sc (1 / 4)) - g * (g * (1 / 4)) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + (1 / 4) * ΔT)
      (by linarith : 0 ≤ F_sc (1 / 4) - 1 / 4)]
  have he02_ub : F_sc (F_sc (1 / 4)) - g * (g * (1 / 4)) ≤ 4 * (F_sc (1 / 4) - g * (1 / 4)) := by
    have h2_g : g * (1 / 4) - g * (g * (1 / 4)) ≤ 1 * (1 / 4 - g * (1 / 4)) := by
      rw [show g * (1 / 4) - g * (g * (1 / 4)) = g * (1 / 4 - g * (1 / 4)) by ring]
      exact mul_le_mul_of_nonneg_right hg1 (by nlinarith)
    linarith [hdiff1.2]
  have h_norm_e02 : ‖E02‖ = Real.sqrt 2 * (F_sc (F_sc (1 / 4)) - g * (g * (1 / 4))) := by
    dsimp [E02]; rw [hFF0, hGGu0, vec2_sub, norm_vec2, abs_of_nonneg he02_nn]
  have h_e12_lb : (1 / 4) * ΔT * (F_sc (1 / 4) - g * (1 / 4)) ≤
      F_sc (F_sc (1 / 4)) - (g * F_sc (1 / 4) + F_sc (g * (1 / 4)) - g * (g * (1 / 4))) := by
    have hg_term := mul_le_mul_of_nonneg_right hg1 h_e01_pos.le
    linarith [hdiff2.1]
  have h_e12_nn : 0 ≤ F_sc (F_sc (1 / 4)) -
      (g * F_sc (1 / 4) + F_sc (g * (1 / 4)) - g * (g * (1 / 4))) :=
    (mul_nonneg (by positivity) h_e01_pos.le).trans h_e12_lb
  have h_norm_e12 : ‖E12‖ = Real.sqrt 2 * (F_sc (F_sc (1 / 4)) -
      (g * F_sc (1 / 4) + F_sc (g * (1 / 4)) - g * (g * (1 / 4)))) := by
    dsimp [E12]
    rw [hFF0, hGFu0, hFGu0, hGGu0, vec2_add, vec2_sub, vec2_sub, norm_vec2, abs_of_nonneg h_e12_nn]
  have he02_scaled :
      Real.sqrt 2 * (F_sc (F_sc (1 / 4)) - g * (g * (1 / 4))) ≤
        4 * (Real.sqrt 2 * (F_sc (1 / 4) - g * (1 / 4))) :=
    (mul_le_mul_of_nonneg_left he02_ub hrt2.le).trans_eq (by ring)
  have he01_scaled_pos : 0 < Real.sqrt 2 * (F_sc (1 / 4) - g * (1 / 4)) :=
    mul_pos hrt2 h_e01_pos
  have hmax : max (Real.sqrt 2 * (F_sc (1 / 4) - g * (1 / 4)))
      (Real.sqrt 2 * (F_sc (F_sc (1 / 4)) - g * (g * (1 / 4)))) ≤
      4 * (Real.sqrt 2 * (F_sc (1 / 4) - g * (1 / 4))) :=
    max_le (by linarith only [he01_scaled_pos]) he02_scaled
  rw [h_norm_e01, h_norm_e02, h_norm_e12]
  refine ⟨?_, he01_scaled_pos, he02_scaled, ?_⟩
  · calc (Real.sqrt 2 * (1 / 8)) * ΔT
        = Real.sqrt 2 * ((1 / 8) * ΔT) := by ring
      _ ≤ Real.sqrt 2 * (F_sc (1 / 4) - g * (1 / 4)) :=
          mul_le_mul_of_nonneg_left h_e01_val hrt2.le
  · calc (1 / 16 : ℝ) * ΔT * max (Real.sqrt 2 * (F_sc (1 / 4) - g * (1 / 4)))
            (Real.sqrt 2 * (F_sc (F_sc (1 / 4)) - g * (g * (1 / 4))))
        ≤ (1 / 16 : ℝ) * ΔT * (4 * (Real.sqrt 2 * (F_sc (1 / 4) - g * (1 / 4)))) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = Real.sqrt 2 * ((1 / 4) * ΔT * (F_sc (1 / 4) - g * (1 / 4))) := by ring
      _ ≤ Real.sqrt 2 * (F_sc (F_sc (1 / 4)) -
            (g * F_sc (1 / 4) + F_sc (g * (1 / 4)) - g * (g * (1 / 4)))) :=
          mul_le_mul_of_nonneg_left h_e12_lb hrt2.le

private lemma gFun_one_bounds {ΔT ε : ℝ} (hΔT : 0 ≤ ΔT) (i : ℕ) :
    0 < gFun ΔT ε i 1 ∧ gFun ΔT ε i 1 ≤ 1 := by
  refine ⟨gFun_pos hΔT ε i zero_le_one, ?_⟩
  rw [gFun_def, div_le_one (by positivity)]; linarith [show 0 ≤ ε ^ 2 * ΔT * 1 ^ 2 by positivity]

private lemma fin2_not_quadratic_lte {J : ℕ} (hJ : 1 ≤ J)
    (G : ℝ → EuclideanSpace ℝ (Fin (4 - 2)) → EuclideanSpace ℝ (Fin (4 - 2))) (g : ℝ → ℝ)
    (hg : ∀ {ΔT : ℝ}, 0 < ΔT → 0 ≤ g ΔT ∧ g ΔT ≤ 1)
    (hG : ∀ {ΔT : ℝ}, 0 < ΔT → ∀ a : ℝ, G ΔT (vec2 a) = vec2 (g ΔT * a)) :
    ¬ (∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ u : EuclideanSpace ℝ (Fin (4 - 2)),
        ‖nonlinApprox1FineOp 4 1 ΔT (1 / 4) J u - G ΔT u‖ ≤ C * ΔT ^ 2 * ‖u‖) := by
  rintro ⟨C, _, hC⟩
  let ΔT : ℝ := min (1 / 32) (1 / (4 * (C + 1)))
  have hΔT_pos : 0 < ΔT := lt_min (by norm_num) (by positivity)
  have hΔT_32 : ΔT ≤ 1 / 32 := min_le_left _ _
  have hcon := fine2_sub_scalar_contraction hΔT_pos hΔT_32 hJ (G ΔT)
    (hg hΔT_pos).1 (hg hΔT_pos).2 (hG hΔT_pos)
  have hcon1 : (Real.sqrt 2 * (1 / 8)) * ΔT ≤
      ‖nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (vec2 (1 / 4)) - G ΔT (vec2 (1 / 4))‖ := hcon.1
  have hspec := hC hΔT_pos (hΔT_32.trans (by norm_num)) (vec2 (1 / 4))
  rw [norm_vec2, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hspec
  have h_prod : C * ΔT < 1 / 4 := by
    have h1 : (4 * (C + 1)) * ΔT ≤ 1 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    linarith [hΔT_pos]
  have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmul : C * ΔT ^ 2 * (Real.sqrt 2 * (1 / 4)) < (Real.sqrt 2 * (1 / 8)) * ΔT := by
    calc C * ΔT ^ 2 * (Real.sqrt 2 * (1 / 4))
        = (C * ΔT) * (Real.sqrt 2 * (1 / 4) * ΔT) := by ring
      _ < (1 / 4) * (Real.sqrt 2 * (1 / 4) * ΔT) :=
          mul_lt_mul_of_pos_right h_prod (by positivity)
      _ < (Real.sqrt 2 * (1 / 8)) * ΔT := by nlinarith
  linarith [hcon1, hspec, hmul]

private lemma fin2_not_uniform_quadratic_stab {J : ℕ} (hJ : 1 ≤ J)
    (G : ℝ → EuclideanSpace ℝ (Fin (4 - 2)) → EuclideanSpace ℝ (Fin (4 - 2))) :
    ¬ (∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ (u₀ : EuclideanSpace ℝ (Fin (4 - 2))) (k n : ℕ),
        ‖pararealIter (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J)
            u₀ (seqTraj (fun _ ↦ G ΔT) u₀) (k + 1) (n + 1)‖ ≤
          ‖u₀‖ + C * ((n : ℝ) + 1) * ΔT ^ 2 *
            Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
              (fun j ↦ ‖pararealIter (fun _ ↦ G ΔT)
                (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J)
                u₀ (seqTraj (fun _ ↦ G ΔT) u₀) k j‖)) := by
  rintro ⟨C, _, hC⟩
  let ΔT : ℝ := min (1 / 32) (1 / (4 * (C + 1)))
  have hΔT_pos : 0 < ΔT := lt_min (by norm_num) (by positivity)
  have hΔT_32 : ΔT ≤ 1 / 32 := min_le_left _ _
  have hbounds := fine2_multi_step hΔT_pos hΔT_32 hJ
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hdt : 0 < ΔT / (J : ℝ) := div_pos hΔT_pos hJ_pos
  let f : ℝ → ℝ := fun a ↦ (nonlinApprox1Step 4 1 (ΔT / (J : ℝ)) (1 / 4) (vec2 a)) 0
  have hspec := hC hΔT_pos (hΔT_32.trans (by norm_num)) (vec2 (1 / 4)) 0 0
  have h11 : pararealIter (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J)
      (vec2 (1 / 4)) (seqTraj (fun _ ↦ G ΔT) (vec2 (1 / 4))) 1 1 =
      vec2 (f^[J] (1 / 4)) := by
    rw [pararealIter_succ, pararealStep_succ, pararealStep_zero, pararealIter_zero,
      seqTraj_zero, ← add_sub_assoc, add_sub_cancel_left, nonlinApprox1FineOp_def]
    exact iter_step_fin2_eq_vec2 hdt J (1 / 4)
  have hsup0 : Finset.sup' (Finset.range 1) Finset.nonempty_range_add_one
      (fun j ↦ ‖pararealIter (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J)
        (vec2 (1 / 4)) (seqTraj (fun _ ↦ G ΔT) (vec2 (1 / 4))) 0 j‖) =
      Real.sqrt 2 * (1 / 4) := by
    simp only [Finset.range_one, Finset.sup'_singleton, pararealIter_zero, seqTraj_zero]
    rw [norm_vec2]
    norm_num
  have hnn : 0 ≤ f^[J] (1 / 4) := by linarith [hbounds.1]
  change ‖pararealIter (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J)
      (vec2 (1 / 4)) (seqTraj (fun _ ↦ G ΔT) (vec2 (1 / 4))) 1 1‖ ≤
    ‖vec2 (1 / 4)‖ + C * ((0 : ℕ) + 1) * ΔT ^ 2 *
      Finset.sup' (Finset.range 1) Finset.nonempty_range_add_one
        (fun j ↦ ‖pararealIter (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J)
          (vec2 (1 / 4)) (seqTraj (fun _ ↦ G ΔT) (vec2 (1 / 4))) 0 j‖) at hspec
  rw [h11, hsup0, norm_vec2, norm_vec2, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    abs_of_nonneg hnn] at hspec
  have h_prod : C * ΔT < 1 / 4 := by
    have h1 : (4 * (C + 1)) * ΔT ≤ 1 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    linarith [hΔT_pos]
  have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmul : C * (((0 : ℕ) : ℝ) + 1) * ΔT ^ 2 * (Real.sqrt 2 * (1 / 4)) <
      Real.sqrt 2 * ((1 / 8) * ΔT) := by
    calc C * (((0 : ℕ) : ℝ) + 1) * ΔT ^ 2 * (Real.sqrt 2 * (1 / 4))
        = (C * ΔT) * (Real.sqrt 2 * (1 / 4) * ΔT) := by norm_num; ring
      _ < (1 / 4) * (Real.sqrt 2 * (1 / 4) * ΔT) :=
          mul_lt_mul_of_pos_right h_prod (by positivity)
      _ < Real.sqrt 2 * ((1 / 8) * ΔT) := by nlinarith
  have hlb : Real.sqrt 2 * (1 / 4 + (1 / 8) * ΔT) ≤ Real.sqrt 2 * f^[J] (1 / 4) :=
    mul_le_mul_of_nonneg_left hbounds.1 hrt2.le
  linarith

private lemma fin2_not_uniform_quadratic_conv {J : ℕ} (hJ : 1 ≤ J)
    (G : ℝ → EuclideanSpace ℝ (Fin (4 - 2)) → EuclideanSpace ℝ (Fin (4 - 2))) (g β : ℝ → ℝ)
    (hg : ∀ {ΔT : ℝ}, 0 < ΔT → 0 ≤ g ΔT ∧ g ΔT ≤ 1)
    (hG : ∀ {ΔT : ℝ}, 0 < ΔT → ∀ a : ℝ, G ΔT (vec2 a) = vec2 (g ΔT * a))
    (hβ : ∀ {ΔT : ℝ}, 0 < ΔT → β ΔT < 1) :
    ¬ (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ (u₀ : EuclideanSpace ℝ (Fin (4 - 2))) (k : ℕ),
        Finset.sup' (Finset.Icc 1 2) (Finset.nonempty_Icc.mpr (by omega))
            (fun j ↦ ‖NumericalAnalysis.Parareal.pararealError
              (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J) u₀ (k + 1) j‖) ≤
          (C₁ * ΔT ^ 2) ^ (k + 1) *
            min (((1 - β ΔT ^ (2 - 1)) / (1 - β ΔT)) ^ (k + 1))
              ((Nat.choose (2 - 1) (k + 1) : ℕ) : ℝ) *
            Finset.sup' (Finset.Icc 1 2) (Finset.nonempty_Icc.mpr (by omega))
              (fun j ↦ ‖NumericalAnalysis.Parareal.pararealError
                (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J) u₀ 0 j‖)) := by
  rintro ⟨C₁, _, hC1⟩
  let ΔT : ℝ := min (1 / 32) (1 / (32 * (C₁ + 1)))
  have hΔT_pos : 0 < ΔT := lt_min (by norm_num) (by positivity)
  have hΔT_32 : ΔT ≤ 1 / 32 := min_le_left _ _
  have hcon := fine2_sub_scalar_contraction hΔT_pos hΔT_32 hJ (G ΔT)
    (hg hΔT_pos).1 (hg hΔT_pos).2 (hG hΔT_pos)
  have hspec := hC1 hΔT_pos (hΔT_32.trans (by norm_num)) (vec2 (1 / 4)) 0
  have hβ_lt := hβ hΔT_pos
  have hmin : min (((1 - β ΔT ^ (2 - 1)) / (1 - β ΔT)) ^ (0 + 1))
      ((Nat.choose (2 - 1) (0 + 1) : ℕ) : ℝ) = 1 := by
    have hne : 1 - β ΔT ≠ 0 := by linarith
    simp [div_self hne]
  rw [hmin, pow_one, mul_one] at hspec
  have hmem2 : (2 : ℕ) ∈ Finset.Icc (1 : ℕ) 2 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hE12_le := Finset.le_sup'
    (fun j ↦ ‖NumericalAnalysis.Parareal.pararealError
      (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J) (vec2 (1 / 4)) 1 j‖)
    hmem2
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hsup0 : Finset.sup' (Finset.Icc 1 2) (Finset.nonempty_Icc.mpr (by omega))
      (fun j ↦ ‖NumericalAnalysis.Parareal.pararealError
        (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J) (vec2 (1 / 4)) 0 j‖) =
      max ‖NumericalAnalysis.Parareal.pararealError
          (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J) (vec2 (1 / 4)) 0 1‖
        ‖NumericalAnalysis.Parareal.pararealError
          (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J) (vec2 (1 / 4)) 0 2‖ := by
    simp [hIcc, Finset.sup'_insert, Finset.sup'_singleton]
  have he01 : NumericalAnalysis.Parareal.pararealError
      (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J) (vec2 (1 / 4)) 0 1 =
      nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (vec2 (1 / 4)) - G ΔT (vec2 (1 / 4)) := by
    simp [NumericalAnalysis.Parareal.pararealError_apply]
  have he02 : NumericalAnalysis.Parareal.pararealError
      (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J) (vec2 (1 / 4)) 0 2 =
      nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (vec2 (1 / 4))) -
        G ΔT (G ΔT (vec2 (1 / 4))) := by
    simp [NumericalAnalysis.Parareal.pararealError_apply]
  have he12 : NumericalAnalysis.Parareal.pararealError
      (fun _ ↦ G ΔT) (fun _ ↦ nonlinApprox1FineOp 4 1 ΔT (1 / 4) J) (vec2 (1 / 4)) 1 2 =
      nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (vec2 (1 / 4))) -
        (G ΔT (nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (vec2 (1 / 4))) +
          nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (G ΔT (vec2 (1 / 4))) -
          G ΔT (G ΔT (vec2 (1 / 4)))) := by
    simp [NumericalAnalysis.Parareal.pararealError_apply, ← add_sub_assoc]
  rw [hsup0, he01, he02] at hspec; rw [he12] at hE12_le
  have hmax_pos : 0 < max
      ‖nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (vec2 (1 / 4)) - G ΔT (vec2 (1 / 4))‖
      ‖nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (nonlinApprox1FineOp 4 1 ΔT (1 / 4) J (vec2 (1 / 4))) -
        G ΔT (G ΔT (vec2 (1 / 4)))‖ :=
    lt_max_of_lt_left hcon.2.1
  have h_prod : C₁ * ΔT ^ 2 < (1 / 16 : ℝ) * ΔT := by
    have h1 : (32 * (C₁ + 1)) * ΔT ≤ 1 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    nlinarith [hΔT_pos]
  nlinarith [hE12_le.trans hspec, hcon.2.2.2, mul_lt_mul_of_pos_right h_prod hmax_pos]

private lemma npaIFineOp_eq_fun (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) :
    npaIFineOp Nx h ΔT ε J = nonlinApprox1FineOp Nx h ΔT ε J := by
  ext u x; rw [npaIFineOp_def]

private lemma npaIIFineOp_eq_fun (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) :
    npaIIFineOp Nx h ΔT ε J = nonlinApprox1FineOp Nx h ΔT ε J := by
  ext u x; rw [npaIIFineOp_def]

/-- Multi-node (`Nx = 4`, `2 × 2` tridiagonal) counterexample refuting the `O(ΔT²)` local
truncation error difference bound for `NPA-I` (`h = 1`, `ε = 1 / 4`, for every `1 ≤ J`,
including `2 ≤ J`). -/
theorem npaI_not_quadratic_lte {J : ℕ} (hJ : 1 ≤ J) :
    ¬ (∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ u : EuclideanSpace ℝ (Fin (4 - 2)),
        ‖npaIFineOp 4 1 ΔT (1 / 4) J u - npaICoarseOp 4 1 ΔT (1 / 4) u‖ ≤
          C * ΔT ^ 2 * ‖u‖) := by
  simpa [npaIFineOp_def] using fin2_not_quadratic_lte hJ
    (fun ΔT u ↦ npaICoarseOp 4 1 ΔT (1 / 4) u) (fun ΔT ↦ gFun ΔT (1 / 4) 1 1)
    (fun {ΔT} hΔT ↦ ⟨(gFun_one_bounds hΔT.le 1).1.le, (gFun_one_bounds hΔT.le 1).2⟩)
    (fun {ΔT} hΔT a ↦ by rw [npaICoarseOp_def]; exact coarseAmplification_four_one hΔT.le 1 a)

/-- Multi-node (`Nx = 4`, `2 × 2` tridiagonal) counterexample refuting the `O(ΔT²)` local
truncation error difference bound for the Newton-linearized coarse operator `npaIICoarseOp`
(`h = 1`, `ε = 1 / 4`, for every `1 ≤ J` and `m : ℕ`). -/
theorem npaII_not_quadratic_lte {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    ¬ (∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ u : EuclideanSpace ℝ (Fin (4 - 2)),
        ‖npaIIFineOp 4 1 ΔT (1 / 4) J u - npaIICoarseOp 4 1 ΔT (1 / 4) m u‖ ≤
          C * ΔT ^ 2 * ‖u‖) := by
  simpa [npaIIFineOp_def] using fin2_not_quadratic_lte hJ
    (fun ΔT u ↦ npaIICoarseOp 4 1 ΔT (1 / 4) m u) (fun ΔT ↦ (gFun ΔT (1 / 4) 3 1) ^ m)
    (fun {ΔT} hΔT ↦ ⟨pow_nonneg (gFun_one_bounds hΔT.le 3).1.le m,
      pow_le_one₀ (gFun_one_bounds hΔT.le 3).1.le (gFun_one_bounds hΔT.le 3).2⟩)
    (fun {ΔT} hΔT a ↦ by
      rw [npaIICoarseOp_def, coOpNpa2_def]
      exact coarseAmplification_pow_four_one hΔT.le 3 m a)

/-- Multi-node (`Nx = 4`, `2 × 2` tridiagonal) counterexample refuting the `O(ΔT²)` LTE difference
bound for the literal printed `NPA-II` coarse operator `npaIICoarseOpLit` (`1 ≤ J`, `m : ℕ`). -/
theorem npaII_lit_not_quadratic_lte {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    ¬ (∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ u : EuclideanSpace ℝ (Fin (4 - 2)),
        ‖npaIIFineOp 4 1 ΔT (1 / 4) J u - npaIICoarseOpLit 4 1 ΔT m u‖ ≤
          C * ΔT ^ 2 * ‖u‖) := by
  simpa [npaIIFineOp_def] using fin2_not_quadratic_lte hJ
    (fun ΔT u ↦ npaIICoarseOpLit 4 1 ΔT m u) (fun ΔT ↦ (gFun ΔT 1 3 1) ^ m)
    (fun {ΔT} hΔT ↦ ⟨pow_nonneg (gFun_one_bounds hΔT.le 3).1.le m,
      pow_le_one₀ (gFun_one_bounds hΔT.le 3).1.le (gFun_one_bounds hΔT.le 3).2⟩)
    (fun {ΔT} hΔT a ↦ by
      rw [npaIICoarseOpLit_eq_npaIICoarseOp_one, npaIICoarseOp_def, coOpNpa2_def]
      exact coarseAmplification_pow_four_one hΔT.le 3 m a)

/-- The unlinearized nonlinear coarse scheme `npaIIPureCoarseOp` is not globally nonexpansive on
the multi-node grid `Nx = 4`, `h = 1`, `ΔT = 1 / 32`, `ε = 1 / 4`. -/
theorem not_npaIIPureCoarseOp_nonexpansive :
    ¬ (∀ u v : EuclideanSpace ℝ (Fin (4 - 2)),
      ‖npaIIPureCoarseOp 4 1 (1 / 32) (1 / 4) u - npaIIPureCoarseOp 4 1 (1 / 32) (1 / 4) v‖ ≤
        ‖u - v‖) := by
  intro hne
  obtain ⟨hinc, _, _, _⟩ := fine2_multi_step (ΔT := 1 / 32) (J := 1) (by norm_num) le_rfl le_rfl
  let f : ℝ → ℝ := fun x ↦ (nonlinApprox1Step 4 1 (1 / 32) (1 / 4) (vec2 x)) 0
  have hspec := hne (vec2 (1 / 4)) 0
  have hP0 : npaIIPureCoarseOp 4 1 (1 / 32) (1 / 4) 0 = 0 := by
    rw [npaIIPureCoarseOp_def]
    exact nonlinApprox1Step_zero 4 one_ne_zero (by norm_num) (by norm_num)
  have hP14 : npaIIPureCoarseOp 4 1 (1 / 32) (1 / 4) (vec2 (1 / 4)) = vec2 (f (1 / 4)) := by
    rw [npaIIPureCoarseOp_def]; exact step_fin2_eq_vec2 (by norm_num) (1 / 4)
  have hf14_lb : 1 / 4 + (1 / 8) * (1 / 32 : ℝ) ≤ f (1 / 4) := by
    simpa [f, div_one] using hinc
  have hf14_nn : 0 ≤ f (1 / 4) := by linarith
  rw [hP0, hP14, sub_zero, sub_zero, norm_vec2, norm_vec2, abs_of_nonneg hf14_nn,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hspec
  have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmul := mul_le_mul_of_nonneg_left hf14_lb hrt2.le
  nlinarith

/-- Multi-node (`Nx = 4`, `2 × 2` tridiagonal) counterexample refuting the `ΔT`-uniform `O(ΔT²)`
stability bound for `NPA-I` (`1 ≤ J`, `n = 0`, `k = 0`). -/
theorem npaI_not_uniform_quadratic_stab {J : ℕ} (hJ : 1 ≤ J) :
    ¬ (∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ (u₀ : EuclideanSpace ℝ (Fin (4 - 2))) (k n : ℕ),
        ‖npaIIter 4 1 ΔT (1 / 4) J u₀ (k + 1) (n + 1)‖ ≤
          ‖u₀‖ + C * ((n : ℝ) + 1) * ΔT ^ 2 *
            Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
              (fun j ↦ ‖npaIIter 4 1 ΔT (1 / 4) J u₀ k j‖)) := by
  simpa [npaIIter_def, npaIFineOp_eq_fun] using
    fin2_not_uniform_quadratic_stab hJ (fun ΔT u ↦ npaICoarseOp 4 1 ΔT (1 / 4) u)

/-- Multi-node (`Nx = 4`, `2 × 2` tridiagonal) counterexample refuting the `ΔT`-uniform `O(ΔT²)`
stability claim for `NPA-II` (`1 ≤ J`, `m : ℕ`, `n = 0`, `k = 0`). -/
theorem npaII_not_uniform_quadratic_stab {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    ¬ (∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ (u₀ : EuclideanSpace ℝ (Fin (4 - 2))) (k n : ℕ),
        ‖npaIIIter 4 1 ΔT (1 / 4) J m u₀ (k + 1) (n + 1)‖ ≤
          ‖u₀‖ + C * ((n : ℝ) + 1) * ΔT ^ 2 *
            Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
              (fun j ↦ ‖npaIIIter 4 1 ΔT (1 / 4) J m u₀ k j‖)) := by
  simpa [npaIIIter_def, npaIIFineOp_eq_fun] using
    fin2_not_uniform_quadratic_stab hJ (fun ΔT u ↦ npaIICoarseOp 4 1 ΔT (1 / 4) m u)

/-- Multi-node (`Nx = 4`, `2 × 2` tridiagonal) counterexample refuting the `ΔT`-uniform `O(ΔT²)`
Gander–Vandewalle contraction bound for `NPA-I` (`1 ≤ J`, `N = 2`, `k = 0`). -/
theorem npaI_not_uniform_quadratic_conv {J : ℕ} (hJ : 1 ≤ J) :
    ¬ (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ (u₀ : EuclideanSpace ℝ (Fin (4 - 2))) (k : ℕ),
        let β := ‖coarseAmplification 4 1 ΔT (1 / 4) 1‖
        Finset.sup' (Finset.Icc 1 2) (Finset.nonempty_Icc.mpr (by omega))
            (fun j ↦ ‖npaIError 4 1 ΔT (1 / 4) J u₀ (k + 1) j‖) ≤
          (C₁ * ΔT ^ 2) ^ (k + 1) *
            min (((1 - β ^ (2 - 1)) / (1 - β)) ^ (k + 1))
              ((Nat.choose (2 - 1) (k + 1) : ℕ) : ℝ) *
            Finset.sup' (Finset.Icc 1 2) (Finset.nonempty_Icc.mpr (by omega))
              (fun j ↦ ‖npaIError 4 1 ΔT (1 / 4) J u₀ 0 j‖)) := by
  simp only [npaIError_def, npaIFineOp_eq_fun]
  exact fin2_not_uniform_quadratic_conv hJ
    (fun ΔT u ↦ npaICoarseOp 4 1 ΔT (1 / 4) u) (fun ΔT ↦ gFun ΔT (1 / 4) 1 1)
    (fun ΔT ↦ ‖coarseAmplification 4 1 ΔT (1 / 4) 1‖)
    (fun {ΔT} hΔT ↦ ⟨(gFun_one_bounds hΔT.le 1).1.le, (gFun_one_bounds hΔT.le 1).2⟩)
    (fun {ΔT} hΔT a ↦ by rw [npaICoarseOp_def]; exact coarseAmplification_four_one hΔT.le 1 a)
    (fun {ΔT} hΔT ↦ l2_opNorm_coarseAmplification_lt_one 4 one_ne_zero hΔT (by norm_num) 1)

/-- Multi-node (`Nx = 4`, `2 × 2` tridiagonal) counterexample refuting the `ΔT`-uniform `O(ΔT²)`
Gander–Vandewalle contraction bound for `NPA-II` (`1 ≤ J`, `m : ℕ`, `N = 2`, `k = 0`). -/
theorem npaII_not_uniform_quadratic_conv {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    ¬ (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ 1 / 8 →
      ∀ (u₀ : EuclideanSpace ℝ (Fin (4 - 2))) (k : ℕ),
        let β := ‖coarseAmplification 4 1 ΔT (1 / 4) 3‖
        Finset.sup' (Finset.Icc 1 2) (Finset.nonempty_Icc.mpr (by omega))
            (fun j ↦ ‖npaIIError 4 1 ΔT (1 / 4) J m u₀ (k + 1) j‖) ≤
          (C₂ * ΔT ^ 2) ^ (k + 1) *
            min (((1 - β ^ (2 - 1)) / (1 - β)) ^ (k + 1))
              ((Nat.choose (2 - 1) (k + 1) : ℕ) : ℝ) *
            Finset.sup' (Finset.Icc 1 2) (Finset.nonempty_Icc.mpr (by omega))
              (fun j ↦ ‖npaIIError 4 1 ΔT (1 / 4) J m u₀ 0 j‖)) := by
  simp only [npaIIError_def, npaIIFineOp_eq_fun]
  exact fin2_not_uniform_quadratic_conv hJ
    (fun ΔT u ↦ npaIICoarseOp 4 1 ΔT (1 / 4) m u) (fun ΔT ↦ (gFun ΔT (1 / 4) 3 1) ^ m)
    (fun ΔT ↦ ‖coarseAmplification 4 1 ΔT (1 / 4) 3‖)
    (fun {ΔT} hΔT ↦ ⟨pow_nonneg (gFun_one_bounds hΔT.le 3).1.le m,
      pow_le_one₀ (gFun_one_bounds hΔT.le 3).1.le (gFun_one_bounds hΔT.le 3).2⟩)
    (fun {ΔT} hΔT a ↦ by
      rw [npaIICoarseOp_def, coOpNpa2_def]
      exact coarseAmplification_pow_four_one hΔT.le 3 m a)
    (fun {ΔT} hΔT ↦ l2_opNorm_coarseAmplification_lt_one 4 one_ne_zero hΔT (by norm_num) 3)

/-- Counterexample showing that the falling-factorial expression
`((k + 1)! : ℝ)⁻¹ * ∏ j ∈ Finset.range k, (N - j)` disagrees with `((N - 1).choose (k + 1) : ℝ)`
at `N = 3`, `k = 1` (`1 ≠ 3 / 2`, whereas `choose_pred_eq_prod` gives the corrected factor
`∏ j ∈ Finset.range (k + 1), (N - 1 - j)`). -/
theorem not_remark4_binomial_formula :
    ((Nat.choose (3 - 1) (1 + 1) : ℕ) : ℝ) ≠
      ((Nat.factorial (1 + 1) : ℕ) : ℝ)⁻¹ *
        ∏ j ∈ Finset.range 1, ((3 : ℝ) - (j : ℝ)) := by
  norm_num

end Counterexamples

/-! ### 2. Multi-Mode Non-Vacuity Witness (`Nx = 4`) -/

section Witnesses

/-- Non-vacuity witness on a genuine multi-mode `Nx = 4` (`2 × 2`) system (`h = 1`, `ΔT = 1 / 100`,
`ε = 1 / 4`, `J = 2`, `m = 2`, `N = 3`). -/
theorem npaI_npaII_fin2_witness :
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(1 / 4)]
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    u₁ ≠ 0 ∧
      ‖npaICoarseOp 4 1 (1 / 100) (1 / 4) u₁‖ < ‖u₁‖ ∧
      ‖npaIICoarseOp 4 1 (1 / 100) (1 / 4) 2 u₁‖ < ‖u₁‖ ∧
      (∀ j ≤ 3, npaIError 4 1 (1 / 100) (1 / 4) 2 u₁ 3 j = 0) ∧
      (∀ j ≤ 3, npaIIError 4 1 (1 / 100) (1 / 4) 2 2 u₁ 3 j = 0) ∧
      npaIError 4 1 (1 / 100) (1 / 4) 2 u₂ 0 1 ≠ 0 := by
  intro u₁ u₂
  have hu1 : u₁ ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [u₁] at hval
  have hu2 : u₂ = vec2 (1 / 4) := rfl
  refine ⟨hu1,
    npaIGrowth_strict 4 one_ne_zero (by norm_num) (by norm_num) hu1,
    npaIIGrowth_strict 4 one_ne_zero (by norm_num) (by norm_num) (by omega) hu1,
    fun j hj ↦ npaI_finite_step_convergence 4 1 (1 / 100) (1 / 4) 2 u₁ hj,
    fun j hj ↦ npaII_finite_step_convergence 4 1 (1 / 100) (1 / 4) 2 2 u₁ hj, ?_⟩
  obtain ⟨hinc, _, _, _⟩ :=
    fine2_multi_step (ΔT := 1 / 100) (J := 2) (by norm_num) (by norm_num) (by omega)
  have hF_0 : 1 / 4 < (npaIFineOp 4 1 (1 / 100) (1 / 4) 2 u₂) 0 := by
    rw [npaIFineOp_def, nonlinApprox1FineOp_def, hu2]
    rw [iter_step_fin2_eq_vec2 (by norm_num : (0 : ℝ) < (1 / 100 : ℝ) / ((2 : ℕ) : ℝ)) 2 (1 / 4),
      vec2_zero]
    linarith
  have hG_0 : (npaICoarseOp 4 1 (1 / 100) (1 / 4) u₂) 0 < 1 / 4 := by
    rw [npaICoarseOp_def, hu2]
    rw [coarseAmplification_four_one (by norm_num : (0 : ℝ) ≤ 1 / 100) 1 (1 / 4),
      vec2_zero, gFun_def]
    norm_num
  intro herr0
  simp only [npaIError_apply, npaIExact_def, npaIIter_def,
    seqTraj_succ, seqTraj_zero, pararealIter_zero, sub_eq_zero] at herr0
  linarith [congr_fun (congr_arg WithLp.ofLp herr0) 0]

end Witnesses

end Papers.arxiv_2304_14074
