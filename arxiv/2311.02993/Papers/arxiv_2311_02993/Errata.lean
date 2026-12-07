module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Sabirov, "The nonlinear stationary
   differential equations with fractional order $1<\alpha<2$ on metric star graphs",
   arXiv:2311.02993, https://arxiv.org/abs/2311.02993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02993.Inhomogeneous

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Statement Discrepancies

Provides Lean 4 counterexamples on genuine Mathlib and PaperLib carriers satisfying all
standing paper assumptions for the mathematical discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2311_02993.paperDef2LeftDeriv`,
  `Papers.arxiv_2311_02993.erratum_def2_prefactor`,
  `Papers.arxiv_2311_02993.paperDef2RightDeriv`,
  `Papers.arxiv_2311_02993.erratum_def2_right_prefactor`: counterexamples to the
  $\Gamma(1-\alpha)$ prefactor in Definition 2 (Eqs. (3)–(4)).
- `Papers.arxiv_2311_02993.erratum_esol2_unsubscripted_lambda`,
  `Papers.arxiv_2311_02993.erratum_esol2_negative_lambda`: counterexamples to unsubscripted
  $\lambda$ in Eq. (12) and $\lambda \neq 0$ without positivity.
- `Papers.arxiv_2311_02993.PrintedHomogKirchhoffCompat`,
  `Papers.arxiv_2311_02993.erratum_streq2_missing_alpha`: counterexample showing the missing
  $-\alpha$ in the $L_j$ exponent of Eq. (14).
- `Papers.arxiv_2311_02993.erratum_theorem1_unconditional`,
  `Papers.arxiv_2311_02993.erratum_theorem1_kirchhoff_necessity`: counterexamples showing
  Theorem 1 requires both `HomogLengthCompat` and `HomogKirchhoffCompat`.
- `Papers.arxiv_2311_02993.PrintedInhomogKirchhoffCompat`,
  `Papers.arxiv_2311_02993.erratum_streq4_order_alpha`,
  `Papers.arxiv_2311_02993.erratum_theorem2_amplitude_unsolvable`,
  `Papers.arxiv_2311_02993.erratum_theorem2_unconditional`,
  `Papers.arxiv_2311_02993.erratum_symmetric_inhomog_requires_weight`: counterexamples showing
  the Eq. (21) order discrepancy, Theorem 2 amplitude and vertex compatibility necessity,
  and weighted-amplitude equality necessity in the symmetric inhomogeneous case.

## Source correspondence

- `main.tex` (`arXiv:2311.02993`): Eq. (3), Theorem 1, line 131,
  Theorem 2.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical exposition.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_02993

/-- Literal Definition 2 left-sided derivative expression from Eq. (3) with the printed
prefactor $1 / \Gamma(1 - \alpha)$ for $n = [\alpha] + 1 = 2$. -/
@[expose] noncomputable def paperDef2LeftDeriv (α a : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ *
    iteratedDeriv 2 (fun u : ℝ ↦ ∫ t in a..u, y t / (u - t) ^ (α - 2 + 1)) x

lemma paperDef2LeftDeriv_def (α a : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    paperDef2LeftDeriv α a y x =
      (Real.Gamma (1 - α))⁻¹ *
        iteratedDeriv 2 (fun u : ℝ ↦ ∫ t in a..u, y t / (u - t) ^ (α - 2 + 1)) x := rfl

/-- **Erratum 1 counterexample:** for $\alpha = 3/2$ ($n = 2$), $y(t) = t^2$,
and $x = 1$, the printed prefactor $1/\Gamma(1-\alpha)$ produces $-\frac{1}{2}$ times the true
Riemann–Liouville derivative $D_{0,x}^{3/2}(t^2)(1) > 0$. -/
theorem erratum_def2_prefactor :
    let α : ℝ := 3 / 2
    let y : ℝ → ℝ := fun t ↦ t ^ 2
    paperDef2LeftDeriv α 0 y 1 ≠ riemannLiouvilleDerivOrder 2 α 0 y 1 := by
  intro α y
  have hev : (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, y t / (u - t) ^ (α - 2 + 1)) =ᶠ[𝓝 (1 : ℝ)]
      fun u : ℝ ↦ Real.Gamma (2 - α) * riemannLiouvilleIntegral (2 - α) 0 y u := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with u hu
    rw [riemannLiouvilleIntegral_eq_div_integral y hu.le]
    have hG : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num [α])).ne'
    have hexp : 1 - (2 - α) = α - 2 + 1 := by ring
    rw [hexp, ← mul_assoc, mul_inv_cancel₀ hG, one_mul]
  have hderiv : iteratedDeriv 2 (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, y t / (u - t) ^ (α - 2 + 1)) 1 =
      Real.Gamma (2 - α) * riemannLiouvilleDerivOrder 2 α 0 y 1 := by
    rw [hev.iteratedDeriv_eq 2]
    change iteratedDeriv 2 (Real.Gamma (2 - α) • riemannLiouvilleIntegral (2 - α) 0 y) 1 = _
    rw [iteratedDeriv_const_smul_field, smul_eq_mul, riemannLiouvilleDerivOrder_def]
    norm_num
  have hG_rel : (Real.Gamma (1 - α))⁻¹ * Real.Gamma (2 - α) = -(1 / 2 : ℝ) := by
    have h1 : (1 - α : ℝ) = -(1 / 2 : ℝ) := by norm_num [α]
    have h2 : (2 - α : ℝ) = -(1 / 2 : ℝ) + 1 := by norm_num [α]
    rw [h1, h2, Real.Gamma_add_one (by norm_num)]
    have hGne : Real.Gamma (-(1 / 2 : ℝ)) ≠ 0 := by
      intro h0
      have hpos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      have h3 : Real.Gamma (1 / 2 : ℝ) = -(1 / 2 : ℝ) * Real.Gamma (-(1 / 2 : ℝ)) := by
        have h12 : (1 / 2 : ℝ) = -(1 / 2 : ℝ) + 1 := by norm_num
        have hne0 : -(1 / 2 : ℝ) ≠ 0 := by norm_num
        nth_rw 1 [h12]
        exact Real.Gamma_add_one hne0
      linarith
    field_simp [hGne]
  have htrue_pos : 0 < riemannLiouvilleDerivOrder 2 α 0 y 1 := by
    have hy : y = fun t : ℝ ↦ (1 : ℝ) * t ^ ((3 : ℝ) - 1) := by
      ext t; simp [y]; norm_num
    rw [hy, riemannLiouvilleDerivOrder_two_rpow (by norm_num [α]) (by norm_num [α])
      (by norm_num [α]) (by norm_num)]
    have hG3 : 0 < Real.Gamma (3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hG32 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by norm_num [α])
    rw [Real.one_rpow, mul_one, one_mul]
    exact div_pos hG3 hG32
  rw [paperDef2LeftDeriv_def, hderiv, ← mul_assoc, hG_rel]
  linarith

/-- Literal Definition 2 right-sided derivative expression from Eq. (4) with the printed
prefactor $1 / \Gamma(1 - \alpha)$ for $n = [\alpha] + 1 = 2$. -/
@[expose] noncomputable def paperDef2RightDeriv (α b : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ * (-1 : ℝ) ^ 2 *
    iteratedDeriv 2 (fun u : ℝ ↦ ∫ t in u..b, y t / (t - u) ^ (α - 2 + 1)) x

lemma paperDef2RightDeriv_def (α b : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    paperDef2RightDeriv α b y x =
      (Real.Gamma (1 - α))⁻¹ * (-1 : ℝ) ^ 2 *
        iteratedDeriv 2 (fun u : ℝ ↦ ∫ t in u..b, y t / (t - u) ^ (α - 2 + 1)) x := rfl

/-- **Erratum 1b counterexample (right-sided Eq. (4)):** for $\alpha = 3/2$ ($n = 2$), $b = 0$,
$y(t) = t^2$, and $x = -1 < 0$, the printed prefactor $1/\Gamma(1-\alpha)$ disagrees with the
true right-sided Riemann–Liouville derivative $D_{x,0}^{3/2}(t^2)(-1)$ (and its complex-order
form `complexRLDerivRight`). -/
theorem erratum_def2_right_prefactor :
    let α : ℝ := 3 / 2
    let y : ℝ → ℝ := fun t ↦ t ^ 2
    paperDef2RightDeriv α 0 y (-1) ≠ riemannLiouvilleDerivRightOrder 2 α 0 y (-1) := by
  intro α y
  have hfun : (fun u : ℝ ↦ ∫ t in u..(0 : ℝ), y t / (t - u) ^ (α - 2 + 1)) =
      fun u : ℝ ↦ ∫ s in (0 : ℝ)..(-u), y s / ((-u) - s) ^ (α - 2 + 1) := by
    ext u
    have h := intervalIntegral.integral_comp_neg (a := u) (b := 0)
      (f := fun s : ℝ ↦ y s / ((-u) - s) ^ (α - 2 + 1))
    simp only [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [y, add_comm, sub_eq_add_neg]
  have hpaper : paperDef2RightDeriv α 0 y (-1) = paperDef2LeftDeriv α 0 y 1 := by
    rw [paperDef2RightDeriv_def, paperDef2LeftDeriv_def, hfun,
      iteratedDeriv_comp_neg 2 (fun v : ℝ ↦ ∫ s in (0 : ℝ)..v, y s / (v - s) ^ (α - 2 + 1)) (-1)]
    norm_num
  have htrue : riemannLiouvilleDerivRightOrder 2 α 0 y (-1) =
      riemannLiouvilleDerivOrder 2 α 0 y 1 := by
    rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub 2 α 0 0 y (-1)]
    simp [y]
  rw [hpaper, htrue]
  exact erratum_def2_prefactor

/-- **Erratum 2a counterexample:** with $\lambda = (3, 1, 2)$, a single shared
unsubscripted parameter $\lambda_{\mathrm{shared}} \neq 0$ in Eq. (12) cannot satisfy the
fractional ODE simultaneously on all three bonds. -/
theorem erratum_esol2_unsubscripted_lambda :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := fun _ ↦ -5
    let m : Fin 3 → ℝ := fun _ ↦ 2
    let L : Fin 3 → ℝ := fun _ ↦ 1
    let lam : Fin 3 → ℝ := ![3, 1, 2]
    IsHomogeneousStarSolutionThree α β m L lam (homogExactSol α β m lam) ∧
      ¬ ∃ lamShared : ℝ, 0 < lamShared ∧
        ∀ j : Fin 3, ∀ x ∈ Ioo 0 (L j),
          let yj : ℝ → ℝ := fun t ↦ homogPowerCoeff α (β j) (m j) lamShared *
            t ^ (gammaExp α (β j) (m j) - 1)
          riemannLiouvilleDerivOrder 2 α 0 yj x = lam j * x ^ (β j) * (yj x) ^ (m j) := by
  intro α β m L lam
  refine ⟨witness_homog_three_bond.2.1, ?_⟩
  rintro ⟨lamShared, hls, hode⟩
  have hadm0 : IsAdmissibleHomogParams α β m L (fun _ ↦ lamShared) := by
    refine ⟨by norm_num [α], by norm_num [α], fun j ↦ ?_⟩
    have hγs : gammaStar α (β j) (m j) - α = 1 / 2 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    exact ⟨by norm_num [m], by rw [hγs]; norm_num, by rw [hγs]; norm_num,
      by norm_num [L], hls⟩
  have h12 : (1 / 2 : ℝ) ∈ Ioo 0 (L 0) := by norm_num [L]
  have heq0 := hode 0 (1 / 2) h12
  have heq1 := hode 1 (1 / 2) (by norm_num [L])
  have htrue0 := homogExactSol_satisfies_ode hadm0 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have htrue1 := homogExactSol_satisfies_ode hadm0 1 (by norm_num : (0 : ℝ) < 1 / 2)
  have h0_pos : 0 < (1 / 2 : ℝ) ^ (β 0) * (homogExactSol α β m (fun _ ↦ lamShared) 0 (1 / 2)) ^
      (m 0) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (homogExactSol_pos hadm0 0 (by norm_num)) _)
  have h1_pos : 0 < (1 / 2 : ℝ) ^ (β 1) * (homogExactSol α β m (fun _ ↦ lamShared) 1 (1 / 2)) ^
      (m 1) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (homogExactSol_pos hadm0 1 (by norm_num)) _)
  change riemannLiouvilleDerivOrder 2 α 0 (homogExactSol α β m (fun _ ↦ lamShared) 0) (1 / 2) =
      lam 0 * (1 / 2 : ℝ) ^ (β 0) * (homogExactSol α β m (fun _ ↦ lamShared) 0 (1 / 2)) ^ (m 0)
    at heq0
  change riemannLiouvilleDerivOrder 2 α 0 (homogExactSol α β m (fun _ ↦ lamShared) 1) (1 / 2) =
      lam 1 * (1 / 2 : ℝ) ^ (β 1) * (homogExactSol α β m (fun _ ↦ lamShared) 1 (1 / 2)) ^ (m 1)
    at heq1
  rw [htrue0] at heq0
  rw [htrue1] at heq1
  have hls0 : lamShared = lam 0 := by
    have hmul : lamShared * ((1 / 2 : ℝ) ^ (β 0) *
        (homogExactSol α β m (fun _ ↦ lamShared) 0 (1 / 2)) ^ (m 0)) =
        lam 0 * ((1 / 2 : ℝ) ^ (β 0) *
          (homogExactSol α β m (fun _ ↦ lamShared) 0 (1 / 2)) ^ (m 0)) := by linarith
    exact mul_right_cancel₀ h0_pos.ne' hmul
  have hls1 : lamShared = lam 1 := by
    have hmul : lamShared * ((1 / 2 : ℝ) ^ (β 1) *
        (homogExactSol α β m (fun _ ↦ lamShared) 1 (1 / 2)) ^ (m 1)) =
        lam 1 * ((1 / 2 : ℝ) ^ (β 1) *
          (homogExactSol α β m (fun _ ↦ lamShared) 1 (1 / 2)) ^ (m 1)) := by linarith
    exact mul_right_cancel₀ h1_pos.ne' hmul
  have h31 : lam 0 = lam 1 := hls0.symm.trans hls1
  norm_num [lam] at h31

/-- **Erratum 2b counterexample:** the standing assumption $\lambda \neq 0$
allows $\lambda = -1$, for which $m = 3$, $\beta = -8$, $\alpha = 3/2$ satisfy
$0 < \gamma^* - \alpha = 1/4 < 1$ yet the radicand $\Gamma(\gamma) / (\lambda \Gamma(\gamma^* + 1))$
is strictly negative, so no real $A$ satisfies
$A^{m-1} = \Gamma(\gamma) / (\lambda \Gamma(\gamma^*+1))$. -/
theorem erratum_esol2_negative_lambda :
    let α : ℝ := 3 / 2
    let β : ℝ := -8
    let m : ℝ := 3
    let lam : ℝ := -1
    1 < α ∧ α < 2 ∧ m ≠ 1 ∧ 0 < gammaStar α β m - α ∧ gammaStar α β m - α < 1 ∧ lam ≠ 0 ∧
      Real.Gamma (gammaExp α β m) / (lam * Real.Gamma (gammaStar α β m + 1)) < 0 ∧
      ¬ ∃ A : ℝ, A ^ (m - 1) =
        Real.Gamma (gammaExp α β m) / (lam * Real.Gamma (gammaStar α β m + 1)) := by
  intro α β m lam
  have hγs : gammaStar α β m - α = 1 / 4 := by
    dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
  have hγ : 0 < gammaExp α β m := by
    dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
  have hG₁ : 0 < Real.Gamma (gammaExp α β m) := Real.Gamma_pos_of_pos hγ
  have hG₂ : 0 < Real.Gamma (gammaStar α β m + 1) := by
    refine Real.Gamma_pos_of_pos ?_
    dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
  have hrad : Real.Gamma (gammaExp α β m) / (lam * Real.Gamma (gammaStar α β m + 1)) < 0 :=
    div_neg_of_pos_of_neg hG₁ (mul_neg_of_neg_of_pos (by norm_num [lam]) hG₂)
  refine ⟨by norm_num [α], by norm_num [α], by norm_num [m], by rw [hγs]; norm_num,
    by rw [hγs]; norm_num, by norm_num [lam], hrad, ?_⟩
  rintro ⟨A, hA⟩
  have hsq : 0 ≤ A ^ (m - 1) := by
    have hm2 : m - 1 = (2 : ℝ) := by norm_num [m]
    rw [hm2]
    have h2 : A ^ (2 : ℝ) = A ^ (2 : ℕ) := Real.rpow_two A
    rw [h2]
    exact sq_nonneg A
  exact not_lt_of_ge hsq (hA ▸ hrad)

/-- Literally printed form of Eq. (14) in Section 4 (`L_j` exponent `γ_j`,
missing `- α`). -/
@[expose] def PrintedHomogKirchhoffCompat (α : ℝ) (β m L lam : Fin 3 → ℝ) : Prop :=
  (lam 0 / (gammaStar α (β 0) (m 0) + 1)) *
      (Real.Gamma (gammaExp α (β 0) (m 0)) /
        Real.Gamma (gammaStar α (β 0) (m 0) + 1)) ^ (1 / (m 0 - 1) + 1) *
      (L 0) ^ (gammaExp α (β 0) (m 0)) =
    (lam 1 / (gammaStar α (β 1) (m 1) + 1)) *
        (Real.Gamma (gammaExp α (β 1) (m 1)) /
          Real.Gamma (gammaStar α (β 1) (m 1) + 1)) ^ (1 / (m 1 - 1) + 1) *
        (L 1) ^ (gammaExp α (β 1) (m 1)) +
      (lam 2 / (gammaStar α (β 2) (m 2) + 1)) *
        (Real.Gamma (gammaExp α (β 2) (m 2)) /
          Real.Gamma (gammaStar α (β 2) (m 2) + 1)) ^ (1 / (m 2 - 1) + 1) *
        (L 2) ^ (gammaExp α (β 2) (m 2))

@[simp, grind =] theorem printedHomogKirchhoffCompat_iff
    (α : ℝ) (β m L lam : Fin 3 → ℝ) :
    PrintedHomogKirchhoffCompat α β m L lam ↔
      (lam 0 / (gammaStar α (β 0) (m 0) + 1)) *
          (Real.Gamma (gammaExp α (β 0) (m 0)) /
            Real.Gamma (gammaStar α (β 0) (m 0) + 1)) ^ (1 / (m 0 - 1) + 1) *
          (L 0) ^ (gammaExp α (β 0) (m 0)) =
        (lam 1 / (gammaStar α (β 1) (m 1) + 1)) *
            (Real.Gamma (gammaExp α (β 1) (m 1)) /
              Real.Gamma (gammaStar α (β 1) (m 1) + 1)) ^ (1 / (m 1 - 1) + 1) *
            (L 1) ^ (gammaExp α (β 1) (m 1)) +
          (lam 2 / (gammaStar α (β 2) (m 2) + 1)) *
            (Real.Gamma (gammaExp α (β 2) (m 2)) /
              Real.Gamma (gammaStar α (β 2) (m 2) + 1)) ^ (1 / (m 2 - 1) + 1) *
            (L 2) ^ (gammaExp α (β 2) (m 2)) := Iff.rfl

/-- **Erratum 3 counterexample:** with $\alpha = 3/2$, $m = (2, 3, 3)$,
$\beta = (-5, -17/2, -17/2)$, and $L_1 = L_2 = 1$, choosing $L_0 < 1$ to satisfy Eq. (13)
and $\lambda_0$ to satisfy the repaired Kirchhoff condition yields a genuine homogeneous solution
that violates the printed Eq. (14) equation. -/
theorem erratum_streq2_missing_alpha :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := ![-5, -17 / 2, -17 / 2]
    let m : Fin 3 → ℝ := ![2, 3, 3]
    let R : ℝ := Real.Gamma (9 / 2) / Real.Gamma 3
    let L₀ : ℝ := (R ^ (1 / 2 : ℝ) / R) ^ (2 / 7 : ℝ)
    let L : Fin 3 → ℝ := ![L₀, 1, 1]
    let lam : Fin 3 → ℝ := ![2 * R ^ (3 / 2 : ℝ) / (R ^ 2 * L₀ ^ (3 : ℝ)), 1, 1]
    IsAdmissibleHomogParams α β m L lam ∧
      IsHomogeneousStarSolutionThree α β m L lam (homogExactSol α β m lam) ∧
      ¬ PrintedHomogKirchhoffCompat α β m L lam := by
  intro α β m R L₀ L lam
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hR_gt1 : 1 < R := by
    have hpi : 1 < Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
    dsimp only [R]; rw [gamma_nine_halves_eq, hG3]; nlinarith
  have hR_pos : 0 < R := by linarith
  have hR_half_lt : R ^ (1 / 2 : ℝ) < R := by
    nth_rw 2 [← Real.rpow_one R]
    exact Real.rpow_lt_rpow_of_exponent_lt hR_gt1 (by norm_num)
  have hbase_pos : 0 < R ^ (1 / 2 : ℝ) / R := div_pos (Real.rpow_pos_of_pos hR_pos _) hR_pos
  have hbase_lt1 : R ^ (1 / 2 : ℝ) / R < 1 := (div_lt_one hR_pos).mpr hR_half_lt
  have hL₀_pos : 0 < L₀ := Real.rpow_pos_of_pos hbase_pos _
  have hL₀_lt1 : L₀ < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt1 (by norm_num)
  have hγs_eq : ∀ j : Fin 3, gammaStar α (β j) (m j) = 2 := fun j ↦ by
    fin_cases j <;> dsimp only [α, β, m] <;> rw [gammaStar_def] <;> norm_num
  have hγ_eq : ∀ j : Fin 3, gammaExp α (β j) (m j) = 9 / 2 := fun j ↦ by
    fin_cases j <;> dsimp only [α, β, m] <;> rw [gammaExp_def] <;> norm_num
  have hadm : IsAdmissibleHomogParams α β m L lam := by
    refine ⟨by norm_num [α], by norm_num [α], fun j ↦ ?_⟩
    have hm_ne : m j ≠ 1 := by fin_cases j <;> norm_num [m]
    have hμ : gammaStar α (β j) (m j) - α = 1 / 2 := by rw [hγs_eq j]; norm_num [α]
    have hLj : 0 < L j := by
      fin_cases j
      · exact hL₀_pos
      · norm_num [L]
      · norm_num [L]
    have hlamj : 0 < lam j := by
      fin_cases j
      · exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR_pos _))
          (mul_pos (pow_pos hR_pos 2) (Real.rpow_pos_of_pos hL₀_pos _))
      · norm_num [lam]
      · norm_num [lam]
    exact ⟨hm_ne, by rw [hμ]; norm_num, by rw [hμ]; norm_num, hLj, hlamj⟩
  have hbase_pow : ∀ j : Fin 3,
      (Real.Gamma (gammaExp α (β j) (m j)) /
        Real.Gamma (gammaStar α (β j) (m j) + 1)) ^ (1 / (m j - 1)) *
          (L j) ^ (gammaExp α (β j) (m j) - 1) = R ^ (1 / 2 : ℝ) := by
    intro j
    rw [hγ_eq j, hγs_eq j]
    have hR_def : Real.Gamma (9 / 2) / Real.Gamma (2 + 1) = R := by
      dsimp only [R]; rw [show (2 : ℝ) + 1 = 3 by norm_num]
    rw [hR_def]
    fin_cases j
    · dsimp only [m, L, L₀]
      norm_num
      rw [← Real.rpow_mul hbase_pos.le,
        show (2 / 7 : ℝ) * (7 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      field_simp [hR_pos.ne']
    · dsimp only [m, L]; norm_num
    · dsimp only [m, L]; norm_num
  have hlen : HomogLengthCompat α β m L :=
    (homogLengthCompat_iff α β m L).mpr fun j k ↦ by rw [hbase_pow j, hbase_pow k]
  have hR_def : Real.Gamma (9 / 2) / Real.Gamma (2 + 1) = R := by
    dsimp only [R]; rw [show (2 : ℝ) + 1 = 3 by norm_num]
  have hkir0 : (lam 0 / (gammaStar α (β 0) (m 0) + 1)) *
      (Real.Gamma (gammaExp α (β 0) (m 0)) /
        Real.Gamma (gammaStar α (β 0) (m 0) + 1)) ^ (1 / (m 0 - 1) + 1) *
      (L 0) ^ (gammaStar α (β 0) (m 0) + 1) = (2 / 3 : ℝ) * R ^ (3 / 2 : ℝ) := by
    rw [hγ_eq 0, hγs_eq 0, hR_def]
    dsimp only [m, L, lam]
    norm_num
    have hL₀_ne : L₀ ^ 3 ≠ 0 := pow_ne_zero 3 hL₀_pos.ne'
    field_simp [hR_pos.ne', hL₀_ne]
  have hkir1 : (lam 1 / (gammaStar α (β 1) (m 1) + 1)) *
      (Real.Gamma (gammaExp α (β 1) (m 1)) /
        Real.Gamma (gammaStar α (β 1) (m 1) + 1)) ^ (1 / (m 1 - 1) + 1) *
      (L 1) ^ (gammaStar α (β 1) (m 1) + 1) = (1 / 3 : ℝ) * R ^ (3 / 2 : ℝ) := by
    rw [hγ_eq 1, hγs_eq 1, hR_def]
    dsimp only [m, L, lam]
    norm_num
  have hkir2 : (lam 2 / (gammaStar α (β 2) (m 2) + 1)) *
      (Real.Gamma (gammaExp α (β 2) (m 2)) /
        Real.Gamma (gammaStar α (β 2) (m 2) + 1)) ^ (1 / (m 2 - 1) + 1) *
      (L 2) ^ (gammaStar α (β 2) (m 2) + 1) = (1 / 3 : ℝ) * R ^ (3 / 2 : ℝ) := by
    rw [hγ_eq 2, hγs_eq 2, hR_def]
    dsimp only [m, L, lam]
    norm_num
  have hkir : HomogKirchhoffCompat (0 : Fin 3) α β m L lam := by
    rw [homogKirchhoffCompat_iff, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)),
      Fin.sum_univ_three, hkir0, hkir1, hkir2]
    ring
  have hsol := (theorem_1 hadm hlen hkir).1
  refine ⟨hadm, hsol, ?_⟩
  intro hprinted
  rw [printedHomogKirchhoffCompat_iff] at hprinted
  have hrhs1 : (lam 1 / (gammaStar α (β 1) (m 1) + 1)) *
      (Real.Gamma (gammaExp α (β 1) (m 1)) /
        Real.Gamma (gammaStar α (β 1) (m 1) + 1)) ^ (1 / (m 1 - 1) + 1) *
      (L 1) ^ (gammaExp α (β 1) (m 1)) = (1 / 3 : ℝ) * R ^ (3 / 2 : ℝ) := by
    rw [hγ_eq 1, hγs_eq 1, hR_def]
    dsimp only [m, L, lam]; norm_num
  have hrhs2 : (lam 2 / (gammaStar α (β 2) (m 2) + 1)) *
      (Real.Gamma (gammaExp α (β 2) (m 2)) /
        Real.Gamma (gammaStar α (β 2) (m 2) + 1)) ^ (1 / (m 2 - 1) + 1) *
      (L 2) ^ (gammaExp α (β 2) (m 2)) = (1 / 3 : ℝ) * R ^ (3 / 2 : ℝ) := by
    rw [hγ_eq 2, hγs_eq 2, hR_def]
    dsimp only [m, L, lam]; norm_num
  have hlhs_lt : (lam 0 / (gammaStar α (β 0) (m 0) + 1)) *
      (Real.Gamma (gammaExp α (β 0) (m 0)) /
        Real.Gamma (gammaStar α (β 0) (m 0) + 1)) ^ (1 / (m 0 - 1) + 1) *
      (L 0) ^ (gammaExp α (β 0) (m 0)) <
      (lam 0 / (gammaStar α (β 0) (m 0) + 1)) *
        (Real.Gamma (gammaExp α (β 0) (m 0)) /
          Real.Gamma (gammaStar α (β 0) (m 0) + 1)) ^ (1 / (m 0 - 1) + 1) *
        (L 0) ^ (gammaStar α (β 0) (m 0) + 1) := by
    have hcoeff_pos : 0 < (lam 0 / (gammaStar α (β 0) (m 0) + 1)) *
        (Real.Gamma (gammaExp α (β 0) (m 0)) /
          Real.Gamma (gammaStar α (β 0) (m 0) + 1)) ^ (1 / (m 0 - 1) + 1) := by
      have hlam0 := (hadm.2.2 0).2.2.2.2
      rw [hγ_eq 0, hγs_eq 0, hR_def]
      exact mul_pos (div_pos hlam0 (by norm_num)) (Real.rpow_pos_of_pos hR_pos _)
    have hexp_lt : (L 0) ^ (gammaExp α (β 0) (m 0)) <
        (L 0) ^ (gammaStar α (β 0) (m 0) + 1) := by
      rw [hγ_eq 0, hγs_eq 0]
      exact Real.rpow_lt_rpow_of_exponent_gt hL₀_pos hL₀_lt1 (by norm_num)
    exact mul_lt_mul_of_pos_left hexp_lt hcoeff_pos
  linarith

/-- **Erratum 4a counterexample (Theorem 1):** for $\alpha = 3/2$, $\beta = -5$, $m = 2$, and
$L = (1, 2, 2)$, admissibility holds for every positive $\lambda$, yet `HomogLengthCompat` fails
and `homogExactSol` violates weight continuity (`HasWeightContinuity`). -/
theorem erratum_theorem1_unconditional (lam : Fin 3 → ℝ) (hlam : ∀ j, 0 < lam j) :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := fun _ ↦ -5
    let m : Fin 3 → ℝ := fun _ ↦ 2
    let L : Fin 3 → ℝ := ![1, 2, 2]
    IsAdmissibleHomogParams α β m L lam ∧
      ¬ HomogLengthCompat α β m L ∧
      ¬ IsHomogeneousStarSolutionThree α β m L lam (homogExactSol α β m lam) := by
  intro α β m L
  have hadm : IsAdmissibleHomogParams α β m L lam := by
    refine ⟨by norm_num [α], by norm_num [α], fun j ↦ ?_⟩
    have hγs : gammaStar α (β j) (m j) - α = 1 / 2 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hLj : 0 < L j := by fin_cases j <;> norm_num [L]
    exact ⟨by norm_num [m], by rw [hγs]; norm_num, by rw [hγs]; norm_num, hLj, hlam j⟩
  have hnot_len : ¬ HomogLengthCompat α β m L := by
    intro hlen
    have h01 := (homogLengthCompat_iff α β m L).mp hlen 0 1
    have hγs0 : gammaStar α (β 0) (m 0) + 1 = 3 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hγ0 : gammaExp α (β 0) (m 0) = 9 / 2 := by
      dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
    rw [hγ0, hγs0] at h01
    dsimp only [m, L] at h01
    norm_num at h01
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    set R := Real.Gamma (9 / 2) / Real.Gamma 3
    have hR_pos : 0 < R :=
      div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
    have h2 : (1 : ℝ) = (2 : ℝ) ^ (7 / 2 : ℝ) := by
      have hmul : R * 1 = R * (2 : ℝ) ^ (7 / 2 : ℝ) := by
        dsimp only [R]; rw [hG3, mul_one]; exact h01
      exact mul_left_cancel₀ hR_pos.ne' hmul
    have hlt : (1 : ℝ) < (2 : ℝ) ^ (7 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith
  refine ⟨hadm, hnot_len, fun hsol ↦ hnot_len ?_⟩
  exact (homogExactSol_hasWeightContinuity_iff hadm).mp hsol.hasWeightContinuity

/-- **Erratum 4b counterexample (Theorem 1 Kirchhoff necessity):** even when `HomogLengthCompat`
holds (symmetric $\beta = -5$, $m = 2$, $L = (1, 1, 1)$), choosing $\lambda = (1, 1, 1)$ satisfies
admissibility while violating `HomogKirchhoffCompat`, so `homogExactSol` is not a solution. -/
theorem erratum_theorem1_kirchhoff_necessity :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := fun _ ↦ -5
    let m : Fin 3 → ℝ := fun _ ↦ 2
    let L : Fin 3 → ℝ := fun _ ↦ 1
    let lam : Fin 3 → ℝ := fun _ ↦ 1
    IsAdmissibleHomogParams α β m L lam ∧
      HomogLengthCompat α β m L ∧
      ¬ HomogKirchhoffCompat (0 : Fin 3) α β m L lam ∧
      ¬ IsHomogeneousStarSolutionThree α β m L lam (homogExactSol α β m lam) := by
  intro α β m L lam
  have hadm : IsAdmissibleHomogParams α β m L lam := by
    refine ⟨by norm_num [α], by norm_num [α], fun j ↦ ?_⟩
    have hγs : gammaStar α (β j) (m j) - α = 1 / 2 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    exact ⟨by norm_num [m], by rw [hγs]; norm_num, by rw [hγs]; norm_num,
      by norm_num [L], by norm_num [lam]⟩
  have hlen : HomogLengthCompat α β m L := fun _ _ ↦ rfl
  have hnot_kir : ¬ HomogKirchhoffCompat (0 : Fin 3) α β m L lam := by
    intro hkir
    rw [homogKirchhoffCompat_iff, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)),
      Fin.sum_univ_three] at hkir
    have hγs : ∀ j : Fin 3, gammaStar α (β j) (m j) + 1 = 3 := fun _ ↦ by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hγ : ∀ j : Fin 3, gammaExp α (β j) (m j) = 9 / 2 := fun _ ↦ by
      dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
    simp only [hγs, hγ, L, lam, m] at hkir
    norm_num at hkir
    exact (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 2)).ne' hkir
  refine ⟨hadm, hlen, hnot_kir, fun hsol ↦ hnot_kir ?_⟩
  exact (homogExactSol_hasGeneralizedKirchhoffFlux_iff (0 : Fin 3) hadm).mp
    ((hasGeneralizedKirchhoffFlux_fin3_iff α m L lam _).mpr hsol.hasGeneralizedKirchhoffFluxThree)

/-- Literally printed form of Eq. (21) in Section 5 (using $\Gamma(\gamma_j - \alpha)$ and
$L_j^{\gamma_j - \alpha - 1}$ instead of $\Gamma(\gamma_j - \alpha + 1)$ and $L_j^{\gamma_j -
\alpha}$). -/
@[expose] def PrintedInhomogKirchhoffCompat (α : ℝ) (β m L lam A : Fin 3 → ℝ) : Prop :=
  (lam 0) ^ (m 0 / (m 0 - 1)) * A 0 *
      (Real.Gamma (gammaExp α (β 0) (m 0)) /
        Real.Gamma (gammaExp α (β 0) (m 0) - α)) *
      (L 0) ^ (gammaExp α (β 0) (m 0) - α - 1) =
    (lam 1) ^ (m 1 / (m 1 - 1)) * A 1 *
        (Real.Gamma (gammaExp α (β 1) (m 1)) /
          Real.Gamma (gammaExp α (β 1) (m 1) - α)) *
        (L 1) ^ (gammaExp α (β 1) (m 1) - α - 1) +
      (lam 2) ^ (m 2 / (m 2 - 1)) * A 2 *
        (Real.Gamma (gammaExp α (β 2) (m 2)) /
          Real.Gamma (gammaExp α (β 2) (m 2) - α)) *
        (L 2) ^ (gammaExp α (β 2) (m 2) - α - 1)

@[simp, grind =] theorem printedInhomogKirchhoffCompat_iff
    (α : ℝ) (β m L lam A : Fin 3 → ℝ) :
    PrintedInhomogKirchhoffCompat α β m L lam A ↔
      (lam 0) ^ (m 0 / (m 0 - 1)) * A 0 *
          (Real.Gamma (gammaExp α (β 0) (m 0)) /
            Real.Gamma (gammaExp α (β 0) (m 0) - α)) *
          (L 0) ^ (gammaExp α (β 0) (m 0) - α - 1) =
        (lam 1) ^ (m 1 / (m 1 - 1)) * A 1 *
            (Real.Gamma (gammaExp α (β 1) (m 1)) /
              Real.Gamma (gammaExp α (β 1) (m 1) - α)) *
            (L 1) ^ (gammaExp α (β 1) (m 1) - α - 1) +
          (lam 2) ^ (m 2 / (m 2 - 1)) * A 2 *
            (Real.Gamma (gammaExp α (β 2) (m 2)) /
              Real.Gamma (gammaExp α (β 2) (m 2) - α)) *
            (L 2) ^ (gammaExp α (β 2) (m 2) - α - 1) := Iff.rfl

/-- **Erratum 5a counterexample:** even when $L = (1, 1, 1)$, taking
$\alpha = 3/2$, $m = (2, 3, 3)$, and $\beta = (-5, -8, -8)$ yields $\gamma_0 - \alpha = 3 \neq
11/4 = \gamma_1 - \alpha = \gamma_2 - \alpha$; a genuine inhomogeneous solution satisfies the
repaired `InhomogKirchhoffCompat` while violating `PrintedInhomogKirchhoffCompat`. -/
theorem erratum_streq4_order_alpha :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := ![-5, -8, -8]
    let m : Fin 3 → ℝ := ![2, 3, 3]
    let L : Fin 3 → ℝ := ![1, 1, 1]
    let lam₀ : ℝ := 2 * (Real.Gamma (17 / 4) / Real.Gamma (15 / 4)) /
      (Real.Gamma (9 / 2) / Real.Gamma 4)
    let lam : Fin 3 → ℝ := ![lam₀, 1, 1]
    let A : Fin 3 → ℝ := fun j ↦ (lam j) ^ (-1 / (m j - 1))
    let b : Fin 3 → ℝ := fun j ↦
      A j * (Real.Gamma (gammaExp α (β j) (m j)) /
        Real.Gamma (gammaStar α (β j) (m j) + 1)) - lam j * (A j) ^ (m j)
    IsAdmissibleInhomogParams α β m L lam ∧
      (∀ j, 0 < A j ∧ SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) (A j)) ∧
      IsInhomogeneousStarSolutionThree α β m L lam b (inhomogNu α β m)
        (inhomogExactSol A α β m) ∧
      ¬ PrintedInhomogKirchhoffCompat α β m L lam A := by
  intro α β m L lam₀ lam A b
  have hlam₀_pos : 0 < lam₀ :=
    div_pos (mul_pos (by norm_num) (div_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))))
      (div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num)))
  have hadm : IsAdmissibleInhomogParams α β m L lam := by
    refine ⟨by norm_num [α], by norm_num [α], fun j ↦ ?_⟩
    have hm_pos : 0 < m j := by fin_cases j <;> norm_num [m]
    have hm_ne : m j ≠ 1 := by fin_cases j <;> norm_num [m]
    have hμ0 : 0 < gammaStar α (β j) (m j) - α := by
      fin_cases j <;> dsimp only [α, β, m] <;> rw [gammaStar_def] <;> norm_num
    have hμ1 : gammaStar α (β j) (m j) - α < 1 := by
      fin_cases j <;> dsimp only [α, β, m] <;> rw [gammaStar_def] <;> norm_num
    have hlamj : 0 < lam j := by
      fin_cases j
      · exact hlam₀_pos
      · norm_num [lam]
      · norm_num [lam]
    exact ⟨hm_pos, hm_ne, hμ0, hμ1, by fin_cases j <;> norm_num [L], hlamj⟩
  have hA_pos : ∀ j, 0 < A j := fun j ↦
    Real.rpow_pos_of_pos (hadm.2.2 j).2.2.2.2.2 _
  have hamp : ∀ j, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) (A j) := by
    intro j
    obtain ⟨_, hm, hμ₀, _, _, _⟩ := hadm.2.2 j
    rw [satisfiesAmplitudeEq_iff_eq hadm.1 hm hμ₀]
    dsimp only [b]
    ring
  have hwt_val : ∀ j : Fin 3, (lam j) ^ (1 / (m j - 1)) * A j = 1 := by
    intro j
    have hlamj : 0 < lam j := (hadm.2.2 j).2.2.2.2.2
    dsimp only [A]
    rw [← Real.rpow_add hlamj]
    have hexp : 1 / (m j - 1) + -1 / (m j - 1) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hL1 : ∀ j : Fin 3, L j = 1 := fun j ↦ by fin_cases j <;> norm_num [L]
  have hwt : InhomogWeightCompat α β m L lam A :=
    (inhomogWeightCompat_iff α β m L lam A).mpr fun j k ↦ by
      rw [hL1 j, hL1 k, Real.one_rpow, Real.one_rpow, mul_one, mul_one, hwt_val j, hwt_val k]
  have hflux_coeff : ∀ j : Fin 3, (lam j) ^ (m j / (m j - 1)) * A j = lam j := by
    intro j
    obtain ⟨_, hm, _, _, _, hlamj⟩ := hadm.2.2 j
    have hm_split : (lam j) ^ (m j / (m j - 1)) = lam j * (lam j) ^ (1 / (m j - 1)) := by
      have h1 : lam j * (lam j) ^ (1 / (m j - 1)) = (lam j) ^ (1 + 1 / (m j - 1)) := by
        rw [Real.rpow_add hlamj, Real.rpow_one]
      rw [h1]; congr 1; field_simp [sub_ne_zero.mpr hm]; ring
    rw [hm_split, mul_assoc, hwt_val j, mul_one]
  have hγ0 : gammaExp α (β 0) (m 0) = 9 / 2 := by
    dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
  have hγ1 : gammaExp α (β 1) (m 1) = 17 / 4 := by
    dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
  have hγ2 : gammaExp α (β 2) (m 2) = 17 / 4 := by
    dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
  have hkir : InhomogKirchhoffCompat (0 : Fin 3) α β m L lam A := by
    rw [inhomogKirchhoffCompat_iff, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)),
      Fin.sum_univ_three]
    simp only [hflux_coeff, hL1, Real.one_rpow, mul_one]
    rw [hγ0, hγ1, hγ2]
    dsimp only [α, lam, lam₀]
    norm_num
    have hG4 : Real.Gamma 4 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG92 : Real.Gamma (9 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG4, hG92]
    ring
  have hsol := (theorem_2 hadm hA_pos hamp hwt hkir).1
  refine ⟨hadm, fun j ↦ ⟨hA_pos j, hamp j⟩, hsol, ?_⟩
  intro hprinted
  rw [printedInhomogKirchhoffCompat_iff] at hprinted
  simp only [hflux_coeff, hL1, Real.one_rpow, mul_one] at hprinted
  rw [hγ0, hγ1, hγ2] at hprinted
  dsimp only [α, lam, lam₀] at hprinted
  have hG4_val : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG154_rec : Real.Gamma (15 / 4) = (11 / 4) * Real.Gamma (11 / 4) := by
    rw [show (15 / 4 : ℝ) = 11 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  norm_num [hG4_val] at hprinted
  rw [hG154_rec] at hprinted
  have hpos : 0 < Real.Gamma (17 / 4) / Real.Gamma (11 / 4) :=
    div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
  have hG114_ne : Real.Gamma (11 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG92_ne : Real.Gamma (9 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have heq : (24 / 11 : ℝ) * (Real.Gamma (17 / 4) / Real.Gamma (11 / 4)) =
      2 * (Real.Gamma (17 / 4) / Real.Gamma (11 / 4)) := by
    field_simp [hG114_ne, hG92_ne] at hprinted ⊢
    linarith
  linarith

/-- **Erratum 5b counterexample (Theorem 2 amplitude solvability):** for admissible symmetric
parameters $\alpha = 3/2$, $\beta = -5$, $m = 2$, $L = 1$, $\lambda = (2, 1, 1)$ (so
$\lambda_0 = \lambda_1 + \lambda_2$), taking $b_j = 100$ leaves `SatisfiesAmplitudeEq` with
no positive real root (indeed no real root at all) because $A^2 - R A + 100 > 0$ for all $A$,
and consequently `inhomogExactSol` cannot solve the inhomogeneous problem for any $A > 0$. -/
theorem erratum_theorem2_amplitude_unsolvable :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := fun _ ↦ -5
    let m : Fin 3 → ℝ := fun _ ↦ 2
    let L : Fin 3 → ℝ := fun _ ↦ 1
    let lam : Fin 3 → ℝ := ![2, 1, 1]
    let b : Fin 3 → ℝ := fun _ ↦ 100
    IsAdmissibleInhomogParams α β m L lam ∧
      (∀ A : ℝ, ¬ SatisfiesAmplitudeEq α (β 1) (m 1) (lam 1) (b 1) A) ∧
      ¬ ∃ A : Fin 3 → ℝ, (∀ j, 0 < A j) ∧
        IsInhomogeneousStarSolutionThree α β m L lam b (inhomogNu α β m)
          (inhomogExactSol A α β m) := by
  intro α β m L lam b
  have hadm : IsAdmissibleInhomogParams α β m L lam := by
    refine ⟨by norm_num [α], by norm_num [α], fun j ↦ ?_⟩
    have hγs : gammaStar α (β j) (m j) - α = 1 / 2 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hlamj : 0 < lam j := by fin_cases j <;> norm_num [lam]
    exact ⟨by norm_num [m], by norm_num [m], by rw [hγs]; norm_num, by rw [hγs]; norm_num,
      by norm_num [L], hlamj⟩
  have hR_lt : Real.Gamma (9 / 2) / Real.Gamma 3 < 10 := by
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hpi : Real.sqrt Real.pi < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
    rw [gamma_nine_halves_eq, hG3]
    nlinarith
  have hno_root : ∀ A : ℝ, ¬ SatisfiesAmplitudeEq α (β 1) (m 1) (lam 1) (b 1) A := by
    intro A hamp
    have hm : m 1 ≠ 1 := by norm_num [m]
    have hμ₀ : 0 < gammaStar α (β 1) (m 1) - α := (hadm.2.2 1).2.2.1
    rw [satisfiesAmplitudeEq_iff_eq hadm.1 hm hμ₀] at hamp
    have hγs : gammaStar α (β 1) (m 1) + 1 = 3 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hγ : gammaExp α (β 1) (m 1) = 9 / 2 := by
      dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
    rw [hγ, hγs] at hamp
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    dsimp only [lam, b, m] at hamp
    norm_num [Real.rpow_two] at hamp
    rw [hG3] at hR_lt
    rcases le_or_gt A 0 with hle | hpos
    · have hR_pos : 0 < Real.Gamma (9 / 2) / 2 :=
        div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by norm_num)
      have hmul : A * (Real.Gamma (9 / 2) / 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hR_pos.le
      nlinarith [sq_nonneg A]
    · have hmul : A * (Real.Gamma (9 / 2) / 2) < 10 * A := by nlinarith
      nlinarith [sq_nonneg (A - 5)]
  refine ⟨hadm, hno_root, ?_⟩
  rintro ⟨A, hA_pos, hsol⟩
  have hode := (hsol.2.1 1 (1 / 2) (by norm_num [L])).2.2.2
  have hγ : gammaExp α (β 1) (m 1) = 9 / 2 := by
    dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
  have hγα : 0 < gammaExp α (β 1) (m 1) - α := by rw [hγ]; norm_num [α]
  rw [inhomogExactSol_eq_fun, riemannLiouvilleDerivOrder_two_rpow hadm.1 hadm.2.1 hγα
    (by norm_num)] at hode
  dsimp only at hode
  have hm : m 1 ≠ 1 := by norm_num [m]
  have hμ₀ : 0 < gammaStar α (β 1) (m 1) - α := (hadm.2.2 1).2.2.1
  have hexp_lhs : gammaExp α (β 1) (m 1) - 1 - α = gammaStar α (β 1) (m 1) :=
    gammaExp_sub_one_sub_alpha_eq hm
  have hexp_rhs : β 1 + (gammaExp α (β 1) (m 1) - 1) * m 1 = gammaStar α (β 1) (m 1) := by
    rw [mul_comm]; exact beta_add_mul_gammaExp_sub_one hm
  have hx_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hrhs_pow : (1 / 2 : ℝ) ^ (β 1) *
      (A 1 * (1 / 2 : ℝ) ^ (gammaExp α (β 1) (m 1) - 1)) ^ (m 1) =
      (A 1) ^ (m 1) * (1 / 2 : ℝ) ^ (gammaStar α (β 1) (m 1)) := by
    rw [Real.mul_rpow (hA_pos 1).le (Real.rpow_pos_of_pos hx_pos _).le,
      ← Real.rpow_mul hx_pos.le, mul_left_comm, ← Real.rpow_add hx_pos, hexp_rhs]
  rw [gammaExp_sub_alpha_eq hm, hexp_lhs, inhomogNu_def, mul_assoc (lam 1), hrhs_pow] at hode
  have hcomb : lam 1 * ((A 1) ^ (m 1) * (1 / 2 : ℝ) ^ (gammaStar α (β 1) (m 1))) +
      b 1 * (1 / 2 : ℝ) ^ (gammaStar α (β 1) (m 1)) =
      (lam 1 * (A 1) ^ (m 1) + b 1) * (1 / 2 : ℝ) ^ (gammaStar α (β 1) (m 1)) := by ring
  rw [hcomb] at hode
  have hxpow_pos : 0 < (1 / 2 : ℝ) ^ (gammaStar α (β 1) (m 1)) := Real.rpow_pos_of_pos hx_pos _
  have hcancel : A 1 * (Real.Gamma (gammaExp α (β 1) (m 1)) /
      Real.Gamma (gammaStar α (β 1) (m 1) + 1)) = lam 1 * (A 1) ^ (m 1) + b 1 :=
    mul_right_cancel₀ hxpow_pos.ne' (by linarith)
  exact hno_root (A 1) ((satisfiesAmplitudeEq_iff_eq hadm.1 hm hμ₀).mpr hcancel)

/-- **Erratum 5c counterexample (Theorem 2 vertex compatibility necessity):** even when $b = 0$
(so `SatisfiesAmplitudeEq` admits positive roots for all $\lambda_j > 0$), for admissible
$\alpha = 3/2$, $\beta = -5$, $m = 2$, and $L = (1, 2, 2)$, no positive amplitudes $A_j > 0$
satisfying the amplitude equation can satisfy weight continuity for any $\lambda_j > 0$. -/
theorem erratum_theorem2_unconditional (lam : Fin 3 → ℝ) (hlam : ∀ j, 0 < lam j) :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := fun _ ↦ -5
    let m : Fin 3 → ℝ := fun _ ↦ 2
    let L : Fin 3 → ℝ := ![1, 2, 2]
    let b : Fin 3 → ℝ := fun _ ↦ 0
    IsAdmissibleInhomogParams α β m L lam ∧
      (∀ j, ∃ A₀ > 0, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) A₀) ∧
      ¬ ∃ A : Fin 3 → ℝ, (∀ j, 0 < A j) ∧
        (∀ j, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) (A j)) ∧
        IsInhomogeneousStarSolutionThree α β m L lam b (inhomogNu α β m)
          (inhomogExactSol A α β m) := by
  intro α β m L b
  have hadm : IsAdmissibleInhomogParams α β m L lam := by
    refine ⟨by norm_num [α], by norm_num [α], fun j ↦ ?_⟩
    have hγs : gammaStar α (β j) (m j) - α = 1 / 2 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hLj : 0 < L j := by fin_cases j <;> norm_num [L]
    exact ⟨by norm_num [m], by norm_num [m], by rw [hγs]; norm_num, by rw [hγs]; norm_num, hLj,
      hlam j⟩
  have hroot : ∀ j, ∃ A₀ > 0, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) A₀ := by
    intro j
    exact exists_pos_satisfiesAmplitudeEq_of_one_lt hadm.1 (by norm_num [m])
      (hadm.2.2 j).2.2.1 (hlam j) (by norm_num [b])
  refine ⟨hadm, hroot, ?_⟩
  rintro ⟨A, hA_pos, hamp, hsol⟩
  have hR_val : ∀ j : Fin 3, lam j * A j = Real.Gamma (9 / 2) / Real.Gamma 3 := by
    intro j
    have hm : m j ≠ 1 := by norm_num [m]
    have hμ₀ : 0 < gammaStar α (β j) (m j) - α := (hadm.2.2 j).2.2.1
    have hampj := (satisfiesAmplitudeEq_iff_eq hadm.1 hm hμ₀).mp (hamp j)
    have hγs : gammaStar α (β j) (m j) + 1 = 3 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hγ : gammaExp α (β j) (m j) = 9 / 2 := by
      dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
    rw [hγ, hγs] at hampj
    dsimp only [b, m] at hampj
    rw [add_zero, Real.rpow_two] at hampj
    have heq : A j * (Real.Gamma (9 / 2) / Real.Gamma 3) = A j * (lam j * A j) := by
      linarith
    exact (mul_left_cancel₀ (hA_pos j).ne' heq).symm
  have hwt := ((inhomogExactSol_hasWeightContinuity_iff α β m L lam A).mp
    hsol.hasWeightContinuity) 0 1
  dsimp only [m] at hwt
  norm_num [Real.rpow_one] at hwt
  rw [hR_val 0, hR_val 1] at hwt
  have hR_pos : 0 < Real.Gamma (9 / 2) / Real.Gamma 3 :=
    div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
  have hLpow : (L 0) ^ (gammaExp α (β 0) 2 - 1) = (L 1) ^ (gammaExp α (β 1) 2 - 1) :=
    mul_left_cancel₀ hR_pos.ne' hwt
  rw [gammaExp_def] at hLpow
  dsimp only [α, β, L] at hLpow
  norm_num at hLpow
  have hlt : (1 : ℝ) < (2 : ℝ) ^ (7 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- **Erratum 5d counterexample (line 131 symmetric inhomogeneous case):** even when $m_j = 2$,
$\beta_j = -5$ ($\gamma_j = 9/2$), $L_j = 1$, and $\lambda = (3, 1, 2)$ satisfies
$\lambda_0 = \lambda_1 + \lambda_2$, inhomogeneous forcing $b_j = -1$ produces positive
amplitude-equation roots $A_j > 0$ whose weighted amplitudes $\lambda_j^{1/(m-1)} A_j$ fail to
match at the central vertex (since $\lambda_1 A_1 \neq \lambda_2 A_2$ whenever $\lambda_1 \neq
\lambda_2$ and $b \neq 0$ are equal), so no positive `inhomogExactSol` solves the BVP. -/
theorem erratum_symmetric_inhomog_requires_weight :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := fun _ ↦ -5
    let m : Fin 3 → ℝ := fun _ ↦ 2
    let L : Fin 3 → ℝ := fun _ ↦ 1
    let lam : Fin 3 → ℝ := ![3, 1, 2]
    let b : Fin 3 → ℝ := fun _ ↦ -1
    IsAdmissibleInhomogParams α β m L lam ∧
      lam 0 = ∑ j ∈ Finset.univ.erase (0 : Fin 3), lam j ∧
      (∀ j, ∃ A₀ > 0, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) A₀) ∧
      ¬ ∃ A : Fin 3 → ℝ, (∀ j, 0 < A j) ∧
        (∀ j, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) (A j)) ∧
        IsInhomogeneousStarSolutionThree α β m L lam b (inhomogNu α β m)
          (inhomogExactSol A α β m) := by
  intro α β m L lam b
  have hadm : IsAdmissibleInhomogParams α β m L lam := by
    refine ⟨by norm_num [α], by norm_num [α], fun j ↦ ?_⟩
    have hγs : gammaStar α (β j) (m j) - α = 1 / 2 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hlamj : 0 < lam j := by fin_cases j <;> norm_num [lam]
    exact ⟨by norm_num [m], by norm_num [m], by rw [hγs]; norm_num, by rw [hγs]; norm_num,
      by norm_num [L], hlamj⟩
  have hsum : lam 0 = ∑ j ∈ Finset.univ.erase (0 : Fin 3), lam j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)), Fin.sum_univ_three]
    norm_num [lam]
  have hroot : ∀ j, ∃ A₀ > 0, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) A₀ := fun j ↦
    exists_pos_satisfiesAmplitudeEq_of_one_lt hadm.1 (by norm_num [m])
      (hadm.2.2 j).2.2.1 (hadm.2.2 j).2.2.2.2.2 (by norm_num [b])
  refine ⟨hadm, hsum, hroot, ?_⟩
  rintro ⟨A, hA_pos, hamp, hsol⟩
  have hwt := ((inhomogExactSol_hasWeightContinuity_iff α β m L lam A).mp
    hsol.hasWeightContinuity) 1 2
  dsimp only [m, L] at hwt
  norm_num [Real.rpow_one] at hwt
  set R := Real.Gamma (9 / 2) / Real.Gamma 3
  have hquad : ∀ j : Fin 3, A j * R = lam j * (A j) ^ 2 + (-1) := by
    intro j
    have hm : (2 : ℝ) ≠ 1 := by norm_num
    have hμ₀ : 0 < gammaStar α (β j) 2 - α := (hadm.2.2 j).2.2.1
    have hj := (satisfiesAmplitudeEq_iff_eq hadm.1 hm hμ₀).mp (hamp j)
    have hγs : gammaStar α (β j) 2 + 1 = 3 := by
      dsimp only [α, β]; rw [gammaStar_def]; norm_num
    have hγ : gammaExp α (β j) 2 = 9 / 2 := by
      dsimp only [α, β]; rw [gammaExp_def]; norm_num
    rw [hγ, hγs] at hj
    dsimp only [b, m] at hj
    rw [Real.rpow_two] at hj
    exact hj
  set W : ℝ := lam 1 * A 1
  have hW2 : lam 2 * A 2 = W := hwt.symm
  have h1 := congrArg (fun z ↦ lam 1 * z) (hquad 1)
  have h2 := congrArg (fun z ↦ lam 2 * z) (hquad 2)
  have hlam_eq : lam 1 = lam 2 := by
    have h1' : W * R - W ^ 2 = -lam 1 := by
      dsimp only [W]; linarith
    have h2' : W * R - W ^ 2 = -lam 2 := by
      rw [← hW2]
      have : lam 2 * (A 2 * R) = (lam 2 * A 2) * R := by ring
      have : lam 2 * (lam 2 * (A 2) ^ 2 + -1) = (lam 2 * A 2) ^ 2 - lam 2 := by ring
      linarith
    linarith
  norm_num [lam] at hlam_eq

end Papers.arxiv_2311_02993
