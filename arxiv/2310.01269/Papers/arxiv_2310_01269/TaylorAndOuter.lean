module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, William Verreault,
   "Nonlinear expansions in reproducing kernel Hilbert spaces", arXiv:2310.01269,
   https://arxiv.org/abs/2310.01269, DOI: https://doi.org/10.1007/s43670-023-00069-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01269.HardyExpansion

import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Taylor Series and Outer-Function Unwinding Expansions in $H^p(\mathbb{D})$

Formalizes Sections 4 (`\label{S:taylor}`, lines 442--471) and 6 (`\label{S:outer-expansion}`,
lines 655--682) of Mashreghi--Verreault (`arXiv:2310.01269`) on `Complex.DiskHardySpace p`
($1 < p < \infty$):

1. **Shifts & Taylor Series**: defines the unilateral forward shift
   `forwardShift` ($\mathbf{S} = T_z$) and backward shift `backwardShift` ($\mathbf{Z} =
   T_{\bar{z}}$), proves `norm_forwardShift_le`, `forwardShift_monomial`,
   `backwardShift_monomial_zero`, `backwardShift_monomial_succ`, `taylorCoeffCLM_backwardShift`,
   `backwardShift_comp_forwardShift_eq_id`, and the $H^2$ Hilbert-space adjoint identity
   `backwardShift_adjoint_two`, identifies $I - \mathbf{S}\mathbf{Z}$ with the rank-one projection
   `rankOneK0` ($k_0 \otimes k_0$) in `hardyQ_hInftyCoord_eq`, evaluates
   `hardyQ_hInftyCoord_backwardShift_pow`, and deduces the $H^p$ Taylor series expansion
   `taylor_series_from_hardy_conv_one` (and `taylor_series_apply_of_mem`) from `hardy_conv_one`.
2. **Outer Function Unwinding Series**: defines the outer function
   `bOuter` ($b(z) = (z - 1)/2$), proves `coe_bOuter`, `norm_bOuter_le_one`, outerness
   `isOuterElement_bOuter`, pointwise convergence `tendsto_bOuter_pow_zero`, the $H^p$ unwinding
   series `outer_unwinding_series` (and `outer_unwinding_series_factored`) from `hardy_conv_one`,
   the shift representations `hardyAnalyticToeplitz_bOuter` and `hardyCoAnalyticToeplitz_bOuter`,
   and the defect formula `hardyQ_bOuter_eq`.

## Main declarations

- `Papers.arxiv_2310_01269.forwardShift`, `Papers.arxiv_2310_01269.backwardShift`,
  `Papers.arxiv_2310_01269.norm_forwardShift_le`,
  `Papers.arxiv_2310_01269.forwardShift_monomial`,
  `Papers.arxiv_2310_01269.backwardShift_monomial_zero`,
  `Papers.arxiv_2310_01269.backwardShift_monomial_succ`,
  `Papers.arxiv_2310_01269.taylorCoeffCLM_backwardShift`,
  `Papers.arxiv_2310_01269.backwardShift_comp_forwardShift_eq_id`,
  `Papers.arxiv_2310_01269.backwardShift_adjoint_two`.
- `Papers.arxiv_2310_01269.rankOneK0`, `Papers.arxiv_2310_01269.hardyQ_hInftyCoord_eq`,
  `Papers.arxiv_2310_01269.hardyQ_hInftyCoord_backwardShift_pow`,
  `Papers.arxiv_2310_01269.taylor_series_from_hardy_conv_one`,
  `Papers.arxiv_2310_01269.taylor_series_apply_of_mem`.
- `Papers.arxiv_2310_01269.bOuter`, `Papers.arxiv_2310_01269.coe_bOuter`,
  `Papers.arxiv_2310_01269.norm_bOuter_le_one`,
  `Papers.arxiv_2310_01269.isOuterElement_bOuter`,
  `Papers.arxiv_2310_01269.tendsto_bOuter_pow_zero`,
  `Papers.arxiv_2310_01269.outer_unwinding_series`,
  `Papers.arxiv_2310_01269.outer_unwinding_series_factored`,
  `Papers.arxiv_2310_01269.hardyAnalyticToeplitz_bOuter`,
  `Papers.arxiv_2310_01269.hardyCoAnalyticToeplitz_bOuter`,
  `Papers.arxiv_2310_01269.hardyQ_bOuter_eq`.

## Source correspondence

In `main.tex` (`arXiv:2310.01269`):
- Section 4 (`\label{S:taylor}`, lines 442--471): `forwardShift`, `backwardShift`,
  `backwardShift_adjoint_two`, `hardyQ_hInftyCoord_eq`, `hardyQ_hInftyCoord_backwardShift_pow`,
  `taylor_series_from_hardy_conv_one`, `taylor_series_apply_of_mem`.
- Section 6 (`\label{S:outer-expansion}`, lines 655--682): `bOuter`, `isOuterElement_bOuter`,
  `tendsto_bOuter_pow_zero`, `outer_unwinding_series`, `outer_unwinding_series_factored`,
  `hardyAnalyticToeplitz_bOuter`, `hardyCoAnalyticToeplitz_bOuter`, `hardyQ_bOuter_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_01269

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open Complex.DiskHardySpace
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

section ShiftsAndTaylorSeries

local instance instTaylorOuterZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The unilateral forward shift $\mathbf{S} = T_z$ on `DiskHardySpace p` ($1 < p < \infty$). -/
def forwardShift (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  hardyAnalyticToeplitz p hp hInftyCoord

/-- The unilateral backward shift $\mathbf{Z} = T_{\bar{z}}$ on `DiskHardySpace p`
($1 < p < \infty$). -/
def backwardShift (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  hardyCoAnalyticToeplitz p hp hInftyCoord

/-- Definitional formula for `forwardShift`. -/
theorem forwardShift_def (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    forwardShift p hp = hardyAnalyticToeplitz p hp hInftyCoord := by rfl

/-- Definitional formula for `backwardShift`. -/
theorem backwardShift_def (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    backwardShift p hp = hardyCoAnalyticToeplitz p hp hInftyCoord := by rfl

/-- Pointwise action of `forwardShift` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem forwardShift_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    forwardShift p hp f z = z * f z := by
  rw [forwardShift_def, hardyAnalyticToeplitz_apply_of_mem p hp hInftyCoord f hz,
    bcfZeroExtend_hInftyCoord_of_mem hz]

/-- Contraction bound `‖forwardShift p hp‖ ≤ 1`. -/
theorem norm_forwardShift_le (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    ‖forwardShift p hp‖ ≤ 1 := by
  rw [forwardShift_def, hardyAnalyticToeplitz_eq_hardyMulOp]
  exact (norm_hardyMulOp_le p hInftyCoord).trans norm_hInftyCoord.le

/-- Forward shift on monomials: $\mathbf{S}(z^n) = z^{n+1}$. -/
@[simp]
theorem forwardShift_monomial (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (n : ℕ) :
    forwardShift p hp (monomial p n) = monomial p (n + 1) := by
  ext z hz
  rw [forwardShift_apply_of_mem p hp _ hz, monomial_apply_of_mem n hz,
    monomial_apply_of_mem (n + 1) hz, pow_succ']

/-- Left-inverse property of the shifts: $\mathbf{Z}\mathbf{S} = I$ on `DiskHardySpace p`. -/
theorem backwardShift_comp_forwardShift_eq_id (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    (backwardShift p hp).comp (forwardShift p hp) =
      ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  rw [backwardShift_def, forwardShift_def, hardyAnalyticToeplitz_eq_hardyMulOp]
  exact hardyCoAnalytic_comp_hardyMulOp_of_isInnerElement p hp isInnerElement_hInftyCoord

/-- Backward shift annihilates the constant monomial $1$: $\mathbf{Z}(1) = 0$. -/
@[simp]
theorem backwardShift_monomial_zero (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    backwardShift p hp (monomial p 0) = 0 := by
  have h0 : cauchyKernel p 0 (Metric.mem_ball_self zero_lt_one) = monomial p 0 := by
    ext z hz
    rw [cauchyKernel_apply_of_mem p (Metric.mem_ball_self zero_lt_one) hz,
      monomial_apply_of_mem 0 hz, star_zero, zero_mul, sub_zero, inv_one, pow_zero]
  rw [backwardShift_def, ← h0,
    hardyCoAnalyticToeplitz_cauchyKernel p hp hInftyCoord (Metric.mem_ball_self zero_lt_one),
    bcfZeroExtend_hInftyCoord_of_mem (Metric.mem_ball_self zero_lt_one), star_zero, zero_smul]

/-- Backward shift lowers positive-degree monomials: $\mathbf{Z}(z^{n+1}) = z^n$. -/
@[simp]
theorem backwardShift_monomial_succ (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (n : ℕ) :
    backwardShift p hp (monomial p (n + 1)) = monomial p n := by
  rw [← forwardShift_monomial p hp n, ← ContinuousLinearMap.comp_apply,
    backwardShift_comp_forwardShift_eq_id p hp, ContinuousLinearMap.id_apply]

/-- Taylor coefficients of `backwardShift p hp f`: the $k$-th Taylor coefficient of $\mathbf{Z} f$
equals the $(k + 1)$-st Taylor coefficient of $f$. -/
@[simp]
theorem taylorCoeffCLM_backwardShift (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (k : ℕ)
    (f : DiskHardySpace p) :
    taylorCoeffCLM p k (backwardShift p hp f) = taylorCoeffCLM p (k + 1) f := by
  let L1 : DiskHardySpace p →L[ℂ] ℂ := (taylorCoeffCLM p k).comp (backwardShift p hp)
  let L2 : DiskHardySpace p →L[ℂ] ℂ := taylorCoeffCLM p (k + 1)
  have hEq : L1 = L2 := by
    refine ContinuousLinearMap.ext fun g ↦ congrFun (Continuous.ext_on (dense_span_monomial p)
      L1.continuous L2.continuous fun x hx ↦ ?_) g
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm
      change taylorCoeffCLM p k (backwardShift p hp (monomial p m)) =
        taylorCoeffCLM p (k + 1) (monomial p m)
      cases m with
      | zero =>
        rw [backwardShift_monomial_zero, map_zero, taylorCoeffCLM_monomial]
        simp
      | succ n =>
        rw [backwardShift_monomial_succ, taylorCoeffCLM_monomial, taylorCoeffCLM_monomial]
        by_cases hkn : k = n
        · subst hkn; simp
        · simp [hkn]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul c x _ hx => simp only [map_smul, hx]
  exact DFunLike.congr_fun hEq f

private lemma forwardShift_eq_toeplitz (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    forwardShift p hp = toeplitz p hp (HInftyBanachAlg.toHardyMultiplierLp hInftyCoord) := by
  ext f z hz
  have hdiff : DifferentiableOn ℂ (bcfZeroExtend hInftyCoord.1) (Metric.ball (0 : ℂ) 1) :=
    (isBoundedHolomorphicOn_bcfZeroExtend hInftyCoord).differentiableOn
  have hbdd :
      BddAbove ((fun w ↦ ‖bcfZeroExtend hInftyCoord.1 w‖) '' Metric.ball (0 : ℂ) 1) :=
    ⟨‖hInftyCoord‖, fun _ ⟨w, _, hw⟩ ↦ hw ▸ norm_bcfZeroExtend_le_norm hInftyCoord w⟩
  rw [forwardShift_def, hardyAnalyticToeplitz_apply_of_mem p hp hInftyCoord f hz,
    toeplitz_toHardyMultiplierLp p hp hInftyCoord (hdiff := hdiff) (hbdd := hbdd),
    mulOp_apply_of_mem hdiff hbdd f hz]

private lemma backwardShift_eq_toeplitz (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    backwardShift p hp =
      toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp hInftyCoord)) := by
  let T1 : DiskHardySpace p →L[ℂ] DiskHardySpace p := backwardShift p hp
  let T2 : DiskHardySpace p →L[ℂ] DiskHardySpace p :=
    toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp hInftyCoord))
  refine ContinuousLinearMap.ext fun f ↦ congrFun (Continuous.ext_on (dense_span_cauchyKernel p)
    T1.continuous T2.continuous fun x hx ↦ ?_) f
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    change backwardShift p hp (cauchyKernel p w hw) =
      toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp hInftyCoord)) (cauchyKernel p w hw)
    rw [backwardShift_def, hardyCoAnalyticToeplitz_cauchyKernel p hp hInftyCoord hw,
      toeplitz_star_cauchyKernel p hp hInftyCoord hw]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

/-- Hilbert-space adjoint relation on $H^2(\mathbb{D})$: $\mathbf{Z} = \mathbf{S}^*$, i.e.,
$\langle f, \mathbf{S} g \rangle_{H^2} = \langle \mathbf{Z} f, g \rangle_{H^2}$. -/
theorem backwardShift_adjoint_two (f g : DiskHardySpace 2) :
    ⟪toHardySpace f, toHardySpace (forwardShift 2 (by norm_num) g)⟫_ℂ =
      ⟪toHardySpace (backwardShift 2 (by norm_num) f), toHardySpace g⟫_ℂ := by
  rw [forwardShift_eq_toeplitz, backwardShift_eq_toeplitz]
  exact inner_toHardySpace_toeplitz (HInftyBanachAlg.toHardyMultiplierLp hInftyCoord) f g

/-- The rank-one projection $k_0 \otimes k_0$ onto constants in `DiskHardySpace p`, mapping
$f \mapsto f(0) \cdot 1$. -/
def rankOneK0 (p : ℝ) [Fact (1 ≤ p)] :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  (evalCLM p 0 (Metric.mem_ball_self zero_lt_one)).smulRight (monomial p 0)

/-- Pointwise formula for `rankOneK0`: `rankOneK0 p f = f 0 • monomial p 0`. -/
@[simp]
theorem rankOneK0_apply (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    rankOneK0 p f = f 0 • monomial p 0 := by rfl

private lemma evalCLM_zero_eq_taylorCoeffCLM_zero (p : ℝ) [Fact (1 ≤ p)]
    (f : DiskHardySpace p) :
    evalCLM p 0 (Metric.mem_ball_self zero_lt_one) f = taylorCoeffCLM p 0 f := by
  rw [evalCLM_apply, taylorCoeffCLM_eq_iteratedDeriv, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, iteratedDeriv_zero]

/-- Pointwise formula for `rankOneK0` in terms of `taylorCoeffCLM p 0`. -/
theorem rankOneK0_eq_taylorCoeffCLM (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    rankOneK0 p f = taylorCoeffCLM p 0 f • monomial p 0 := by
  rw [rankOneK0_apply, ← evalCLM_apply p 0 (Metric.mem_ball_self zero_lt_one) f,
    evalCLM_zero_eq_taylorCoeffCLM_zero]

private lemma hardyQ_eq_id_sub_comp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    hardyQ p hp b = ContinuousLinearMap.id ℂ (DiskHardySpace p) -
      (hardyAnalyticToeplitz p hp b).comp (hardyCoAnalyticToeplitz p hp b) := by
  ext1 f
  have hs := hardy_step0 p hp b f
  rw [_root_.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    hardyAnalyticToeplitz_eq_hardyMulOp]
  exact eq_sub_of_add_eq hs.symm

/-- Operator identities for $Q_z$:
$Q_z = I - \mathbf{S}\mathbf{Z} = k_0 \otimes k_0$ on `DiskHardySpace p` ($1 < p < \infty$). -/
theorem hardyQ_hInftyCoord_eq (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    hardyQ p hp hInftyCoord =
      ContinuousLinearMap.id ℂ (DiskHardySpace p) -
        (forwardShift p hp).comp (backwardShift p hp) ∧
    hardyQ p hp hInftyCoord = rankOneK0 p := by
  have h1 : hardyQ p hp hInftyCoord =
      ContinuousLinearMap.id ℂ (DiskHardySpace p) -
        (forwardShift p hp).comp (backwardShift p hp) :=
    hardyQ_eq_id_sub_comp p hp hInftyCoord
  refine ⟨h1, h1.trans ?_⟩
  let L1 : DiskHardySpace p →L[ℂ] DiskHardySpace p :=
    ContinuousLinearMap.id ℂ (DiskHardySpace p) - (forwardShift p hp).comp (backwardShift p hp)
  let L2 : DiskHardySpace p →L[ℂ] DiskHardySpace p := rankOneK0 p
  refine ContinuousLinearMap.ext fun g ↦ congrFun (Continuous.ext_on (dense_span_monomial p)
    L1.continuous L2.continuous fun x hx ↦ ?_) g
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨m, rfl⟩ := hm
    change monomial p m - forwardShift p hp (backwardShift p hp (monomial p m)) =
      rankOneK0 p (monomial p m)
    rw [rankOneK0_eq_taylorCoeffCLM, taylorCoeffCLM_monomial]
    cases m with
    | zero =>
      rw [backwardShift_monomial_zero, map_zero, sub_zero]
      simp
    | succ n =>
      rw [backwardShift_monomial_succ, forwardShift_monomial, sub_self]
      simp
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

private lemma taylorCoeffCLM_backwardShift_pow (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (n k : ℕ) (f : DiskHardySpace p) :
    taylorCoeffCLM p k ((backwardShift p hp ^ n) f) = taylorCoeffCLM p (k + n) f := by
  induction n generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih (backwardShift p hp f), taylorCoeffCLM_backwardShift, add_assoc]

/-- Action of $Q_z \mathbf{Z}^n$ on `DiskHardySpace p`:
$(I - \mathbf{S}\mathbf{Z}) \mathbf{Z}^n f = \frac{f^{(n)}(0)}{n!} \cdot 1$. -/
theorem hardyQ_hInftyCoord_backwardShift_pow (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (n : ℕ) (f : DiskHardySpace p) :
    hardyQ p hp hInftyCoord ((backwardShift p hp ^ n) f) =
      taylorCoeffCLM p n f • monomial p 0 := by
  rw [(hardyQ_hInftyCoord_eq p hp).2, rankOneK0_eq_taylorCoeffCLM,
    taylorCoeffCLM_backwardShift_pow, zero_add]

private lemma hardyPartialProd_const (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    hardyPartialProd (fun _ ↦ b) n = b ^ n := by
  induction n with
  | zero => rw [hardyPartialProd_zero, pow_zero]
  | succ k ih => rw [hardyPartialProd_succ, ih, pow_succ]

private lemma bcfZeroExtend_pow_of_mem (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    bcfZeroExtend (b ^ n).1 z = (bcfZeroExtend b.1 z) ^ n := by
  induction n with
  | zero => rw [pow_zero, bcfZeroExtend_one_of_mem hz, pow_zero]
  | succ k ih => rw [pow_succ, bcfZeroExtend_mul_of_mem _ _ hz, ih, pow_succ]

private lemma hardyCoAnalyticToeplitz_one (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    hardyCoAnalyticToeplitz p hp 1 = ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  refine ContinuousLinearMap.ext fun f ↦ congrFun (Continuous.ext_on (dense_span_cauchyKernel p)
    (hardyCoAnalyticToeplitz p hp 1).continuous
    (ContinuousLinearMap.id ℂ (DiskHardySpace p)).continuous fun x hx ↦ ?_) f
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    rw [hardyCoAnalyticToeplitz_cauchyKernel p hp 1 hw, bcfZeroExtend_one_of_mem hw, star_one,
      one_smul, ContinuousLinearMap.id_apply]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

private lemma hardyCoAnalyticToeplitz_pow (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    hardyCoAnalyticToeplitz p hp (b ^ n) = hardyCoAnalyticToeplitz p hp b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hardyCoAnalyticToeplitz_one, ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ, ← (hardyCoAnalyticToeplitz_comp p hp (b ^ k) b).2,
      ← ContinuousLinearMap.mul_def, ih, pow_succ]

private lemma hardyMulOp_hInftyCoord_pow_monomial_zero (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    hardyMulOp p (hInftyCoord ^ n) (monomial p 0) = monomial p n := by
  ext z hz
  rw [hardyMulOp_apply_of_mem p _ _ hz, bcfZeroExtend_pow_of_mem hInftyCoord hz n,
    bcfZeroExtend_hInftyCoord_of_mem hz, monomial_apply_of_mem 0 hz, pow_zero, mul_one,
    monomial_apply_of_mem n hz]

/-- **Taylor series expansion in $H^p(\mathbb{D})$** (`\label{S:taylor}`, lines 464--470):
deduced from `hardy_conv_one` with $b_n(z) = z$. -/
theorem taylor_series_from_hardy_conv_one (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (f : DiskHardySpace p) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        taylorCoeffCLM p n f • monomial p n)
      atTop (𝓝 f) := by
  have hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd (fun _ ↦ hInftyCoord) n).1 z)
        atTop (𝓝 0) := fun z hz ↦ by
    simp_rw [hardyPartialProd_const, bcfZeroExtend_pow_of_mem hInftyCoord hz,
      bcfZeroExtend_hInftyCoord_of_mem hz]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hconv := hardy_conv_one p hp (fun _ ↦ hInftyCoord) (fun _ ↦ norm_hInftyCoord.le) hlim f
  refine hconv.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hardyPartialProd_const, hardyCoAnalyticToeplitz_pow, ← backwardShift_def,
    hardyQ_hInftyCoord_backwardShift_pow, map_smul, hardyMulOp_hInftyCoord_pow_monomial_zero]

/-- Pointwise Taylor expansion $f(z) = \sum_{n=0}^\infty \frac{f^{(n)}(0)}{n!}\, z^n$ at every
$z \in \mathbb{D}$, deduced from `taylor_series_from_hardy_conv_one`. -/
theorem taylor_series_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * z ^ n)
      atTop (𝓝 (f z)) := by
  have hev := ((evalCLM p z hz).continuous.tendsto f).comp
    (taylor_series_from_hardy_conv_one p hp f)
  refine hev.congr fun N ↦ ?_
  simp only [Function.comp_apply, map_sum, map_smul, evalCLM_apply, monomial_apply_of_mem _ hz,
    smul_eq_mul, taylorCoeffCLM_eq_iteratedDeriv]

end ShiftsAndTaylorSeries

section OuterUnwindingSeries

local instance instOuterZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The outer multiplier $b(z) = \frac{z - 1}{2}$ in $H^\infty_b(\mathbb{D})$. -/
def bOuter : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  (1 / 2 : ℂ) • (hInftyCoord - 1)

/-- Explicit evaluation of `bOuter` on `Metric.ball (0 : ℂ) 1`: $b(z) = \frac{z - 1}{2}$. -/
theorem coe_bOuter {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bcfZeroExtend bOuter.1 z = (z - 1) / 2 := by
  rw [bcfZeroExtend_of_mem _ hz]
  change (1 / 2 : ℂ) * (hInftyCoord.1 ⟨z, hz⟩ - 1) = (z - 1) / 2
  rw [coe_hInftyCoord_apply]
  ring

/-- Unit-ball bound `‖bOuter‖ ≤ 1`. -/
theorem norm_bOuter_le_one : ‖bOuter‖ ≤ 1 := by
  rw [bOuter, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
  calc (1 / 2 : ℝ) * ‖hInftyCoord - 1‖
      ≤ (1 / 2 : ℝ) * (‖hInftyCoord‖ + ‖(1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = (1 / 2 : ℝ) * (1 + 1) := by
        rw [norm_hInftyCoord, norm_one_hInftyBanachAlg_ball]
    _ = 1 := by norm_num

private lemma hasRadialBoundaryLimitAt_bOuter (t : UnitAddCircle) :
    HasRadialBoundaryLimitAt bOuter t (((AddCircle.toCircle t : ℂ) - 1) / 2) := by
  rw [hasRadialBoundaryLimitAt_iff]
  have hc : Continuous (fun r : ℝ ↦ ((r : ℂ) * (AddCircle.toCircle t : ℂ) - 1) / 2) := by
    fun_prop
  refine ((hc.tendsto' 1 _ (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.1.le]
    exact hr.2
  exact (coe_bOuter hmem).symm

private lemma integrable_log_norm_toCircle_sub_one :
    Integrable (fun t : UnitAddCircle ↦ Real.log ‖(AddCircle.toCircle t : ℂ) - 1‖) volume := by
  have hcirc : CircleIntegrable (fun z : ℂ ↦ Real.log ‖z - 1‖) 0 1 :=
    circleIntegrable_log_norm_sub_const 1
  rw [circleIntegrable_def] at hcirc
  have hint := hcirc.comp_mul_left (c := 2 * Real.pi)
  rw [zero_div, div_self Real.two_pi_pos.ne'] at hint
  have hcongr : (fun x : ℝ ↦ Real.log ‖circleMap 0 1 (2 * Real.pi * x) - 1‖) =
      fun x : ℝ ↦ Real.log ‖(AddCircle.toCircle (x : UnitAddCircle) : ℂ) - 1‖ := by
    funext x
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, circleMap_zero, Complex.ofReal_one,
      one_mul]
  rw [hcongr, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
  have hmeas : Measurable
      (fun t : UnitAddCircle ↦ Real.log ‖(AddCircle.toCircle t : ℂ) - 1‖) :=
    Real.measurable_log.comp
      (continuous_norm.comp ((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
        continuous_const)).measurable
  rw [← (UnitAddCircle.measurePreserving_mk 0).map_eq]
  rw [zero_add]
  exact (integrable_map_measure hmeas.aestronglyMeasurable
    AddCircle.measurable_mk'.aemeasurable).mpr hint

private lemma integral_log_norm_toCircle_sub_one :
    ∫ t : UnitAddCircle, Real.log ‖(AddCircle.toCircle t : ℂ) - 1‖ ∂volume = 0 := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0
    (fun t : UnitAddCircle ↦ Real.log ‖(AddCircle.toCircle t : ℂ) - 1‖), zero_add]
  have hsub : ∀ a : ℝ, Real.log ‖(AddCircle.toCircle (a : UnitAddCircle) : ℂ) - 1‖ =
      Real.log ‖circleMap 0 1 (2 * Real.pi * a) - 1‖ := fun a ↦ by
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, circleMap_zero, Complex.ofReal_one,
      one_mul]
  simp_rw [hsub]
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.log ‖circleMap 0 1 θ - 1‖)
    Real.two_pi_pos.ne', mul_zero, mul_one]
  simpa [Real.circleAverage_def] using
    _root_.circleAverage_log_norm_sub_const₁ (a := (1 : ℂ)) norm_one

/-- `bOuter` ($z \mapsto \frac{z - 1}{2}$) is an outer element of $H^\infty_b(\mathbb{D})$. -/
theorem isOuterElement_bOuter : IsOuterElement bOuter := by
  have hrad_val : ∀ t : UnitAddCircle,
      radialBoundaryValue bOuter t = ((AddCircle.toCircle t : ℂ) - 1) / 2 :=
    fun t ↦ (hasRadialBoundaryLimitAt_bOuter t).radialBoundaryValue_eq
  have hvol0 : (volume : Measure UnitAddCircle) ({0} : Set UnitAddCircle) = 0 := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp
  have hae_ne0 : ∀ᵐ t : UnitAddCircle ∂volume, t ≠ 0 := by
    rw [ae_iff, show {a : UnitAddCircle | ¬ a ≠ 0} = ({0} : Set UnitAddCircle) from by
      ext; simp]
    exact hvol0
  have htoCircle_ne1 : ∀ t : UnitAddCircle, t ≠ 0 → (AddCircle.toCircle t : ℂ) ≠ 1 := by
    intro t ht heq
    apply ht
    apply AddCircle.injective_toCircle one_ne_zero
    apply Circle.coe_injective
    rw [heq, AddCircle.toCircle_zero, Circle.coe_one]
  have hae_log : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue bOuter t‖) =ᵐ[volume]
      fun t : UnitAddCircle ↦ Real.log ‖(AddCircle.toCircle t : ℂ) - 1‖ - Real.log 2 := by
    filter_upwards [hae_ne0] with t ht
    rw [hrad_val t, norm_div, Complex.norm_ofNat, Real.log_div
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (htoCircle_ne1 t ht))) two_ne_zero]
  refine ⟨?_, Eventually.of_forall fun t ↦ ⟨_, hasRadialBoundaryLimitAt_bOuter t⟩, ?_, ?_, ?_⟩
  · intro z h0
    have hval : bOuter.1 z = (z.1 - 1) / 2 := by
      rw [← bcfZeroExtend_of_mem bOuter.1 z.2, coe_bOuter z.2]
    rw [h0, eq_comm, div_eq_zero_iff, sub_eq_zero] at hval
    rcases hval with h1 | h2
    · have hlt := mem_ball_zero_iff.mp z.2
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    · norm_num at h2
  · filter_upwards [hae_ne0] with t ht
    rw [hrad_val t]
    exact div_ne_zero (sub_ne_zero.mpr (htoCircle_ne1 t ht)) two_ne_zero
  · exact (integrable_log_norm_toCircle_sub_one.sub (integrable_const (Real.log 2))).congr
      hae_log.symm
  · have hb0 : bOuter.1 ⟨0, mem_ball_self zero_lt_one⟩ = -(1 / 2 : ℂ) := by
      rw [← bcfZeroExtend_of_mem bOuter.1 (mem_ball_self zero_lt_one),
        coe_bOuter (mem_ball_self zero_lt_one)]
      ring
    rw [hb0, norm_neg, norm_div, norm_one, Complex.norm_ofNat, one_div, Real.log_inv,
      integral_congr_ae hae_log, integral_sub integrable_log_norm_toCircle_sub_one
      (integrable_const (Real.log 2)), integral_log_norm_toCircle_sub_one, integral_const,
      Measure.real_def, UnitAddCircle.measure_univ, ENNReal.toReal_one, one_smul, zero_sub]

/-- Pointwise convergence of the partial products $B_n(z) = \left(\frac{z - 1}{2}\right)^n \to 0$
for every $z \in \mathbb{D}$. -/
theorem tendsto_bOuter_pow_zero :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd (fun _ ↦ bOuter) n).1 z)
        atTop (𝓝 0) := by
  intro z hz
  simp_rw [hardyPartialProd_const, bcfZeroExtend_pow_of_mem bOuter hz, coe_bOuter hz]
  refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [norm_div, Complex.norm_ofNat]
  have htri : ‖z - 1‖ ≤ ‖z‖ + 1 := (norm_sub_le z 1).trans_eq (by rw [norm_one])
  linarith

/-- **Outer-function unwinding series** (`\label{S:outer-expansion}`, lines 665--668):
for every $1 < p < \infty$ and $f \in H^p(\mathbb{D})$,
$f = \sum_{n=0}^\infty b^n Q_b T_{\bar{b}}^n f$ in $H^p(\mathbb{D})$. -/
theorem outer_unwinding_series (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (f : DiskHardySpace p) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        hardyMulOp p (bOuter ^ n)
          (hardyQ p hp bOuter ((hardyCoAnalyticToeplitz p hp bOuter ^ n) f)))
      atTop (𝓝 f) := by
  have hconv := hardy_conv_one p hp (fun _ ↦ bOuter) (fun _ ↦ norm_bOuter_le_one)
    tendsto_bOuter_pow_zero f
  refine hconv.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hardyPartialProd_const, hardyCoAnalyticToeplitz_pow]

/-- Scalar-factored form of `outer_unwinding_series` matching line 667 of `main.tex`:
$f = \sum_{n=0}^\infty 2^{-n} (z - 1)^n Q_b T_{\bar{b}}^n f$ in $H^p(\mathbb{D})$. -/
theorem outer_unwinding_series_factored (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (f : DiskHardySpace p) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (1 / 2 : ℂ) ^ n • hardyMulOp p ((hInftyCoord - 1) ^ n)
          (hardyQ p hp bOuter ((hardyCoAnalyticToeplitz p hp bOuter ^ n) f)))
      atTop (𝓝 f) := by
  refine (outer_unwinding_series p hp f).congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hmul : ∀ g : DiskHardySpace p,
      hardyMulOp p (bOuter ^ n) g = (1 / 2 : ℂ) ^ n • hardyMulOp p ((hInftyCoord - 1) ^ n) g :=
    fun g ↦ by
      ext z hz
      rw [hardyMulOp_apply_of_mem p _ _ hz, smul_apply, hardyMulOp_apply_of_mem p _ _ hz,
        bcfZeroExtend_pow_of_mem bOuter hz n, bcfZeroExtend_pow_of_mem (hInftyCoord - 1) hz n,
        coe_bOuter hz]
      have hsub : bcfZeroExtend (hInftyCoord - 1).1 z = z - 1 := by
        rw [bcfZeroExtend_of_mem _ hz]
        change hInftyCoord.1 ⟨z, hz⟩ - 1 = z - 1
        rw [coe_hInftyCoord_apply]
      rw [hsub, div_eq_mul_inv, mul_pow, one_div]
      ring
  rw [hmul]

/-- Analytic Toeplitz formula (`line 671`): $T_b = \frac{\mathbf{S} - I}{2}$ for $b(z) =
\frac{z - 1}{2}$. -/
theorem hardyAnalyticToeplitz_bOuter (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    hardyAnalyticToeplitz p hp bOuter =
      (1 / 2 : ℂ) • (forwardShift p hp - ContinuousLinearMap.id ℂ (DiskHardySpace p)) := by
  ext f z hz
  rw [hardyAnalyticToeplitz_apply_of_mem p hp bOuter f hz, coe_bOuter hz,
    _root_.smul_apply, smul_apply, _root_.sub_apply, DiskHardySpace.sub_apply,
    forwardShift_apply_of_mem p hp f hz, ContinuousLinearMap.id_apply]
  ring

/-- Co-analytic Toeplitz formula (`line 673`): $T_{\bar{b}} = \frac{\mathbf{Z} - I}{2}$ for
$b(z) = \frac{z - 1}{2}$. -/
theorem hardyCoAnalyticToeplitz_bOuter (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    hardyCoAnalyticToeplitz p hp bOuter =
      (1 / 2 : ℂ) • (backwardShift p hp - ContinuousLinearMap.id ℂ (DiskHardySpace p)) := by
  let T1 : DiskHardySpace p →L[ℂ] DiskHardySpace p := hardyCoAnalyticToeplitz p hp bOuter
  let T2 : DiskHardySpace p →L[ℂ] DiskHardySpace p :=
    (1 / 2 : ℂ) • (backwardShift p hp - ContinuousLinearMap.id ℂ (DiskHardySpace p))
  refine ContinuousLinearMap.ext fun f ↦ congrFun (Continuous.ext_on (dense_span_cauchyKernel p)
    T1.continuous T2.continuous fun x hx ↦ ?_) f
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    change hardyCoAnalyticToeplitz p hp bOuter (cauchyKernel p w hw) =
      (1 / 2 : ℂ) • (backwardShift p hp (cauchyKernel p w hw) - cauchyKernel p w hw)
    rw [hardyCoAnalyticToeplitz_cauchyKernel p hp bOuter hw, coe_bOuter hw,
      backwardShift_def, hardyCoAnalyticToeplitz_cauchyKernel p hp hInftyCoord hw,
      bcfZeroExtend_hInftyCoord_of_mem hw, star_div₀, star_sub, star_one,
      show star (2 : ℂ) = (2 : ℂ) by norm_num, smul_sub, smul_smul, ← sub_smul]
    congr 1
    ring
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

/-- Defect operator identity for $b(z) = \frac{z - 1}{2}$ (`line 680`):
$Q_b = \frac{1}{4}\bigl(2I + k_0 \otimes k_0 + \mathbf{S} + \mathbf{Z}\bigr)$. -/
theorem hardyQ_bOuter_eq (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    hardyQ p hp bOuter =
      (1 / 4 : ℂ) • ((2 : ℂ) • ContinuousLinearMap.id ℂ (DiskHardySpace p) + rankOneK0 p +
        forwardShift p hp + backwardShift p hp) := by
  have hQ : hardyQ p hp bOuter =
      ContinuousLinearMap.id ℂ (DiskHardySpace p) -
        (hardyAnalyticToeplitz p hp bOuter).comp (hardyCoAnalyticToeplitz p hp bOuter) :=
    hardyQ_eq_id_sub_comp p hp bOuter
  have hSZ : (forwardShift p hp).comp (backwardShift p hp) =
      ContinuousLinearMap.id ℂ (DiskHardySpace p) - rankOneK0 p := by
    have hq := (hardyQ_hInftyCoord_eq p hp).1.symm.trans (hardyQ_hInftyCoord_eq p hp).2
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp hq).symm)
  ext1 f
  have hSZf : forwardShift p hp (backwardShift p hp f) = f - rankOneK0 p f := by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hSZ f
  rw [hQ, hardyAnalyticToeplitz_bOuter, hardyCoAnalyticToeplitz_bOuter]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, map_sub, hSZf]
  module

end OuterUnwindingSeries

end

end Papers.arxiv_2310_01269
