module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "On the convergence
   of an inertial proximal algorithm with a Tikhonov regularization term", arXiv:2302.02115,
   https://arxiv.org/abs/2302.02115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The (PIATR) Algorithm, Asymptotic Helpers, and Summability Lemmas

Core algorithmic definitions, discrete power-asymptotic and summation lemmas, the forward
summability lemma, and integrating-factor product estimates from Szilárd Csaba László's
preprint *On the convergence of an inertial proximal algorithm with a Tikhonov regularization term*
(`arXiv:2302.02115v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Algorithm schedules and iterations**: `alphaSeq`, `tikhSeq`, `stepSeq`, `piatrNext`, `piatrSeq`,
  `sdiSubgrad`, `sdiSubgrad_mem_subdifferential`, `piatrSeq_eq_sdi`, `eq_sdiSubgrad_of_sdi`,
  `existsUnique_mem_subdifferential_sdi`.
- **Discrete power-asymptotic and summation helpers**: `isBigO_natCast_succ_sub_rpow`,
  `isBigO_natCast_pred_sub_rpow`, `isBigO_natCast_second_diff_rpow`,
  `summable_of_isBigO_natCast_rpow`, `summable_rpow_mul_of_isBigO_natCast_rpow`,
  `sum_Icc_natCast_rpow_le`, `sum_Icc_one_inv_le`, `isBigO_norm_sq_iff`,
  `isLittleO_norm_sq_iff`, `isLittleO_of_summable_rpow_mul`,
  `isLittleO_of_summable_rpow_mul_norm_sq`, and `tendsto_of_summable_posPart_diff`.
- **Forward summability criterion**: `summable_of_le_one_sub_div_rpow_add`.
- **Product integrating-factor sequence**: `piSeq`, `piSeq_pos`, `piSeq_monotone`,
  `piSeq_rpow_bounds`, `piSeq_one_isBigO`, `sum_Icc_rpow_mul_piSeq_bounds`,
  `sum_Icc_piSeq_mul_sub_le`.

## Source correspondence

- `\label{algo}` (`(PIATR)`): `alphaSeq`, `tikhSeq`, `stepSeq`, `piatrNext`, `piatrSeq`.
- `\label{formx}` (`(SDI)`): `sdiSubgrad`, `sdiSubgrad_mem_subdifferential`, `piatrSeq_eq_sdi`,
  `eq_sdiSubgrad_of_sdi`, `existsUnique_mem_subdifferential_sdi`.
- `\label{lforwconv}`: `summable_of_le_one_sub_div_rpow_add`.
- `\label{pkstuff}`: `piSeq`, `piSeq_pos`, `piSeq_monotone`, `tendsto_log_piSeq_div_rpow`,
  `piSeq_rpow_bounds`, `tendsto_log_piSeq_div_log`, `piSeq_one_isBigO`,
  `tendsto_sum_Icc_rpow_mul_piSeq_div`, `sum_Icc_rpow_mul_piSeq_bounds`,
  `sum_Icc_piSeq_mul_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped Asymptotics InnerProductSpace NNReal

namespace Papers.arxiv_2302_02115

/-! ### 1. Algorithm schedules, (PIATR) iteration, and (SDI) subgradient sequence -/

section AlgorithmDefinitions

/-- Extrapolation schedule $\alpha_k = 1 - \alpha / k^q$ for the inertial proximal algorithm. -/
noncomputable def alphaSeq (α q : ℝ) (k : ℕ) : ℝ := 1 - α / (k : ℝ) ^ q

/-- Explicit formula for `alphaSeq`. -/
theorem alphaSeq_def (α q : ℝ) (k : ℕ) : alphaSeq α q k = 1 - α / (k : ℝ) ^ q := rfl

/-- Tikhonov regularization schedule $c_k = c / k^p$. -/
noncomputable def tikhSeq (c p : ℝ) (k : ℕ) : ℝ := c / (k : ℝ) ^ p

/-- Explicit formula for `tikhSeq`. -/
theorem tikhSeq_def (c p : ℝ) (k : ℕ) : tikhSeq c p k = c / (k : ℝ) ^ p := rfl

/-- Variable proximal step-size schedule $\lambda_k = \lambda k^\delta$. -/
noncomputable def stepSeq (lam delta : ℝ) (k : ℕ) : ℝ := lam * (k : ℝ) ^ delta

/-- Explicit formula for `stepSeq`. -/
theorem stepSeq_def (lam delta : ℝ) (k : ℕ) : stepSeq lam delta k = lam * (k : ℝ) ^ delta := rfl

/-- For $\alpha \ge 0$, the inertial parameter satisfies $\alpha_k \le 1$. -/
theorem alphaSeq_le_one {α : ℝ} (hα : 0 ≤ α) (q : ℝ) (k : ℕ) : alphaSeq α q k ≤ 1 := by
  linarith [div_nonneg hα (Real.rpow_nonneg (Nat.cast_nonneg k) q), alphaSeq_def α q k]

/-- For $q > 0$, the inertial parameter $\alpha_k = 1 - \alpha / k^q$ converges to $1$. -/
theorem tendsto_alphaSeq_one (α : ℝ) {q : ℝ} (hq : 0 < q) : Tendsto (alphaSeq α q) atTop (𝓝 1) := by
  have hpow := (_root_.tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop
  change Tendsto (fun k : ℕ ↦ 1 - α / (k : ℝ) ^ q) atTop (𝓝 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hpow)

/-- For $q > 0$, $\alpha_k = 1 - \alpha / k^q$ is eventually strictly positive. -/
theorem eventually_alphaSeq_pos (α : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ k : ℕ in atTop, 0 < alphaSeq α q k :=
  (tendsto_alphaSeq_one α hq).eventually (lt_mem_nhds zero_lt_one)

/-- For $q > 0$, $\alpha_k = 1 - \alpha / k^q$ is eventually nonnegative. -/
theorem eventually_alphaSeq_nonneg (α : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ k : ℕ in atTop, 0 ≤ alphaSeq α q k := (eventually_alphaSeq_pos α hq).mono fun _ h ↦ h.le

/-- For $q > 0$, $\alpha_k = \mathcal{O}(1)$ as $k \to +\infty$. -/
theorem alphaSeq_isBigO_one (α : ℝ) {q : ℝ} (hq : 0 < q) :
    alphaSeq α q =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := (tendsto_alphaSeq_one α hq).isBigO_one ℝ

/-- For $c \ge 0$, the Tikhonov schedule $c_k = c / k^p$ is nonnegative. -/
theorem tikhSeq_nonneg {c : ℝ} (hc : 0 ≤ c) (p : ℝ) (k : ℕ) : 0 ≤ tikhSeq c p k :=
  div_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg k) p)

/-- For $c > 0$ and $k \ge 1$, the Tikhonov schedule $c_k = c / k^p$ is positive. -/
theorem tikhSeq_pos {c : ℝ} (hc : 0 < c) (p : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < tikhSeq c p k :=
  div_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) p)

/-- For $c \ge 0$ and $p \ge 0$, the Tikhonov schedule $c_k$ is nonincreasing on $[1, \infty)$. -/
theorem tikhSeq_antitone {c : ℝ} (hc : 0 ≤ c) {p : ℝ} (hp : 0 ≤ p) :
    AntitoneOn (fun k : ℕ ↦ tikhSeq c p k) (Set.Ici 1) := fun i hi _ _ hij ↦
  div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) p)
    (Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.mpr hij) hp)

/-- For $p > 0$, $c_k = c / k^p \to 0$ as $k \to +\infty$. -/
theorem tendsto_tikhSeq_zero (c : ℝ) {p : ℝ} (hp : 0 < p) : Tendsto (tikhSeq c p) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((_root_.tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)

/-- Asymptotic order $c_k = \mathcal{O}(k^{-p})$ of the Tikhonov schedule. -/
theorem tikhSeq_isBigO (c p : ℝ) : tikhSeq c p =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) :=
  Asymptotics.isBigO_iff.mpr ⟨|c|, Eventually.of_forall fun k ↦ by
    rw [tikhSeq_def, Real.rpow_neg (Nat.cast_nonneg k), norm_div, Real.norm_eq_abs,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) p)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) p), div_eq_mul_inv]⟩

/-- For $\lambda \ge 0$, the step-size sequence $\lambda_k = \lambda k^\delta$ is nonnegative. -/
theorem stepSeq_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (delta : ℝ) (k : ℕ) : 0 ≤ stepSeq lam delta k :=
  mul_nonneg hlam (Real.rpow_nonneg (Nat.cast_nonneg k) delta)

/-- For $\lambda > 0$ and $k \ge 1$, the step size $\lambda_k = \lambda k^\delta$ is positive. -/
theorem stepSeq_pos {lam : ℝ} (hlam : 0 < lam) (delta : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < stepSeq lam delta k := mul_pos hlam (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) delta)

/-- For $\lambda \ne 0$ and $k \ge 1$, the step size $\lambda_k = \lambda k^\delta$ is nonzero. -/
theorem stepSeq_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (delta : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    stepSeq lam delta k ≠ 0 :=
  mul_ne_zero hlam (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) delta).ne'

/-- Coercion of `Real.toNNReal (stepSeq lam delta k)` for $\lambda \ge 0$. -/
theorem coe_toNNReal_stepSeq {lam : ℝ} (hlam : 0 ≤ lam) (delta : ℝ) (k : ℕ) :
    ((Real.toNNReal (stepSeq lam delta k) : ℝ≥0) : ℝ) = stepSeq lam delta k :=
  Real.coe_toNNReal _ (stepSeq_nonneg hlam delta k)

/-- For $\lambda > 0$ and $k \ge 1$, `Real.toNNReal (stepSeq lam delta k)` is positive. -/
theorem toNNReal_stepSeq_pos {lam : ℝ} (hlam : 0 < lam) (delta : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.toNNReal (stepSeq lam delta k) := Real.toNNReal_pos.mpr (stepSeq_pos hlam delta hk)

/-- Constant unit step-size specialization $\lambda_k = 1$ for every $k \in \mathbb{N}$. -/
@[simp] theorem stepSeq_one_zero (k : ℕ) : stepSeq 1 0 k = 1 := by simp [stepSeq_def]

/-- When $\delta < 0$ (or $\delta = 0$ and $\lambda < 1$), eventually $\lambda_k < 1$. -/
theorem eventually_stepSeq_lt_one {lam delta : ℝ} (hδ : delta ≤ 0) (h0 : delta = 0 → lam < 1) :
    ∀ᶠ k : ℕ in atTop, stepSeq lam delta k < 1 := by
  rcases hδ.eq_or_lt with rfl | hneg
  · exact (eventually_ge_atTop 1).mono fun _ _ ↦ by simpa [stepSeq_def] using h0 rfl
  · have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ delta) atTop (𝓝 0) :=
      ((_root_.tendsto_rpow_atTop (neg_pos.mpr hneg)).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop.congr' ((eventually_ge_atTop 1).mono
          fun k _ ↦ by dsimp only [Pi.inv_apply, Function.comp_apply]
                       rw [← Real.rpow_neg (Nat.cast_nonneg k), neg_neg])
    have hlim : Tendsto (stepSeq lam delta) atTop (𝓝 0) := by
      change Tendsto (fun k : ℕ ↦ lam * (k : ℝ) ^ delta) atTop (𝓝 0)
      simpa only [mul_zero] using hinv.const_mul lam
    exact hlim.eventually (gt_mem_nhds zero_lt_one)

/-- Single step update of the Proximal Inertial Algorithm with Tikhonov Regularization (PIATR). -/
noncomputable def piatrNext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta : ℝ) (k : ℕ) (xCurr xPrev : H) : H :=
  VariationalAnalysis.proximalOp f (Real.toNNReal (stepSeq lam delta k))
    (xCurr + alphaSeq α q k • (xCurr - xPrev) - tikhSeq c p k • xCurr)

/-- Explicit formula for `piatrNext`. -/
theorem piatrNext_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta : ℝ) (k : ℕ) (xCurr xPrev : H) :
    piatrNext f α q c p lam delta k xCurr xPrev =
      VariationalAnalysis.proximalOp f (Real.toNNReal (stepSeq lam delta k))
        (xCurr + alphaSeq α q k • (xCurr - xPrev) - tikhSeq c p k • xCurr) := rfl

/-- Sequence generated by the (PIATR) algorithm starting from initial points $x_0, x_1 \in H$. -/
noncomputable def piatrSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta : ℝ) (x₀ x₁ : H) : ℕ → H
  | 0 => x₀ | 1 => x₁
  | k + 2 => piatrNext f α q c p lam delta (k + 1)
      (piatrSeq f α q c p lam delta x₀ x₁ (k + 1)) (piatrSeq f α q c p lam delta x₀ x₁ k)

/-- Initial value at index $0$ of `piatrSeq`. -/
@[simp, grind =] theorem piatrSeq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta : ℝ) (x₀ x₁ : H) :
    piatrSeq f α q c p lam delta x₀ x₁ 0 = x₀ := rfl

/-- Initial value at index $1$ of `piatrSeq`. -/
@[simp, grind =] theorem piatrSeq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta : ℝ) (x₀ x₁ : H) :
    piatrSeq f α q c p lam delta x₀ x₁ 1 = x₁ := rfl

/-- Recursive step of `piatrSeq` at index $k + 2$. -/
theorem piatrSeq_succ_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta : ℝ) (x₀ x₁ : H) (k : ℕ) :
    piatrSeq f α q c p lam delta x₀ x₁ (k + 2) = piatrNext f α q c p lam delta (k + 1)
      (piatrSeq f α q c p lam delta x₀ x₁ (k + 1)) (piatrSeq f α q c p lam delta x₀ x₁ k) := rfl

/-- Recursive step of `piatrSeq` for every $k \ge 1$ expressed directly via `proximalOp`. -/
theorem piatrSeq_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    piatrSeq f α q c p lam delta x₀ x₁ (k + 1) =
      VariationalAnalysis.proximalOp f (Real.toNNReal (stepSeq lam delta k))
        (piatrSeq f α q c p lam delta x₀ x₁ k + alphaSeq α q k •
          (piatrSeq f α q c p lam delta x₀ x₁ k - piatrSeq f α q c p lam delta x₀ x₁ (k - 1)) -
          tikhSeq c p k • piatrSeq f α q c p lam delta x₀ x₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [piatrSeq_succ_succ, piatrNext_def, Nat.add_sub_cancel]

/-- Subgradient sequence $u_k$ for the subdifferential inclusion (SDI) reformulation ($k \ge 2$). -/
noncomputable def sdiSubgrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (_f : H → EReal) (α q c p lam delta : ℝ) (x : ℕ → H) (k : ℕ) : H :=
  (stepSeq lam delta (k - 1))⁻¹ • (alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) +
    (1 - tikhSeq c p (k - 1)) • x (k - 1) - x k)

/-- Explicit formula for `sdiSubgrad`. -/
theorem sdiSubgrad_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta : ℝ) (x : ℕ → H) (k : ℕ) :
    sdiSubgrad f α q c p lam delta x k = (stepSeq lam delta (k - 1))⁻¹ •
      (alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) +
        (1 - tikhSeq c p (k - 1)) • x (k - 1) - x k) := rfl

/-- Equivalent grouping of the numerator in `sdiSubgrad`. -/
theorem sdiSubgrad_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p lam delta : ℝ) (x : ℕ → H) (k : ℕ) :
    sdiSubgrad f α q c p lam delta x k = (stepSeq lam delta (k - 1))⁻¹ •
      (x (k - 1) + alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) -
        tikhSeq c p (k - 1) • x (k - 1) - x k) := by rw [sdiSubgrad_def]; congr 1; module

/-- For a proper, convex, lsc potential $f$ and $\lambda > 0$, `sdiSubgrad` lies in
$\partial f(x_k)$ along any (PIATR) sequence ($k \ge 2$). -/
theorem sdiSubgrad_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (α q c p : ℝ) {lam : ℝ} (hlam : 0 < lam) (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    sdiSubgrad f α q c p lam delta (piatrSeq f α q c p lam delta x₀ x₁) k ∈
      TauCeti.subdifferential (innerₗ H) f (piatrSeq f α q c p lam delta x₀ x₁ k) := by
  set x := piatrSeq f α q c p lam delta x₀ x₁; have hk1 : 1 ≤ k - 1 := by omega
  set z : H := x (k - 1) + alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) -
    tikhSeq c p (k - 1) • x (k - 1)
  have hxk : x k = VariationalAnalysis.proximalOp f (Real.toNNReal (stepSeq lam delta (k - 1)))
      z := by
    have hsucc := piatrSeq_succ f α q c p lam delta x₀ x₁ hk1
    rwa [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega] at hsucc
  have hmem := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hf_prop hf_conv hf_lsc
    (toNNReal_stepSeq_pos hlam delta hk1) z
  rw [← hxk, coe_toNNReal_stepSeq hlam.le] at hmem; rwa [sdiSubgrad_eq]

/-- Any sequence satisfies the (SDI) equality with `sdiSubgrad` when $\lambda \ne 0$, $k \ge 2$. -/
theorem sdi_eq_of_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (delta : ℝ)
    (x : ℕ → H) {k : ℕ} (hk : 2 ≤ k) :
    x k = alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) -
      stepSeq lam delta (k - 1) • sdiSubgrad f α q c p lam delta x k +
      (1 - tikhSeq c p (k - 1)) • x (k - 1) := by
  rw [sdiSubgrad_def, smul_inv_smul₀ (stepSeq_ne_zero hlam delta (by omega))]; module

/-- Every (PIATR) sequence satisfies the (SDI) equality with `sdiSubgrad` when $\lambda > 0$. -/
theorem piatrSeq_eq_sdi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p : ℝ) {lam : ℝ} (hlam : 0 < lam) (delta : ℝ)
    (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    piatrSeq f α q c p lam delta x₀ x₁ k =
      alphaSeq α q (k - 1) • (piatrSeq f α q c p lam delta x₀ x₁ (k - 1) -
          piatrSeq f α q c p lam delta x₀ x₁ (k - 2)) -
        stepSeq lam delta (k - 1) •
          sdiSubgrad f α q c p lam delta (piatrSeq f α q c p lam delta x₀ x₁) k +
        (1 - tikhSeq c p (k - 1)) • piatrSeq f α q c p lam delta x₀ x₁ (k - 1) :=
  sdi_eq_of_ne_zero f α q c p hlam.ne' delta (piatrSeq f α q c p lam delta x₀ x₁) hk

/-- Uniqueness of the (SDI) element solving the (SDI) equality at index $k \ge 2$. -/
theorem eq_sdiSubgrad_of_sdi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q c p : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (delta : ℝ)
    (x : ℕ → H) {k : ℕ} (hk : 2 ≤ k) {u : H}
    (hsdi : x k = alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) -
      stepSeq lam delta (k - 1) • u + (1 - tikhSeq c p (k - 1)) • x (k - 1)) :
    u = sdiSubgrad f α q c p lam delta x k := by
  have hdiff : stepSeq lam delta (k - 1) • u = alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) +
      (1 - tikhSeq c p (k - 1)) • x (k - 1) - x k := by rw [hsdi]; module
  have hinv := (inv_smul_smul₀ (stepSeq_ne_zero hlam delta (by omega : 1 ≤ k - 1)) u).symm
  rwa [hdiff, ← sdiSubgrad_def] at hinv

/-- Existence and uniqueness of $u \in \partial f(x_k)$ solving the (SDI) equality ($k \ge 2$). -/
theorem existsUnique_mem_subdifferential_sdi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (α q c p : ℝ) {lam : ℝ} (hlam : 0 < lam) (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    ∃! u : H, u ∈ TauCeti.subdifferential (innerₗ H) f (piatrSeq f α q c p lam delta x₀ x₁ k) ∧
      piatrSeq f α q c p lam delta x₀ x₁ k =
        alphaSeq α q (k - 1) • (piatrSeq f α q c p lam delta x₀ x₁ (k - 1) -
            piatrSeq f α q c p lam delta x₀ x₁ (k - 2)) -
          stepSeq lam delta (k - 1) • u +
          (1 - tikhSeq c p (k - 1)) • piatrSeq f α q c p lam delta x₀ x₁ (k - 1) :=
  ⟨sdiSubgrad f α q c p lam delta (piatrSeq f α q c p lam delta x₀ x₁) k,
    ⟨sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁ hk,
      piatrSeq_eq_sdi f α q c p hlam delta x₀ x₁ hk⟩,
    fun _ hu ↦ eq_sdiSubgrad_of_sdi f α q c p hlam.ne' delta _ hk hu.2⟩

end AlgorithmDefinitions

/-! ### 2. Reusable discrete power-asymptotic and summation helpers -/

section PowerAsymptotics

private lemma tendsto_natCast_succ_div :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  exact h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
    dsimp only; push_cast; field_simp [(Nat.cast_pos.mpr hk).ne'])

private lemma tendsto_natCast_div_succ :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  simpa only [inv_one] using (tendsto_natCast_succ_div.inv₀ one_ne_zero).congr fun _ ↦ by simp

private lemma tendsto_natCast_pred_div :
    Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1
  exact h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
    dsimp only; rw [Nat.cast_sub hk, Nat.cast_one]; field_simp [(Nat.cast_pos.mpr hk).ne'])

private lemma tendsto_rpow_ratio_one {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (e : ℝ) :
    Tendsto (fun k : ℕ ↦ (f k) ^ e) atTop (𝓝 1) := by
  simpa only [Real.one_rpow, Function.comp_def] using
    (Real.continuousAt_rpow_const (1 : ℝ) e (Or.inl one_ne_zero)).tendsto.comp hf

private lemma natCast_rpow_pos {k : ℕ} (hk : 1 ≤ k) (γ : ℝ) : (0 : ℝ) < (k : ℝ) ^ γ :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ

/-- For $k \ge 1$ and any exponent $\gamma \in \mathbb{R}$, $(k : \mathbb{R})^\gamma \ne 0$. -/
theorem natCast_rpow_ne_zero {k : ℕ} (hk : 1 ≤ k) (γ : ℝ) : (k : ℝ) ^ γ ≠ 0 :=
  (natCast_rpow_pos hk γ).ne'

/-- Eventually along `atTop`, $(k : \mathbb{R})^\gamma > 0$. -/
theorem eventually_natCast_rpow_pos (γ : ℝ) : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < (k : ℝ) ^ γ :=
  (eventually_ge_atTop 1).mono fun _ hk ↦ natCast_rpow_pos hk γ

/-- For $\gamma > 0$, $(k : \mathbb{R})^\gamma \to +\infty$ as $k \to \infty$. -/
theorem tendsto_natCast_rpow_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ) atTop atTop :=
  (_root_.tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop

/-- For $\gamma < 0$, $(k : \mathbb{R})^\gamma \to 0$ as $k \to \infty$. -/
theorem tendsto_natCast_rpow_zero {γ : ℝ} (hγ : γ < 0) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ) atTop (𝓝 0) :=
  (tendsto_natCast_rpow_atTop (neg_pos.mpr hγ)).inv_tendsto_atTop.congr'
    ((eventually_ge_atTop 1).mono fun k _ ↦ by
      dsimp only [Pi.inv_apply]; rw [← Real.rpow_neg (Nat.cast_nonneg k), neg_neg])

/-- Power comparison $k^a = \mathcal{O}(k^b)$ when $a \le b$. -/
theorem isBigO_natCast_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun k : ℕ ↦ (k : ℝ) ^ a) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ b :=
  Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ by
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) a),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) b)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hab⟩

/-- Power comparison $k^a = o(k^b)$ when $a < b$. -/
theorem isLittleO_natCast_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun k : ℕ ↦ (k : ℝ) ^ a) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ b :=
  Asymptotics.isLittleO_of_tendsto'
    ((eventually_ge_atTop 1).mono fun _ hk h0 ↦ absurd h0 (natCast_rpow_ne_zero hk b))
    ((tendsto_natCast_rpow_zero (sub_neg.mpr hab)).congr'
      ((eventually_ge_atTop 1).mono fun _ hk ↦ Real.rpow_sub (Nat.cast_pos.mpr hk) a b))

/-- Asymptotic equivalence $(k + m)^\gamma = \Theta(k^\gamma)$ for any shift $m \in \mathbb{N}$. -/
theorem isTheta_natCast_add_rpow (m : ℕ) (γ : ℝ) :
    (fun k : ℕ ↦ ((k + m : ℕ) : ℝ) ^ γ) =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ :=
  (((Asymptotics.IsEquivalent.refl (u := fun k : ℕ ↦ (k : ℝ))
    (l := atTop)).add_const_of_norm_tendsto_atTop
    (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)).congr_left
    (Eventually.of_forall fun k ↦ by push_cast; rfl)).rpow (fun k ↦ Nat.cast_nonneg k)
    (r := γ) |>.isTheta

/-- Upper bound $(k + m)^\gamma = \mathcal{O}(k^\gamma)$ for $m \in \mathbb{N}$. -/
theorem isBigO_natCast_add_rpow (m : ℕ) (γ : ℝ) :
    (fun k : ℕ ↦ ((k + m : ℕ) : ℝ) ^ γ) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ :=
  (isTheta_natCast_add_rpow m γ).1

/-- Lower comparison $k^\gamma = \mathcal{O}((k + m)^\gamma)$ for $m \in \mathbb{N}$. -/
theorem isBigO_natCast_rpow_add (m : ℕ) (γ : ℝ) :
    (fun k : ℕ ↦ (k : ℝ) ^ γ) =O[atTop] fun k : ℕ ↦ ((k + m : ℕ) : ℝ) ^ γ :=
  (isTheta_natCast_add_rpow m γ).2

/-- Asymptotic equivalence $(k - m)^\gamma = \Theta(k^\gamma)$ for any shift $m \in \mathbb{N}$. -/
theorem isTheta_natCast_sub_rpow (m : ℕ) (γ : ℝ) :
    (fun k : ℕ ↦ ((k - m : ℕ) : ℝ) ^ γ) =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ :=
  (((Asymptotics.IsEquivalent.refl (u := fun k : ℕ ↦ (k : ℝ))
    (l := atTop)).add_const_of_norm_tendsto_atTop (c := -(m : ℝ))
    (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)).congr_left
    ((eventually_ge_atTop m).mono fun k hk ↦ by rw [Nat.cast_sub hk, sub_eq_add_neg])).rpow
    (fun k ↦ Nat.cast_nonneg k) (r := γ) |>.isTheta

/-- Upper bound $(k - m)^\gamma = \mathcal{O}(k^\gamma)$ for $m \in \mathbb{N}$. -/
theorem isBigO_natCast_sub_rpow (m : ℕ) (γ : ℝ) :
    (fun k : ℕ ↦ ((k - m : ℕ) : ℝ) ^ γ) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ :=
  (isTheta_natCast_sub_rpow m γ).1

/-- Lower comparison $k^\gamma = \mathcal{O}((k - m)^\gamma)$ for $m \in \mathbb{N}$. -/
theorem isBigO_natCast_rpow_sub (m : ℕ) (γ : ℝ) :
    (fun k : ℕ ↦ (k : ℝ) ^ γ) =O[atTop] fun k : ℕ ↦ ((k - m : ℕ) : ℝ) ^ γ :=
  (isTheta_natCast_sub_rpow m γ).2

/-- Forward shift: $f(k) = \mathcal{O}(k^\gamma)$ implies $f(k + m) = \mathcal{O}(k^\gamma)$. -/
theorem isBigO_rpow_comp_add {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {γ : ℝ} (hf : f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ) (m : ℕ) :
    (fun k : ℕ ↦ f (k + m)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ :=
  (hf.comp_tendsto (tendsto_add_atTop_nat m)).trans (isBigO_natCast_add_rpow m γ)

/-- Backward shift: $f(k) = \mathcal{O}(k^\gamma)$ implies $f(k - m) = \mathcal{O}(k^\gamma)$. -/
theorem isBigO_rpow_comp_sub {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {γ : ℝ} (hf : f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ) (m : ℕ) :
    (fun k : ℕ ↦ f (k - m)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ :=
  (hf.comp_tendsto (tendsto_sub_atTop_nat m)).trans (isBigO_natCast_sub_rpow m γ)

/-- Forward index shift: $f(k) = o(k^\gamma)$ implies $f(k + m) = o(k^\gamma)$. -/
theorem isLittleO_rpow_comp_add {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {γ : ℝ} (hf : f =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ) (m : ℕ) :
    (fun k : ℕ ↦ f (k + m)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ :=
  (hf.comp_tendsto (tendsto_add_atTop_nat m)).trans_isBigO (isBigO_natCast_add_rpow m γ)

/-- Backward index shift: $f(k) = o(k^\gamma)$ implies $f(k - m) = o(k^\gamma)$. -/
theorem isLittleO_rpow_comp_sub {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {γ : ℝ} (hf : f =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ) (m : ℕ) :
    (fun k : ℕ ↦ f (k - m)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ :=
  (hf.comp_tendsto (tendsto_sub_atTop_nat m)).trans_isBigO (isBigO_natCast_sub_rpow m γ)

end PowerAsymptotics

section DifferenceBounds

private lemma hasDerivAt_rpow_const_pos {x γ : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

private lemma continuousOn_rpow_const_Icc {a b γ : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ t ^ γ) (Set.Icc a b) := fun t ht ↦
  (Real.continuousAt_rpow_const t γ (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt

/-- Mean-value inequality $(x - 1)^p \ge x^p - p x^{p - 1}$ when $x \ge 1$ and $p \ge 1$. -/
theorem rpow_sub_one_ge_of_one_le {x p : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ p) :
    x ^ p - p * x ^ (p - 1) ≤ (x - 1) ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx1
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]; linarith
  · have ha : 0 < x - 1 := sub_pos.mpr hx1
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) (sub_lt_self x zero_lt_one) (continuousOn_rpow_const_Icc ha)
      (fun t ht ↦ hasDerivAt_rpow_const_pos (ha.trans ht.1))
    rw [sub_sub_cancel, div_one] at hslope
    have hmul := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha.trans hξ.1).le hξ.2.le (sub_nonneg.mpr hp)) (by linarith : 0 ≤ p)
    linarith

/-- Mean-value representation for the forward difference $(k + 1)^\gamma - k^\gamma$ ($k \ge 1$). -/
theorem exists_natCast_succ_sub_rpow_eq (γ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ξ ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      ((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ = γ * ξ ^ (γ - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
    (fun t ↦ γ * t ^ (γ - 1)) (by exact_mod_cast Nat.lt_succ_self k : (k : ℝ) < ((k + 1 : ℕ) : ℝ))
    (continuousOn_rpow_const_Icc hk_pos) (fun t ht ↦ hasDerivAt_rpow_const_pos (hk_pos.trans ht.1))
  rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
  exact ⟨ξ, hξ, hslope.symm⟩

/-- Mean-value representation for $(k - 1)^\gamma - k^\gamma$ ($k \ge 2$). -/
theorem exists_natCast_pred_sub_rpow_eq (γ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ ξ ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
      ((k - 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ = -γ * ξ ^ (γ - 1) := by
  obtain ⟨ξ, hξ, heq⟩ := exists_natCast_succ_sub_rpow_eq γ (by omega : 1 ≤ k - 1)
  rw [show k - 1 + 1 = k by omega] at hξ heq; exact ⟨ξ, hξ, by linarith⟩

private lemma tendsto_Ioo_ratio_one {lo hi : ℕ → ℝ} {ξ : ℕ → ℝ}
    (hlo : Tendsto (fun k : ℕ ↦ lo k / (k : ℝ)) atTop (𝓝 1))
    (hhi : Tendsto (fun k : ℕ ↦ hi k / (k : ℝ)) atTop (𝓝 1))
    (hmem : ∀ᶠ k : ℕ in atTop, ξ k ∈ Set.Ioo (lo k) (hi k)) :
    Tendsto (fun k : ℕ ↦ ξ k / (k : ℝ)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    ((eventually_ge_atTop 1).and hmem |>.mono fun _ ⟨_, hξ⟩ ↦
      div_le_div_of_nonneg_right hξ.1.le (Nat.cast_nonneg _))
    ((eventually_ge_atTop 1).and hmem |>.mono fun _ ⟨_, hξ⟩ ↦
      div_le_div_of_nonneg_right hξ.2.le (Nat.cast_nonneg _))

private lemma tendsto_diff_rpow_div_of_exists {N : ℕ} {f lo hi : ℕ → ℝ} {c e : ℝ}
    (hlo : Tendsto (fun k : ℕ ↦ lo k / (k : ℝ)) atTop (𝓝 1))
    (hhi : Tendsto (fun k : ℕ ↦ hi k / (k : ℝ)) atTop (𝓝 1))
    (hlo_pos : ∀ k ≥ N, 0 < lo k)
    (hex : ∀ k ≥ max N 1, ∃ ξ ∈ Set.Ioo (lo k) (hi k), f k = c * ξ ^ e) :
    Tendsto (fun k : ℕ ↦ f k / (k : ℝ) ^ e) atTop (𝓝 c) := by
  classical
  let K := max N 1
  let ξ : ℕ → ℝ := fun k ↦ if hk : K ≤ k then (hex k hk).choose else 1
  have hmem : ∀ᶠ k : ℕ in atTop, ξ k ∈ Set.Ioo (lo k) (hi k) :=
    (eventually_ge_atTop K).mono fun k hk ↦ by
      simp only [ξ, hk, ↓reduceDIte]; exact (hex k hk).choose_spec.1
  have heq : ∀ᶠ k : ℕ in atTop, f k = c * ξ k ^ e :=
    (eventually_ge_atTop K).mono fun k hk ↦ by
      simp only [ξ, hk, ↓reduceDIte]; exact (hex k hk).choose_spec.2
  have hratio := tendsto_Ioo_ratio_one hlo hhi hmem
  simpa only [mul_one] using ((tendsto_rpow_ratio_one hratio e).const_mul c).congr'
    ((eventually_ge_atTop K).and (hmem.and heq) |>.mono fun k ⟨hk, hmk, hfk⟩ ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr ((le_max_right N 1).trans hk)
      rw [hfk, mul_div_assoc,
        Real.div_rpow ((hlo_pos k ((le_max_left N 1).trans hk)).trans hmk.1).le hk_pos.le])

/-- Asymptotic limit $\bigl((k + 1)^\gamma - k^\gamma\bigr) / k^{\gamma - 1} \to \gamma$. -/
theorem tendsto_natCast_succ_sub_rpow_div (γ : ℝ) :
    Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ) / (k : ℝ) ^ (γ - 1))
      atTop (𝓝 γ) :=
  tendsto_diff_rpow_div_of_exists (N := 1)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hk ↦ by
      simp [(Nat.cast_pos.mpr hk).ne']))
    tendsto_natCast_succ_div (fun _ hk ↦ Nat.cast_pos.mpr hk)
    fun _ hk ↦ exists_natCast_succ_sub_rpow_eq γ ((le_max_left 1 1).trans hk)

/-- Big-O bound $(k + 1)^\gamma - k^\gamma = \mathcal{O}(k^{\gamma - 1})$. -/
theorem isBigO_natCast_succ_sub_rpow (γ : ℝ) :
    (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (γ - 1) :=
  Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (tendsto_natCast_succ_sub_rpow_div γ)

/-- Strict lower bound for the forward difference when $c < \gamma$. -/
theorem eventually_le_natCast_succ_sub_rpow {γ c : ℝ} (hc : c < γ) :
    ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (γ - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ :=
  (eventually_ge_atTop 1).and ((tendsto_natCast_succ_sub_rpow_div γ).eventually (lt_mem_nhds hc))
    |>.mono fun _ ⟨hk, hlt⟩ ↦ (le_div_iff₀ (natCast_rpow_pos hk (γ - 1))).mp hlt.le

/-- Strict upper bound for the forward difference when $\gamma < c$. -/
theorem eventually_natCast_succ_sub_rpow_le {γ c : ℝ} (hc : γ < c) :
    ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ ≤ c * (k : ℝ) ^ (γ - 1) :=
  (eventually_ge_atTop 1).and ((tendsto_natCast_succ_sub_rpow_div γ).eventually (gt_mem_nhds hc))
    |>.mono fun _ ⟨hk, hlt⟩ ↦ (div_le_iff₀ (natCast_rpow_pos hk (γ - 1))).mp hlt.le

/-- Asymptotic limit $\bigl((k - 1)^\gamma - k^\gamma\bigr) / k^{\gamma - 1} \to -\gamma$. -/
theorem tendsto_natCast_pred_sub_rpow_div (γ : ℝ) :
    Tendsto (fun k : ℕ ↦ (((k - 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ) / (k : ℝ) ^ (γ - 1))
      atTop (𝓝 (-γ)) := by
  have hshift := (tendsto_natCast_succ_sub_rpow_div γ).comp (tendsto_sub_atTop_nat 1)
  have hrpow := tendsto_rpow_ratio_one tendsto_natCast_pred_div (γ - 1)
  simpa only [mul_one] using (hshift.mul hrpow).neg.congr'
    ((eventually_ge_atTop 2).mono fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [Function.comp_apply, show k - 1 + 1 = k by omega]
      rw [Real.div_rpow hk1_pos.le hk_pos.le]
      field_simp [(Real.rpow_pos_of_pos hk1_pos _).ne', (Real.rpow_pos_of_pos hk_pos _).ne']; ring)

/-- Big-O bound $(k - 1)^\gamma - k^\gamma = \mathcal{O}(k^{\gamma - 1})$. -/
theorem isBigO_natCast_pred_sub_rpow (γ : ℝ) :
    (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (γ - 1) :=
  Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (tendsto_natCast_pred_sub_rpow_div γ)

/-- For $\gamma < 1$, $k^\gamma - (k - 1)^\gamma \to 0$ as $k \to +\infty$. -/
theorem tendsto_natCast_rpow_sub_pred_zero {γ : ℝ} (hγ : γ < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ - ((k - 1 : ℕ) : ℝ) ^ γ) atTop (𝓝 0) :=
  ((isBigO_natCast_pred_sub_rpow γ).neg_left.congr_left fun _ ↦
    neg_sub _ _).trans_tendsto (tendsto_natCast_rpow_zero (sub_neg.mpr hγ))

/-- Exact two-step mean-value formula for $(k + 1)^\gamma + (k - 1)^\gamma - 2 k^\gamma$
($k \ge 2$). -/
theorem exists_natCast_second_diff_rpow_eq (γ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ ξ ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ),
      ((k + 1 : ℕ) : ℝ) ^ γ + ((k - 1 : ℕ) : ℝ) ^ γ - 2 * (k : ℝ) ^ γ =
        γ * (γ - 1) * ξ ^ (γ - 2) := by
  let φ : ℝ → ℝ := fun h ↦ ((k : ℝ) + h) ^ γ + ((k : ℝ) - h) ^ γ - 2 * (k : ℝ) ^ γ
  let φ' : ℝ → ℝ := fun h ↦ γ * (((k : ℝ) + h) ^ (γ - 1) - ((k : ℝ) - h) ^ (γ - 1))
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ContinuousOn (fun t : ℝ ↦ ((k : ℝ) + t) ^ γ) (Set.Icc 0 1) :=
    (continuousOn_rpow_const_Icc (a := (2 : ℝ)) (b := (k : ℝ) + 1) (γ := γ) zero_lt_two).comp
      (continuous_const.add continuous_id').continuousOn fun _ ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : ContinuousOn (fun t : ℝ ↦ ((k : ℝ) - t) ^ γ) (Set.Icc 0 1) :=
    (continuousOn_rpow_const_Icc (a := (1 : ℝ)) (b := (k : ℝ)) (γ := γ) zero_lt_one).comp
      (continuous_const.sub continuous_id').continuousOn fun _ ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hφ_deriv : ∀ h ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' h) h := fun h hh ↦ by
    have d1 : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) + t) ^ γ) (γ * ((k : ℝ) + h) ^ (γ - 1)) h := by
      simpa only [Function.comp_def, zero_add, mul_one] using (hasDerivAt_rpow_const_pos (γ := γ)
        (by linarith [hh.1])).comp h ((hasDerivAt_const h (k : ℝ)).fun_add (hasDerivAt_id' h))
    have d2 : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) - t) ^ γ) (-(γ * ((k : ℝ) - h) ^ (γ - 1))) h := by
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
        (hasDerivAt_rpow_const_pos (γ := γ) (by linarith [hh.2])).comp h
          ((hasDerivAt_const h (k : ℝ)).fun_sub (hasDerivAt_id' h))
    exact ((d1.fun_add d2).fun_sub (hasDerivAt_const h (2 * (k : ℝ) ^ γ))).congr_deriv
      (by dsimp only [φ']; ring)
  obtain ⟨h, hh, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' zero_lt_one
    ((h1.fun_add h2).fun_sub continuousOn_const) hφ_deriv (fun h ↦ h ^ 2) (fun h ↦ 2 * h)
    (continuousOn_pow 2) fun h _ ↦ by
      simpa only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using hasDerivAt_pow 2 h
  have hk1 : 1 ≤ k := by omega
  have hφ1 : φ 1 = ((k + 1 : ℕ) : ℝ) ^ γ + ((k - 1 : ℕ) : ℝ) ^ γ - 2 * (k : ℝ) ^ γ := by
    simp only [φ, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk1]
  rw [show (1 : ℝ) ^ 2 - 0 ^ 2 = 1 by norm_num, one_mul,
    show φ 0 = 0 by simp only [φ, add_zero, sub_zero]; ring, sub_zero, hφ1] at hcmv
  have hkmh_pos : 0 < (k : ℝ) - h := by linarith [hh.2]
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (γ - 1))
    (fun t ↦ (γ - 1) * t ^ (γ - 1 - 1)) (by linarith [hh.1])
    (continuousOn_rpow_const_Icc (b := (k : ℝ) + h) hkmh_pos)
    fun t ht ↦ hasDerivAt_rpow_const_pos (hkmh_pos.trans ht.1)
  have h2h : 2 * h ≠ 0 := by linarith [hh.1]
  rw [show ((k : ℝ) + h) - ((k : ℝ) - h) = 2 * h by ring, eq_div_iff h2h,
    show γ - 1 - 1 = γ - 2 by ring] at hmvt
  refine ⟨ξ, ⟨by rw [Nat.cast_sub hk1, Nat.cast_one]; linarith [hh.2, hξ.1],
    by rw [Nat.cast_add, Nat.cast_one]; linarith [hh.2, hξ.2]⟩, ?_⟩
  have hgoal : ((k + 1 : ℕ) : ℝ) ^ γ + ((k - 1 : ℕ) : ℝ) ^ γ - 2 * (k : ℝ) ^ γ =
      γ * (((k : ℝ) + h) ^ (γ - 1) - ((k : ℝ) - h) ^ (γ - 1)) / (2 * h) :=
    (eq_div_iff h2h).mpr hcmv.symm
  rw [hgoal, ← hmvt]; field_simp [h2h, hh.1.ne']

/-- Asymptotic limit of the discrete second difference:
$\bigl((k + 1)^\gamma + (k - 1)^\gamma - 2 k^\gamma\bigr) / k^{\gamma - 2} \to \gamma(\gamma - 1)$.
-/
theorem tendsto_natCast_second_diff_rpow_div (γ : ℝ) :
    Tendsto (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) ^ γ + ((k - 1 : ℕ) : ℝ) ^ γ - 2 * (k : ℝ) ^ γ) / (k : ℝ) ^ (γ - 2))
      atTop (𝓝 (γ * (γ - 1))) :=
  tendsto_diff_rpow_div_of_exists (N := 2) tendsto_natCast_pred_div tendsto_natCast_succ_div
    (fun _ hk ↦ Nat.cast_pos.mpr (by omega))
    fun _ hk ↦ exists_natCast_second_diff_rpow_eq γ ((le_max_left 2 1).trans hk)

/-- Big-O bound on the discrete second difference:
$(k + 1)^\gamma + (k - 1)^\gamma - 2 k^\gamma = \mathcal{O}(k^{\gamma - 2})$. -/
theorem isBigO_natCast_second_diff_rpow (γ : ℝ) :
    (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ γ + ((k - 1 : ℕ) : ℝ) ^ γ - 2 * (k : ℝ) ^ γ) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (γ - 2) :=
  Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (tendsto_natCast_second_diff_rpow_div γ)

end DifferenceBounds

section SummationHelpers

/-- A sequence in a Banach space satisfying $f(k) = \mathcal{O}(k^\gamma)$ ($\gamma < -1$) is
summable. -/
theorem summable_of_isBigO_natCast_rpow {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} {γ : ℝ} (hf : f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ) (hγ : γ < -1) :
    Summable f := by
  obtain ⟨C, hC⟩ := hf.bound
  exact .of_norm_bounded_eventually_nat (g := fun k : ℕ ↦ C * (k : ℝ) ^ γ)
    ((Real.summable_nat_rpow.mpr hγ).mul_left C) (hC.mono fun k hk ↦ by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) γ)] using hk)

private lemma isBigO_rpow_mul_rpow {a b : ℝ} :
    (fun k : ℕ ↦ (k : ℝ) ^ a * (k : ℝ) ^ b) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (a + b) :=
  Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le a)
        (Real.rpow_nonneg hk_pos.le b)),
      Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le (a + b)), Real.rpow_add hk_pos]⟩

/-- Summability transfer: $f(k) = \mathcal{O}(k^r)$ and $\rho + r < -1$ imply $\sum k^\rho \|f(k)\|
< +\infty$. -/
theorem summable_rpow_mul_norm_of_isBigO_natCast_rpow {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} {ρ r : ℝ} (hf : f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ r) (hρr : ρ + r < -1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ ρ * ‖f k‖) :=
  summable_of_isBigO_natCast_rpow
    (((Asymptotics.isBigO_refl (fun k : ℕ ↦ (k : ℝ) ^ ρ) atTop).mul hf.norm_left).trans
      isBigO_rpow_mul_rpow) hρr

/-- Real scalar specialization: $a(k) = \mathcal{O}(k^r)$ and $\rho + r < -1$ imply $\sum k^\rho
a(k) < +\infty$. -/
theorem summable_rpow_mul_of_isBigO_natCast_rpow {a : ℕ → ℝ} {ρ r : ℝ}
    (ha : a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ r) (hρr : ρ + r < -1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ ρ * a k) :=
  Summable.of_norm_bounded (summable_rpow_mul_norm_of_isBigO_natCast_rpow ha hρr) fun k ↦ by
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) ρ)]

private lemma log_isBigO_natCast_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun k : ℕ ↦ Real.log (k : ℝ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ ε :=
  (isLittleO_log_rpow_atTop hε).isBigO.comp_tendsto tendsto_natCast_atTop_atTop

/-- Summability of $k^\gamma \ln k$ for $\gamma < -1$. -/
theorem summable_natCast_rpow_mul_log {γ : ℝ} (hγ : γ < -1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ γ * Real.log (k : ℝ)) :=
  summable_rpow_mul_of_isBigO_natCast_rpow
    (log_isBigO_natCast_rpow (by linarith : 0 < (-1 - γ) / 2)) (by linarith)

/-- Summability transfer: $f(k) = \mathcal{O}(k^r \ln k)$ and $\rho + r < -1$ imply $\sum k^\rho
\|f(k)\| < +\infty$. -/
theorem summable_rpow_mul_norm_of_isBigO_natCast_rpow_mul_log {E : Type*}
    [SeminormedAddCommGroup E] {f : ℕ → E} {ρ r : ℝ}
    (hf : f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ r * Real.log (k : ℝ)) (hρr : ρ + r < -1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ ρ * ‖f k‖) :=
  summable_rpow_mul_norm_of_isBigO_natCast_rpow
    (hf.trans (((Asymptotics.isBigO_refl _ atTop).mul
      (log_isBigO_natCast_rpow (by linarith : 0 < (-1 - (ρ + r)) / 2))).trans
      isBigO_rpow_mul_rpow)) (by linarith)

private lemma sum_Icc_one_natCast_rpow_le {γ : ℝ} (hγ : -1 < γ) :
    ∃ C > 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ γ ≤ C * (n : ℝ) ^ (γ + 1) := by
  have hγ1 : 0 < γ + 1 := by linarith
  refine ⟨1 + 1 / (γ + 1), by positivity, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; simp [Real.zero_rpow hγ1.ne']
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rcases le_or_gt 0 γ with hge | hlt
    · calc ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ γ
          ≤ ∑ _k ∈ Finset.Icc 1 n, (n : ℝ) ^ γ := Finset.sum_le_sum fun k hk ↦
            Real.rpow_le_rpow (Nat.cast_nonneg k) (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) hge
        _ ≤ (n : ℝ) * (n : ℝ) ^ γ := by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr
            exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 n).card ≤ n)
        _ = (n : ℝ) ^ (γ + 1) := by rw [add_comm γ 1, Real.rpow_add hn_pos, Real.rpow_one]
        _ ≤ (1 + 1 / (γ + 1)) * (n : ℝ) ^ (γ + 1) := le_mul_of_one_le_left
            (Real.rpow_nonneg hn_pos.le _) (by linarith [div_pos zero_lt_one hγ1])
    · have hsplit : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ γ =
          1 + ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℕ) : ℝ) ^ γ := by
        rw [← Finset.Ico_add_one_right_eq_Icc,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1), Nat.cast_one, Real.one_rpow,
          ← Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ) ^ γ) 1 n 1]
      have hanti : AntitoneOn (fun x : ℝ ↦ x ^ γ) (Set.Icc ((1 : ℕ) : ℝ) (n : ℝ)) :=
        fun _ hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos
          (lt_of_lt_of_le zero_lt_one (by simpa using hx.1)) hxy hlt.le
      have hint : ∫ x in ((1 : ℕ) : ℝ)..(n : ℝ), x ^ γ = ((n : ℝ) ^ (γ + 1) - 1) / (γ + 1) := by
        rw [Nat.cast_one, integral_rpow (Or.inl (by linarith)), Real.one_rpow]
      have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ (γ + 1) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hn1) hγ1.le
      calc ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ γ
          = 1 + ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℕ) : ℝ) ^ γ := hsplit
        _ ≤ 1 + ∫ x in ((1 : ℕ) : ℝ)..(n : ℝ), x ^ γ := by
            gcongr; exact hanti.sum_le_integral_Ico hn1
        _ = 1 + ((n : ℝ) ^ (γ + 1) - 1) / (γ + 1) := by rw [hint]
        _ ≤ (n : ℝ) ^ (γ + 1) + (n : ℝ) ^ (γ + 1) / (γ + 1) :=
            add_le_add hone_le (div_le_div_of_nonneg_right (by linarith) hγ1.le)
        _ = (1 + 1 / (γ + 1)) * (n : ℝ) ^ (γ + 1) := by ring

/-- Partial sum bound $\sum_{k=K}^n k^\gamma \le C n^{\gamma + 1}$ ($\gamma > -1$, $K \ge 1$). -/
theorem sum_Icc_natCast_rpow_le {γ : ℝ} (hγ : -1 < γ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc K n, (k : ℝ) ^ γ ≤ C * (n : ℝ) ^ (γ + 1) :=
  let ⟨C, hC, hle⟩ := sum_Icc_one_natCast_rpow_le hγ
  ⟨C, hC, fun n ↦ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hK le_rfl)
    fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) γ).trans (hle n)⟩

/-- Partial sum upper bound for arbitrary $K \in \mathbb{N}$ and $n \ge 1$ ($\gamma > -1$). -/
theorem sum_Icc_natCast_rpow_le_of_pos {γ : ℝ} (hγ : -1 < γ) (K : ℕ) :
    ∃ C > 0, ∀ n ≥ 1, ∑ k ∈ Finset.Icc K n, (k : ℝ) ^ γ ≤ C * (n : ℝ) ^ (γ + 1) := by
  obtain ⟨C₁, _, hle⟩ := sum_Icc_one_natCast_rpow_le hγ
  refine ⟨C₁ + 1, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) ^ (γ + 1) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by linarith)
  have hsub : ∑ k ∈ Finset.Icc K n, (k : ℝ) ^ γ ≤ ∑ k ∈ Finset.Icc 0 n, (k : ℝ) ^ γ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (Nat.zero_le K) le_rfl)
      fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) γ
  have hsplit : ∑ k ∈ Finset.Icc 0 n, (k : ℝ) ^ γ =
      (0 : ℝ) ^ γ + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ γ := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1),
      Finset.Ico_add_one_right_eq_Icc, Nat.cast_zero]
  have h0 : (0 : ℝ) ^ γ ≤ 1 := by rcases eq_or_ne γ 0 with rfl | hγ0 <;> simp [Real.zero_rpow, *]
  linarith [hle n]

/-- Big-O asymptotic bound $\sum_{k=K}^n k^\gamma = \mathcal{O}(n^{\gamma + 1})$ ($\gamma > -1$). -/
theorem sum_Icc_natCast_rpow_isBigO {γ : ℝ} (hγ : -1 < γ) (K : ℕ) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc K n, (k : ℝ) ^ γ) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (γ + 1) := by
  obtain ⟨C, _, hle⟩ := sum_Icc_natCast_rpow_le_of_pos hγ K
  refine Asymptotics.isBigO_iff.mpr ⟨C, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) γ),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (γ + 1))]; exact hle n hn

/-- Harmonic partial sum bound $\sum_{k=1}^n k^{-1} \le 1 + \ln n$ for all $n \in \mathbb{N}$. -/
theorem sum_Icc_one_inv_le (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log n

/-- Big-O logarithmic bound $\sum_{k=K}^n k^{-1} = \mathcal{O}(\ln n)$ ($K \in \mathbb{N}$). -/
theorem sum_Icc_inv_isBigO_log (K : ℕ) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc K n, (k : ℝ)⁻¹) =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with n hn
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ n)))
  have hsub : ∑ k ∈ Finset.Icc K n, (k : ℝ)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (Nat.zero_le K) le_rfl)
      fun _ _ _ ↦ by positivity).trans_eq (by
        rw [← Finset.Ico_add_one_right_eq_Icc,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1),
          Finset.Ico_add_one_right_eq_Icc, Nat.cast_zero, inv_zero, zero_add])
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.norm_of_nonneg (zero_le_one.trans hlog_ge1)]; linarith [sum_Icc_one_inv_le n]

/-- An eventually nonnegative sequence with uniformly bounded `Finset.Icc K n` sums is summable. -/
theorem summable_of_eventually_nonneg_of_sum_Icc_le {a : ℕ → ℝ} {K : ℕ} {C : ℝ}
    (ha : ∀ k ≥ K, 0 ≤ a k) (hbound : ∀ n : ℕ, ∑ k ∈ Finset.Icc K n, a k ≤ C) : Summable a := by
  rw [← summable_nat_add_iff K]
  refine summable_of_sum_range_le (c := C) (fun n ↦ ha (n + K) (Nat.le_add_left K n)) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp only [Finset.range_zero, Finset.sum_empty]; have hempty := hbound (K - 1)
    by_cases hK0 : K = 0
    · subst hK0; simp only [zero_tsub, Finset.Icc_self, Finset.sum_singleton] at hempty
      exact (ha 0 le_rfl).trans hempty
    · rwa [Finset.Icc_eq_empty_of_lt (by omega : K - 1 < K), Finset.sum_empty] at hempty
  · rw [Finset.range_eq_Ico, Finset.sum_Ico_add' a 0 n K, Nat.zero_add, Nat.add_comm n K,
      ← Nat.sub_add_cancel (by omega : 1 ≤ K + n), Finset.Ico_add_one_right_eq_Icc]
    exact hbound (K + n - 1)

/-- If $a_k \ge 0$ and $[a_{k+1} - a_k]_+$ are summable, then $a_k$ converges. -/
theorem tendsto_of_summable_posPart_diff {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hpos : Summable (fun k : ℕ ↦ max (a (k + 1) - a k) 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto a atTop (𝓝 L) := by
  let p : ℕ → ℝ := fun k ↦ max (a (k + 1) - a k) 0
  let q : ℕ → ℝ := fun k ↦ max (a k - a (k + 1)) 0
  have hpq : ∀ k, a (k + 1) - a k = p k - q k := fun k ↦ by
    rcases le_total (a k) (a (k + 1)) with h | h <;> simp [p, q, h, sub_nonneg]
  have hq_sum : Summable q := summable_of_sum_range_le (fun _ ↦ le_max_right _ _)
    (c := a 0 + ∑' k, p k) fun n ↦ by
      have htel : a n - a 0 = ∑ k ∈ Finset.range n, (p k - q k) := by
        rw [← Finset.sum_range_sub a n]; exact Finset.sum_congr rfl fun k _ ↦ hpq k
      rw [Finset.sum_sub_distrib] at htel
      linarith [ha n, hpos.sum_le_tsum (Finset.range n) fun _ _ ↦ le_max_right _ _]
  have hlim : Tendsto (fun n : ℕ ↦ a n - a 0) atTop (𝓝 (∑' k, (a (k + 1) - a k))) := by
    simpa only [Finset.sum_range_sub] using
      ((hpos.sub hq_sum).congr fun k ↦ (hpq k).symm).hasSum.tendsto_sum_nat
  have ha_lim : Tendsto a atTop (𝓝 (a 0 + ∑' k, (a (k + 1) - a k))) :=
    ((tendsto_const_nhds (x := a 0)).add hlim).congr fun _ ↦ by ring
  exact ⟨a 0 + ∑' k, (a (k + 1) - a k), ge_of_tendsto' ha_lim ha, ha_lim⟩

/-- If $a_k \ge 0$ and $a_{k+1} - a_k \le \omega_k$ eventually with $\omega$ summable, then
$[a_{k+1} - a_k]_+$ is summable and $a_k$ converges. -/
theorem tendsto_of_diff_le_summable {a ω : ℕ → ℝ} {K : ℕ} (ha : ∀ k, 0 ≤ a k)
    (hdiff : ∀ k ≥ K, a (k + 1) - a k ≤ ω k) (hω : Summable ω) :
    Summable (fun k : ℕ ↦ max (a (k + 1) - a k) 0) ∧ ∃ L : ℝ, 0 ≤ L ∧ Tendsto a atTop (𝓝 L) := by
  have hpos : Summable (fun k : ℕ ↦ max (a (k + 1) - a k) 0) :=
    .of_norm_bounded_eventually_nat hω.abs ((eventually_ge_atTop K).mono fun k hk ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((hdiff k hk).trans (le_abs_self _)) (abs_nonneg _))
  exact ⟨hpos, tendsto_of_summable_posPart_diff ha hpos⟩

end SummationHelpers

section ConversionHelpers

/-- Equivalence between big-O of squared norms and big-O of norms against $\sqrt{g}$. -/
theorem isBigO_norm_sq_iff {α E : Type*} [SeminormedAddCommGroup E] {l : Filter α}
    {f : α → E} {g : α → ℝ} (hg : 0 ≤ᶠ[l] g) :
    (fun x ↦ ‖f x‖ ^ 2) =O[l] g ↔ f =O[l] fun x ↦ Real.sqrt (g x) :=
  ⟨fun h ↦ ((h.sqrt hg).congr' (Eventually.of_forall fun x ↦
      Real.sqrt_sq (norm_nonneg (f x))) EventuallyEq.rfl).of_norm_left,
   fun h ↦ let ⟨C, _, hC⟩ := h.exists_nonneg
    Asymptotics.isBigO_iff.mpr ⟨C ^ 2, hg.and hC.bound |>.mono fun x ⟨hgx, hx⟩ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hgx]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg (g x))] at hx
      calc ‖f x‖ ^ 2 ≤ (C * Real.sqrt (g x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        _ = C ^ 2 * g x := by rw [mul_pow, Real.sq_sqrt hgx]⟩⟩

/-- Equivalence between little-o of squared norms and little-o of norms against $\sqrt{g}$. -/
theorem isLittleO_norm_sq_iff {α E : Type*} [SeminormedAddCommGroup E] {l : Filter α}
    {f : α → E} {g : α → ℝ} (hg : 0 ≤ᶠ[l] g) :
    (fun x ↦ ‖f x‖ ^ 2) =o[l] g ↔ f =o[l] fun x ↦ Real.sqrt (g x) :=
  ⟨fun h ↦ ((h.sqrt hg).congr' (Eventually.of_forall fun x ↦
      Real.sqrt_sq (norm_nonneg (f x))) EventuallyEq.rfl).of_norm_left,
   fun h ↦ Asymptotics.isLittleO_iff.mpr fun c hc ↦
    hg.and (h.bound (Real.sqrt_pos.mpr hc)) |>.mono fun x ⟨hgx, hx⟩ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hgx]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg (g x))] at hx
      calc ‖f x‖ ^ 2 ≤ (Real.sqrt c * Real.sqrt (g x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        _ = c * g x := by rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hgx]⟩

private lemma sqrt_natCast_rpow (r : ℝ) (k : ℕ) : Real.sqrt ((k : ℝ) ^ r) = (k : ℝ) ^ (r / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg k), mul_one_div]

/-- Equivalence `(fun k ↦ ‖f k‖ ^ 2) =O[atTop] (k ^ r) ↔ f =O[atTop] (k ^ (r / 2))`. -/
theorem isBigO_norm_sq_rpow_iff {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E} (r : ℝ) :
    ((fun k : ℕ ↦ ‖f k‖ ^ 2) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ r) ↔
      f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (r / 2) := by
  have h : (fun k : ℕ ↦ Real.sqrt ((k : ℝ) ^ r)) =ᶠ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (r / 2) :=
    Eventually.of_forall (sqrt_natCast_rpow r)
  rw [isBigO_norm_sq_iff (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) r)]
  exact ⟨fun hf ↦ hf.congr' EventuallyEq.rfl h, fun hf ↦ hf.congr' EventuallyEq.rfl h.symm⟩

/-- Equivalence `(fun k ↦ ‖f k‖ ^ 2) =o[atTop] (k ^ r) ↔ f =o[atTop] (k ^ (r / 2))`. -/
theorem isLittleO_norm_sq_rpow_iff {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E} (r : ℝ) :
    ((fun k : ℕ ↦ ‖f k‖ ^ 2) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ r) ↔
      f =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (r / 2) := by
  have h : (fun k : ℕ ↦ Real.sqrt ((k : ℝ) ^ r)) =ᶠ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (r / 2) :=
    Eventually.of_forall (sqrt_natCast_rpow r)
  rw [isLittleO_norm_sq_iff (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) r)]
  exact ⟨fun hf ↦ hf.congr' EventuallyEq.rfl h, fun hf ↦ hf.congr' EventuallyEq.rfl h.symm⟩

/-- Taking square roots of `‖f k‖ ^ 2 = O(k ^ r * log k)` yields
`f = O(k ^ (r / 2) * sqrt (log k))`. -/
theorem isBigO_of_norm_sq_rpow_mul_log {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {r : ℝ} (hf : (fun k : ℕ ↦ ‖f k‖ ^ 2) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ r * Real.log (k : ℝ)) :
    f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (r / 2) * Real.sqrt (Real.log (k : ℝ)) := by
  have hg : 0 ≤ᶠ[atTop] fun k : ℕ ↦ (k : ℝ) ^ r * Real.log (k : ℝ) :=
    (eventually_ge_atTop 1).mono fun k hk ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) r) (Real.log_nonneg (Nat.one_le_cast.mpr hk))
  refine ((isBigO_norm_sq_iff hg).mp hf).congr' EventuallyEq.rfl
    ((eventually_ge_atTop 1).mono fun k _ ↦ by
      dsimp only; rw [Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg k) r), sqrt_natCast_rpow])

/-- From summability of $k^\gamma \|f(k)\|$ to $f(k) = o(k^{-\gamma})$. -/
theorem isLittleO_of_summable_rpow_mul_norm {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {γ : ℝ} (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ γ * ‖f k‖)) :
    f =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-γ) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [eventually_ge_atTop 1,
    hsum.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 hc)] with k hk hball
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : (k : ℝ) ^ γ * ‖f k‖ < c := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hk_pos.le γ), abs_norm] using hball
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le (-γ)), Real.rpow_neg hk_pos.le]
  have hmul := mul_le_mul_of_nonneg_left h1.le (inv_pos.mpr (natCast_rpow_pos hk γ)).le
  rwa [← mul_assoc, inv_mul_cancel₀ (natCast_rpow_ne_zero hk γ), one_mul, mul_comm] at hmul

/-- From summability of $k^\gamma a(k)$ with $a(k) \ge 0$ to $a(k) = o(k^{-\gamma})$. -/
theorem isLittleO_of_summable_rpow_mul {a : ℕ → ℝ} {γ : ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ γ * a k)) :
    a =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-γ) :=
  isLittleO_of_summable_rpow_mul_norm (hsum.congr fun k ↦ by rw [Real.norm_of_nonneg (ha k)])

/-- From summability of $k^\gamma \|f(k)\|^2$ to $f(k) = o(k^{-\gamma / 2})$. -/
theorem isLittleO_of_summable_rpow_mul_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} {γ : ℝ} (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ γ * ‖f k‖ ^ 2)) :
    f =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-γ / 2) :=
  (isLittleO_norm_sq_rpow_iff (-γ)).mp (isLittleO_of_summable_rpow_mul (fun _ ↦ sq_nonneg _) hsum)

/-- A big-O bound against $k^\gamma$ with $\gamma < 0$ implies `‖f k‖ → 0`. -/
theorem tendsto_norm_zero_of_isBigO_rpow {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {γ : ℝ} (hf : f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ) (hγ : γ < 0) :
    Tendsto (fun k : ℕ ↦ ‖f k‖) atTop (𝓝 0) :=
  hf.norm_left.trans_tendsto (tendsto_natCast_rpow_zero hγ)

/-- A big-O bound against $k^\gamma$ with $\gamma < 0$ implies convergence to $0$. -/
theorem tendsto_zero_of_isBigO_rpow {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {γ : ℝ} (hf : f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ) (hγ : γ < 0) : Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_zero_of_isBigO_rpow hf hγ)

/-- A sequence on $\mathbb{N}$ is $\mathcal{O}(1)$ if and only if its norm is globally bounded. -/
theorem isBigO_one_nat_iff_bddAbove {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E} :
    (f =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) ↔ ∃ C : ℝ, ∀ k : ℕ, ‖f k‖ ≤ C := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦ Asymptotics.isBigO_iff.mpr ⟨max C 0, Eventually.of_forall
    fun k ↦ by simpa only [norm_one, mul_one] using (hC k).trans (le_max_left C 0)⟩⟩
  obtain ⟨C₀, hC₀⟩ := h.bound; obtain ⟨N, hN⟩ := eventually_atTop.mp hC₀
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, ‖f j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨max C₀ 0 + ∑ j ∈ Finset.range N, ‖f j‖, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hfk : ‖f k‖ ≤ C₀ := by simpa only [norm_one, mul_one] using hN k hk
    linarith [le_max_left C₀ (0 : ℝ)]
  · have hle : ‖f k‖ ≤ ∑ j ∈ Finset.range N, ‖f j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_range.mpr (by omega))
    linarith [le_max_right C₀ (0 : ℝ)]

/-- Characterization of `f =O[atTop] g` via an explicit positive constant on `[K, ∞)`. -/
theorem isBigO_nat_iff_exists_pos {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {g : ℕ → ℝ} {K : ℕ} (hg : ∀ k ≥ K, 0 < g k) :
    f =O[atTop] g ↔ ∃ C > 0, ∀ k ≥ K, ‖f k‖ ≤ C * g k := by
  refine ⟨fun h ↦ ?_, fun ⟨C, _, hC⟩ ↦ Asymptotics.isBigO_iff.mpr ⟨C,
    (eventually_ge_atTop K).mono fun k hk ↦ by
      rw [Real.norm_of_nonneg (hg k hk).le]; exact hC k hk⟩⟩
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := h.exists_pos; obtain ⟨N, hN⟩ := eventually_atTop.mp hC₀.bound
  have hnn : 0 ≤ ∑ j ∈ Finset.Ico K N, ‖f j‖ / g j :=
    Finset.sum_nonneg fun j hj ↦ div_nonneg (norm_nonneg _) (hg j (Finset.mem_Ico.mp hj).1).le
  refine ⟨C₀ + ∑ j ∈ Finset.Ico K N, ‖f j‖ / g j, by linarith, fun k hk ↦ ?_⟩
  by_cases hkn : N ≤ k
  · have hk_bd := hN k hkn; rw [Real.norm_of_nonneg (hg k hk).le] at hk_bd
    exact hk_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (hg k hk).le)
  · have hle : ‖f k‖ / g k ≤ ∑ j ∈ Finset.Ico K N, ‖f j‖ / g j := Finset.single_le_sum
      (fun j hj ↦ div_nonneg (norm_nonneg (f j)) (hg j (Finset.mem_Ico.mp hj).1).le)
      (Finset.mem_Ico.mpr ⟨hk, by omega⟩)
    exact (div_le_iff₀ (hg k hk)).mp (by linarith)

/-- Eventual bound `(k ^ γ) * ‖f k‖ ≤ C` implies `f =O[atTop] (k ^ (-γ))`. -/
theorem isBigO_rpow_of_rpow_mul_norm_le {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {γ C : ℝ} (hbd : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ γ * ‖f k‖ ≤ C) :
    f =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-γ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hbd] with k hk hle
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le (-γ)), Real.rpow_neg hk_pos.le]
  have hmul := mul_le_mul_of_nonneg_left (hle.trans (le_max_left C (0 : ℝ)))
    (inv_nonneg.mpr (natCast_rpow_pos hk γ).le)
  rwa [← mul_assoc, inv_mul_cancel₀ (natCast_rpow_ne_zero hk γ), one_mul, mul_comm] at hmul

end ConversionHelpers

/-! ### 3. Forward summability lemma -/

section ForwardSummability

private lemma summable_of_mul_le_rpow_mul_add_diff {a ω b : ℕ → ℝ} {K : ℕ} {c q : ℝ}
    (hc : 0 < c) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k ≥ K, c * a k ≤ (k : ℝ) ^ q * ω k + (b k - b (k + 1)))
    (hω : ∀ k, 0 ≤ ω k) (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ω k)) : Summable a := by
  rw [← summable_nat_add_iff K]
  refine summable_of_sum_range_le (fun n ↦ ha (n + K))
    (c := (b K + ∑' k : ℕ, (k : ℝ) ^ q * ω k) / c) fun n ↦ ?_
  have hle_sum : ∑ j ∈ Finset.range n, (c * a (j + K)) ≤
      ∑ j ∈ Finset.range n, ((j + K : ℕ) : ℝ) ^ q * ω (j + K) +
        ∑ j ∈ Finset.range n, (b (j + K) - b (j + 1 + K)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [Nat.add_right_comm] using hstep (j + K) (Nat.le_add_left K j)
  have htel : ∑ j ∈ Finset.range n, (b (j + K) - b (j + 1 + K)) = b K - b (n + K) := by
    simpa only [zero_add, neg_sub_neg] using Finset.sum_range_sub (fun j ↦ -b (j + K)) n
  have hω_le : ∑ j ∈ Finset.range n, ((j + K : ℕ) : ℝ) ^ q * ω (j + K) ≤
      ∑' k : ℕ, (k : ℝ) ^ q * ω k := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ) ^ q * ω k) 0 n K,
      Nat.zero_add]
    exact hsum.sum_le_tsum (Finset.Ico K (n + K)) fun k _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) q) (hω k)
  rw [le_div_iff₀ hc, mul_comm _ c, Finset.mul_sum]; linarith [hb (n + K)]

/-- **Forward summability criterion**: if $a_k, \omega_k \ge 0$, $a_{k+1} \le (1 - \alpha / k^q) a_k
+ \omega_k$ for $k \ge k_0$ ($0 < q \le 1$, $\alpha > 1$ if $q = 1$, $\alpha > 0$ if $q < 1$),
and $\sum_k k^q \omega_k < +\infty$, then $\sum_k a_k < +\infty$. -/
theorem summable_of_le_one_sub_div_rpow_add {a ω : ℕ → ℝ} {k₀ : ℕ} {α q : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hω : ∀ k, 0 ≤ ω k)
    (hrec : ∀ k ≥ k₀, a (k + 1) ≤ (1 - α / (k : ℝ) ^ q) * a k + ω k)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hα_one : q = 1 → 1 < α) (hα_lt : q < 1 → 0 < α)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ω k)) : Summable a := by
  let b : ℕ → ℝ := fun k ↦ ((k - 1 : ℕ) : ℝ) ^ q * a k
  have hb : ∀ k, 0 ≤ b k := fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) q) (ha k)
  have hstep_mul : ∀ k, k₀ ≤ k → 1 ≤ k →
      (k : ℝ) ^ q * a (k + 1) ≤ ((k : ℝ) ^ q - α) * a k + (k : ℝ) ^ q * ω k := fun k hk h1 ↦ by
    have hkq := natCast_rpow_pos h1 q
    have hmul := mul_le_mul_of_nonneg_left (hrec k hk) hkq.le
    have hcoeff : (k : ℝ) ^ q * ((1 - α / (k : ℝ) ^ q) * a k) = ((k : ℝ) ^ q - α) * a k := by
      field_simp [hkq.ne']
    rw [mul_add, hcoeff] at hmul; exact hmul
  rcases hq1.eq_or_lt with rfl | hq_lt
  · refine summable_of_mul_le_rpow_mul_add_diff (c := α - 1) (K := max k₀ 1) (q := 1)
      (sub_pos.mpr (hα_one rfl)) ha hb (fun k hk ↦ ?_) hω hsum
    have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans hk
    have h := hstep_mul k ((le_max_left k₀ 1).trans hk) hk1
    simp only [b, Nat.add_one_sub_one, Real.rpow_one, Nat.cast_sub hk1, Nat.cast_one] at h ⊢
    linarith
  · have hα : 0 < α := hα_lt hq_lt
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      ((tendsto_natCast_rpow_sub_pred_zero hq_lt).eventually (gt_mem_nhds (half_pos hα)))
    refine summable_of_mul_le_rpow_mul_add_diff (c := α / 2) (K := max (max k₀ 1) K₁) (q := q)
      (half_pos hα) ha hb (fun k hk ↦ ?_) hω hsum
    have h := hstep_mul k ((le_max_left k₀ 1 |>.trans (le_max_left _ K₁)).trans hk)
      ((le_max_right k₀ 1 |>.trans (le_max_left _ K₁)).trans hk)
    have hgap := hK₁ k ((le_max_right _ K₁).trans hk)
    have hstep_a : ((k : ℝ) ^ q - α) * a k ≤ (((k - 1 : ℕ) : ℝ) ^ q - α / 2) * a k :=
      mul_le_mul_of_nonneg_right (by linarith) (ha k)
    dsimp only [b]; rw [Nat.add_one_sub_one]; linarith

/-- Specialization of the forward summability criterion using `alphaSeq`. -/
theorem summable_of_le_alphaSeq_mul_add {a ω : ℕ → ℝ} {k₀ : ℕ} {α q : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hω : ∀ k, 0 ≤ ω k)
    (hrec : ∀ k ≥ k₀, a (k + 1) ≤ alphaSeq α q k * a k + ω k)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hα_one : q = 1 → 1 < α) (hα_lt : q < 1 → 0 < α)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ω k)) : Summable a :=
  summable_of_le_one_sub_div_rpow_add ha hω hrec hq0 hq1 hα_one hα_lt hsum

end ForwardSummability

/-! ### 4. Integrating-factor product sequence and asymptotic estimates -/

section ProductIntegratingFactor

/-- Product integrating-factor weight
$\pi_k = \bigl(\prod_{i = K_0}^k (1 - H / i^\beta)\bigr)^{-1}$. -/
noncomputable def piSeq (H β : ℝ) (K₀ k : ℕ) : ℝ :=
  (∏ i ∈ Finset.Icc K₀ k, (1 - H / (i : ℝ) ^ β))⁻¹

/-- Explicit formula for `piSeq`. -/
theorem piSeq_def (H β : ℝ) (K₀ k : ℕ) :
    piSeq H β K₀ k = (∏ i ∈ Finset.Icc K₀ k, (1 - H / (i : ℝ) ^ β))⁻¹ := rfl

/-- Before the starting index $K_0$, `piSeq H β K₀ k = 1`. -/
theorem piSeq_of_lt {H β : ℝ} {K₀ k : ℕ} (hk : k < K₀) : piSeq H β K₀ k = 1 := by
  simp [piSeq_def, Finset.Icc_eq_empty_of_lt hk]

/-- For $H > 0$, $\beta > 0$, $K_0 > H^{1/\beta}$, and $i \ge K_0$, each factor $1 - H / i^\beta$
lies strictly in $(0, 1)$. -/
theorem one_sub_div_rpow_pos_and_lt_one {H β : ℝ} (hH : 0 < H) (hβ : 0 < β) {K₀ : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) {i : ℕ} (hi : K₀ ≤ i) :
    0 < 1 - H / (i : ℝ) ^ β ∧ 1 - H / (i : ℝ) ^ β < 1 := by
  have hi_pos : (0 : ℝ) < i := ((Real.rpow_pos_of_pos hH _).trans hK₀).trans_le (Nat.cast_le.mpr hi)
  have hpow_lt : H < (i : ℝ) ^ β := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hH.le _) (hK₀.trans_le (Nat.cast_le.mpr hi)) hβ
    rwa [← Real.rpow_mul hH.le, one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
  exact ⟨sub_pos.mpr ((div_lt_one (Real.rpow_pos_of_pos hi_pos β)).mpr hpow_lt),
    sub_lt_self 1 (div_pos hH (Real.rpow_pos_of_pos hi_pos β))⟩

/-- One-step multiplicative recurrence for `piSeq`: for $k + 1 \ge K_0$,
$\pi_{k+1} = \pi_k (1 - H / (k+1)^\beta)^{-1}$. -/
theorem piSeq_succ (H β : ℝ) {K₀ k : ℕ} (hk : K₀ ≤ k + 1) :
    piSeq H β K₀ (k + 1) = piSeq H β K₀ k * (1 - H / ((k + 1 : ℕ) : ℝ) ^ β)⁻¹ := by
  have hIcc : Finset.Icc K₀ (k + 1) = insert (k + 1) (Finset.Icc K₀ k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [piSeq_def, piSeq_def, hIcc, Finset.prod_insert (by simp), mul_inv, mul_comm]

/-- Backward one-step relation for `piSeq` at $k \ge K_0 + 1$. -/
theorem piSeq_eq_mul_piSeq_pred (H β : ℝ) {K₀ k : ℕ} (hk : K₀ + 1 ≤ k) :
    piSeq H β K₀ k = piSeq H β K₀ (k - 1) * (1 - H / (k : ℝ) ^ β)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + (K₀ + 1) = m + K₀ + 1 by omega, show m + K₀ + 1 - 1 = m + K₀ by omega]
  exact piSeq_succ H β (by omega)

/-- Positivity of `piSeq` for every $k \in \mathbb{N}$. -/
theorem piSeq_pos {H β : ℝ} (hH : 0 < H) (hβ : 0 < β) {K₀ : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) (k : ℕ) : 0 < piSeq H β K₀ k :=
  inv_pos.mpr (Finset.prod_pos fun _ hi ↦
    (one_sub_div_rpow_pos_and_lt_one hH hβ hK₀ (Finset.mem_Icc.mp hi).1).1)

/-- Monotonicity of `piSeq` on $\mathbb{N}$. -/
theorem piSeq_monotone {H β : ℝ} (hH : 0 < H) (hβ : 0 < β) {K₀ : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) : Monotone (piSeq H β K₀) :=
  monotone_nat_of_le_succ fun k ↦ by
    by_cases hk : K₀ ≤ k + 1
    · rw [piSeq_succ H β hk]
      have hfac := one_sub_div_rpow_pos_and_lt_one hH hβ hK₀ hk
      exact le_mul_of_one_le_right (piSeq_pos hH hβ hK₀ k).le ((one_le_inv₀ hfac.1).mpr hfac.2.le)
    · rw [piSeq_of_lt (by omega), piSeq_of_lt (by omega)]

/-- Lower bound `1 ≤ piSeq H β K₀ k` for every $k \in \mathbb{N}$. -/
theorem piSeq_ge_one {H β : ℝ} (hH : 0 < H) (hβ : 0 < β) {K₀ : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) (k : ℕ) : 1 ≤ piSeq H β K₀ k := by
  have hK₀_pos : 0 < K₀ := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hH _).trans hK₀)
  calc (1 : ℝ) = piSeq H β K₀ 0 := (piSeq_of_lt hK₀_pos).symm
    _ ≤ piSeq H β K₀ k := piSeq_monotone hH hβ hK₀ (Nat.zero_le k)

/-- Strict step growth `piSeq ... k < piSeq ... (k + 1)` whenever $K_0 \le k + 1$. -/
theorem piSeq_lt_succ {H β : ℝ} (hH : 0 < H) (hβ : 0 < β) {K₀ : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) {k : ℕ} (hk : K₀ ≤ k + 1) :
    piSeq H β K₀ k < piSeq H β K₀ (k + 1) := by
  rw [piSeq_succ H β hk]
  have hfac := one_sub_div_rpow_pos_and_lt_one hH hβ hK₀ hk
  exact lt_mul_of_one_lt_right (piSeq_pos hH hβ hK₀ k) ((one_lt_inv₀ hfac.1).mpr hfac.2)

private lemma log_piSeq_succ_sub {H β : ℝ} (hH : 0 < H) (hβ : 0 < β) {K₀ n : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) (hn : K₀ ≤ n + 1) :
    Real.log (piSeq H β K₀ (n + 1)) - Real.log (piSeq H β K₀ n) =
      -Real.log (1 - H / ((n + 1 : ℕ) : ℝ) ^ β) := by
  have hfac := one_sub_div_rpow_pos_and_lt_one hH hβ hK₀ hn
  rw [piSeq_succ H β hn,
    Real.log_mul (piSeq_pos hH hβ hK₀ n).ne' (inv_pos.mpr hfac.1).ne', Real.log_inv]; ring

private lemma tendsto_log_one_add_div_self {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[≠] 0)) :
    Tendsto (fun n : ℕ ↦ Real.log (1 + u n) / u n) atTop (𝓝 1) := by
  have hderiv : Tendsto (fun v : ℝ ↦ v⁻¹ * (Real.log (1 + v) - Real.log 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [inv_one, smul_eq_mul] using (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
  refine (hderiv.comp hu).congr' (Eventually.of_forall fun _ ↦ ?_)
  simp only [Function.comp_apply, Real.log_one, sub_zero, div_eq_mul_inv, mul_comm]

private lemma tendsto_neg_log_one_sub_div_self {t : ℕ → ℝ}
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n) (ht_lim : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ -Real.log (1 - t n) / t n) atTop (𝓝 1) := by
  have hneg : Tendsto (fun n : ℕ ↦ -t n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [neg_zero] using ht_lim.neg,
      ht_pos.mono fun _ h ↦ neg_ne_zero.mpr h.ne'⟩
  refine (tendsto_log_one_add_div_self hneg).congr' (ht_pos.mono fun n hn ↦ ?_)
  simp only [← sub_eq_add_neg]; field_simp [hn.ne']

/-- Limit $\lim_{n \to \infty} \frac{\ln \pi_n}{n^{1 - \beta}} = \frac{H}{1 - \beta}$ for
$0 < \beta < 1$, established via Stolz–Cesàro. -/
theorem tendsto_log_piSeq_div_rpow {H β : ℝ} (hH : 0 < H) (hβ0 : 0 < β) (hβ1 : β < 1) {K₀ : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) :
    Tendsto (fun n : ℕ ↦ Real.log (piSeq H β K₀ n) / (n : ℝ) ^ (1 - β))
      atTop (𝓝 (H / (1 - β))) := by
  let a : ℕ → ℝ := fun n ↦ Real.log (piSeq H β K₀ n); let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 - β)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hb_mono : StrictMono b := fun _ _ hmn ↦
    Real.rpow_lt_rpow (Nat.cast_nonneg _) (Nat.cast_lt.mpr hmn) h1β
  have hlog_fac := tendsto_neg_log_one_sub_div_self
    ((eventually_ge_atTop 1).mono fun _ _ ↦ div_pos hH (natCast_rpow_pos (by omega) β))
    (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_rpow_atTop hβ0).comp (tendsto_add_atTop_nat 1)))
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) ^ (1 - β) - (n : ℝ) ^ (1 - β)) / ((n + 1 : ℕ) : ℝ) ^ (-β))
      atTop (𝓝 (1 - β)) := by
    simpa only [mul_one] using ((tendsto_natCast_succ_sub_rpow_div (1 - β)).mul
      (tendsto_rpow_ratio_one tendsto_natCast_div_succ (-β))).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [show 1 - β - 1 = -β by ring, Real.div_rpow hn_pos.le hn1_pos.le]
        field_simp [(Real.rpow_pos_of_pos hn_pos (-β)).ne',
          (Real.rpow_pos_of_pos hn1_pos (-β)).ne'])
  have hfac2 : Tendsto (fun n : ℕ ↦ (H / ((n + 1 : ℕ) : ℝ) ^ β) /
      (((n + 1 : ℕ) : ℝ) ^ (1 - β) - (n : ℝ) ^ (1 - β))) atTop (𝓝 (H / (1 - β))) :=
    ((tendsto_const_nhds (x := H)).div hdiff_lim h1β.ne').congr'
      ((eventually_ge_atTop 1).mono fun n _ ↦ by
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [Pi.div_apply]; rw [Real.rpow_neg hn1_pos.le]
        field_simp [(Real.rpow_pos_of_pos hn1_pos β).ne'])
  have hab_lim : Tendsto (fun n : ℕ ↦ (b (n + 1) - b n)⁻¹ • (a (n + 1) - a n))
      atTop (𝓝 (H / (1 - β))) := by
    simpa only [one_mul] using (hlog_fac.mul hfac2).congr'
      ((eventually_ge_atTop K₀).mono fun n hn ↦ by
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hne_t : H / ((n + 1 : ℕ) : ℝ) ^ β ≠ 0 :=
          (div_pos hH (Real.rpow_pos_of_pos hn1_pos β)).ne'
        simp only [smul_eq_mul, a, b, log_piSeq_succ_sub hH hβ0 hK₀ (n := n) (by omega)]
        set L : ℝ := -Real.log (1 - H / ((n + 1 : ℕ) : ℝ) ^ β); field_simp [hne_t])
  exact (Filter.tendsto_stolz_cesaro_atTop hb_mono (tendsto_natCast_rpow_atTop h1β) hab_lim).congr
    fun _ ↦ by simp only [smul_eq_mul, a, b, div_eq_inv_mul]

/-- Integrating-factor product bounds for $0 < \beta < 1$: eventually
$\exp(C_1 n^{1 - \beta}) \le \pi_n \le \exp(C_2 n^{1 - \beta})$. -/
theorem piSeq_rpow_bounds {H β : ℝ} (hH : 0 < H) (hβ0 : 0 < β) (hβ1 : β < 1) {K₀ : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (C₁ * (n : ℝ) ^ (1 - β)) ≤ piSeq H β K₀ n ∧
        piSeq H β K₀ n ≤ Real.exp (C₂ * (n : ℝ) ^ (1 - β)) := by
  set L : ℝ := H / (1 - β); have hL : 0 < L := div_pos hH (sub_pos.mpr hβ1)
  refine ⟨L / 2, 2 * L, half_pos hL, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_log_piSeq_div_rpow hH hβ0 hβ1 hK₀).eventually
    (Ioo_mem_nhds (by linarith : L / 2 < L) (by linarith : L < 2 * L))] with n hn hmem
  have hpow := natCast_rpow_pos hn (1 - β); have hlog := Real.exp_log (piSeq_pos hH hβ0 hK₀ n)
  exact ⟨(Real.exp_le_exp.mpr ((le_div_iff₀ hpow).mp hmem.1.le)).trans_eq hlog,
    hlog.symm.trans_le (Real.exp_le_exp.mpr ((div_le_iff₀ hpow).mp hmem.2.le))⟩

/-- Logarithmic asymptotic $\lim_{n \to \infty} \frac{\ln \pi_n}{\ln n} = H$ ($\beta = 1$). -/
theorem tendsto_log_piSeq_div_log {H : ℝ} (hH : 0 < H) {K₀ : ℕ} (hK₀ : H < (K₀ : ℝ)) :
    Tendsto (fun n : ℕ ↦ Real.log (piSeq H 1 K₀ n) / Real.log (n : ℝ)) atTop (𝓝 H) := by
  have hK₀' : H ^ (1 / (1 : ℝ)) < (K₀ : ℝ) := by simpa only [div_one, Real.rpow_one] using hK₀
  let a : ℕ → ℝ := fun m ↦ Real.log (piSeq H 1 K₀ (m + 2))
  let b : ℕ → ℝ := fun m ↦ Real.log ((m + 2 : ℕ) : ℝ)
  have hb_mono : StrictMono b := fun _ _ hmn ↦
    Real.log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 2)
  have hlog_num := tendsto_neg_log_one_sub_div_self
    (Eventually.of_forall fun _ ↦ div_pos hH (Nat.cast_pos.mpr (Nat.succ_pos _)))
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)))
  have hlog_den := tendsto_log_one_add_div_self (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)),
      Eventually.of_forall fun _ ↦ div_ne_zero one_ne_zero (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'⟩)
  have hratio_m : Tendsto (fun m : ℕ ↦
      (H / ((m + 3 : ℕ) : ℝ)) * (1 / ((m + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 H) := by
    simpa only [mul_one] using
      ((tendsto_natCast_div_succ.comp (tendsto_add_atTop_nat 2)).const_mul H).congr fun m ↦ by
        simp only [Function.comp_apply, one_div, inv_inv, show m + 2 + 1 = m + 3 by omega]
        field_simp [Nat.cast_ne_zero.mpr (by omega : m + 3 ≠ 0)]
  have hab_lim : Tendsto (fun m : ℕ ↦ (b (m + 1) - b m)⁻¹ • (a (m + 1) - a m)) atTop (𝓝 H) := by
    simpa only [div_one, one_mul] using ((hlog_num.div hlog_den one_ne_zero).mul hratio_m).congr'
      ((eventually_ge_atTop K₀).mono fun m _ ↦ by
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have ha_diff : a (m + 1) - a m = -Real.log (1 - H / ((m + 3 : ℕ) : ℝ)) := by
          simpa only [Real.rpow_one, show m + 1 + 2 = m + 3 by omega] using
            log_piSeq_succ_sub hH zero_lt_one hK₀' (n := m + 2) (by omega)
        have hb_diff : b (m + 1) - b m = Real.log (1 + 1 / ((m + 2 : ℕ) : ℝ)) := by
          dsimp only [b]; rw [show m + 1 + 2 = m + 3 by omega, ← Real.log_div hm3.ne' hm2.ne']
          congr 1; push_cast; field_simp [hm2.ne']; ring
        have hL₂ : 0 < Real.log (1 + 1 / ((m + 2 : ℕ) : ℝ)) :=
          Real.log_pos (by linarith [div_pos zero_lt_one hm2])
        dsimp only [Pi.div_apply, Pi.mul_apply]
        rw [Nat.succ_eq_add_one, show m + 2 + 1 = m + 3 by omega]
        set L₁ : ℝ := -Real.log (1 - H / ((m + 3 : ℕ) : ℝ))
        set L₂ : ℝ := Real.log (1 + 1 / ((m + 2 : ℕ) : ℝ))
        simp only [smul_eq_mul, ha_diff, hb_diff]
        change (L₁ / (H / ((m + 3 : ℕ) : ℝ))) / (L₂ / (1 / ((m + 2 : ℕ) : ℝ))) *
            ((H / ((m + 3 : ℕ) : ℝ)) * (1 / ((m + 2 : ℕ) : ℝ))⁻¹) = L₂⁻¹ * L₁
        field_simp [(div_pos hH hm3).ne', hL₂.ne', (div_pos zero_lt_one hm2).ne'])
  rw [← tendsto_add_atTop_iff_nat 2]
  exact (Filter.tendsto_stolz_cesaro_atTop hb_mono (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))) hab_lim).congr fun _ ↦ by
    simp only [smul_eq_mul, a, b, div_eq_inv_mul]

private lemma neg_log_one_sub_le_add_two_sq {t : ℝ} (ht1 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ t + 2 * t ^ 2 := by
  have h1t : 0 < 1 - t := by linarith
  have hlog : -Real.log (1 - t) ≤ (1 - t)⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
  have hpoly : (1 - t)⁻¹ - 1 ≤ t + 2 * t ^ 2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1t]
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 - 2 * t)]
  exact hlog.trans hpoly

/-- Big-O bound $\pi_n = \mathcal{O}(n^H)$ in the critical case $\beta = 1$. -/
theorem piSeq_one_isBigO {H : ℝ} (hH : 0 < H) {K₀ : ℕ} (hK₀ : H < (K₀ : ℝ)) :
    piSeq H 1 K₀ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ H := by
  have hK₀' : H ^ (1 / (1 : ℝ)) < (K₀ : ℝ) := by simpa only [div_one, Real.rpow_one] using hK₀
  let K₁ : ℕ := max K₀ (Nat.ceil (2 * H) + 1)
  have hK₁_pos : 1 ≤ K₁ := (Nat.le_add_left 1 _).trans (le_max_right _ _)
  let M : ℝ := Real.log (piSeq H 1 K₀ (K₁ - 1)) + H + 2 * H ^ 2 * ∑' i : ℕ, ((i : ℝ) ^ 2)⁻¹
  refine Asymptotics.isBigO_iff.mpr ⟨Real.exp M, (eventually_ge_atTop K₁).mono fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hK₁_pos.trans hn)
  have hpi_pos := piSeq_pos hH zero_lt_one hK₀' n
  have hfac_pos : ∀ i ∈ Finset.Icc K₁ n, 0 < 1 - H / (i : ℝ) := fun i hi ↦ by
    simpa only [Real.rpow_one] using (one_sub_div_rpow_pos_and_lt_one hH zero_lt_one hK₀'
      ((le_max_left _ _).trans (Finset.mem_Icc.mp hi).1)).1
  have hprod_split : piSeq H 1 K₀ n =
      piSeq H 1 K₀ (K₁ - 1) * (∏ i ∈ Finset.Icc K₁ n, (1 - H / (i : ℝ)))⁻¹ := by
    have hsplit : Finset.Icc K₀ n = Finset.Icc K₀ (K₁ - 1) ∪ Finset.Icc K₁ n := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [piSeq_def, piSeq_def, hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      by simp only [Finset.mem_Icc] at h1 h2; omega), mul_inv]; simp only [Real.rpow_one]
  have hlog_eq : Real.log (piSeq H 1 K₀ n) = Real.log (piSeq H 1 K₀ (K₁ - 1)) +
      ∑ i ∈ Finset.Icc K₁ n, (-Real.log (1 - H / (i : ℝ))) := by
    rw [hprod_split, Real.log_mul (piSeq_pos hH zero_lt_one hK₀' (K₁ - 1)).ne'
      (inv_pos.mpr (Finset.prod_pos hfac_pos)).ne', Real.log_inv,
      Real.log_prod fun i hi ↦ (hfac_pos i hi).ne', ← Finset.sum_neg_distrib]
  have hsum_bd : ∑ i ∈ Finset.Icc K₁ n, (-Real.log (1 - H / (i : ℝ))) ≤
      H * ∑ i ∈ Finset.Icc K₁ n, (i : ℝ)⁻¹ +
        2 * H ^ 2 * ∑ i ∈ Finset.Icc K₁ n, ((i : ℝ) ^ 2)⁻¹ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_ge : Nat.ceil (2 * H) + 1 ≤ i := (le_max_right K₀ _).trans (Finset.mem_Icc.mp hi).1
    have h2H : 2 * H ≤ (i : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * H) ≤ i))
    have hi_pos : (0 : ℝ) < i := by linarith
    calc -Real.log (1 - H / (i : ℝ)) ≤ H / (i : ℝ) + 2 * (H / (i : ℝ)) ^ 2 :=
          neg_log_one_sub_le_add_two_sq ((div_le_div_iff₀ hi_pos zero_lt_two).mpr (by linarith))
      _ = H * (i : ℝ)⁻¹ + 2 * H ^ 2 * ((i : ℝ) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_pow, inv_pow]; ring
  have hinv_bd : ∑ i ∈ Finset.Icc K₁ n, (i : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hK₁_pos le_rfl)
      fun _ _ _ ↦ by positivity).trans (sum_Icc_one_inv_le n)
  have hsq_bd : ∑ i ∈ Finset.Icc K₁ n, ((i : ℝ) ^ 2)⁻¹ ≤ ∑' i : ℕ, ((i : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).sum_le_tsum _ fun _ _ ↦ by positivity
  have hlog_le : Real.log (piSeq H 1 K₀ n) ≤ M + H * Real.log (n : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hinv_bd hH.le,
      mul_le_mul_of_nonneg_left hsq_bd (by positivity : 0 ≤ 2 * H ^ 2)]
  rw [Real.norm_of_nonneg hpi_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le H)]
  exact (Real.exp_log hpi_pos).symm.trans_le ((Real.exp_le_exp.mpr hlog_le).trans_eq (by
    rw [Real.exp_add, mul_comm H, ← Real.rpow_def_of_pos hn_pos]))

private lemma piSeq_mul_rpow_diff_div {H β : ℝ} (hH : 0 < H) (hβ0 : 0 < β) {K₀ : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) (γ : ℝ) {n : ℕ} (hn : K₀ ≤ n) (hK₀_pos : 1 ≤ K₀) :
    (((n + 1 : ℕ) : ℝ) ^ (γ + β) * piSeq H β K₀ (n + 1) - (n : ℝ) ^ (γ + β) * piSeq H β K₀ n) /
      (((n + 1 : ℕ) : ℝ) ^ γ * piSeq H β K₀ (n + 1)) =
      (((n + 1 : ℕ) : ℝ) ^ (γ + β) - (n : ℝ) ^ (γ + β)) / ((n + 1 : ℕ) : ℝ) ^ γ +
        H * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (γ + β) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hK₀_pos.trans hn)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac := one_sub_div_rpow_pos_and_lt_one hH hβ0 hK₀ (by omega : K₀ ≤ n + 1)
  have hpi_rel : piSeq H β K₀ n = (1 - H / ((n + 1 : ℕ) : ℝ) ^ β) * piSeq H β K₀ (n + 1) := by
    rw [piSeq_succ H β (by omega), mul_left_comm, mul_inv_cancel₀ hfac.1.ne', mul_one]
  rw [hpi_rel, Real.div_rpow hn_pos.le hn1_pos.le]
  field_simp [(piSeq_pos hH hβ0 hK₀ (n + 1)).ne', (Real.rpow_pos_of_pos hn1_pos γ).ne',
    (Real.rpow_pos_of_pos hn1_pos β).ne', (Real.rpow_pos_of_pos hn1_pos (γ + β)).ne']
  rw [Real.rpow_add hn1_pos γ β]; ring

private lemma sum_Icc_rpow_mul_piSeq_succ_sub {H β : ℝ} {K₀ N m : ℕ} (hKN : K₀ ≤ N) (γ : ℝ) :
    (∑ k ∈ Finset.Icc K₀ (m + 1 + N), (k : ℝ) ^ γ * piSeq H β K₀ k) -
        ∑ k ∈ Finset.Icc K₀ (m + N), (k : ℝ) ^ γ * piSeq H β K₀ k =
      ((m + N + 1 : ℕ) : ℝ) ^ γ * piSeq H β K₀ (m + N + 1) := by
  have hIcc : Finset.Icc K₀ (m + 1 + N) = insert (m + N + 1) (Finset.Icc K₀ (m + N)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; ring

private lemma tendsto_rpow_mul_piSeq_atTop {H β : ℝ} (hH : 0 < H) (hβ0 : 0 < β) (hβ1 : β < 1)
    {K₀ : ℕ} (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) (γ : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (γ + β) * piSeq H β K₀ n) atTop atTop := by
  obtain ⟨C₁, _, hC₁_pos, _, hpi_exp⟩ := piSeq_rpow_bounds hH hβ0 hβ1 hK₀
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  refine tendsto_atTop_mono' _ ?_ ((_root_.tendsto_exp_mul_div_rpow_atTop (-(γ + β) / (1 - β))
    C₁ hC₁_pos).comp (tendsto_natCast_rpow_atTop h1β))
  filter_upwards [eventually_ge_atTop 1, hpi_exp] with n hn hbd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow_eq : ((n : ℝ) ^ (1 - β)) ^ (-(γ + β) / (1 - β)) = (n : ℝ) ^ (-(γ + β)) := by
    rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp [h1β.ne']
  dsimp only [Function.comp_apply]; rw [hrpow_eq, Real.rpow_neg hn_pos.le, div_inv_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hbd.1 (Real.rpow_nonneg hn_pos.le (γ + β))

private lemma stolz_cesaro_shift {S D : ℕ → ℝ} {N : ℕ} {L : ℝ}
    (hB_mono : StrictMono (fun m : ℕ ↦ D (m + N)))
    (hB_top : Tendsto (fun m : ℕ ↦ D (m + N)) atTop atTop)
    (hAB : Tendsto (fun m : ℕ ↦ (D (m + 1 + N) - D (m + N))⁻¹ • (S (m + 1 + N) - S (m + N)))
      atTop (𝓝 L)) : Tendsto (fun n : ℕ ↦ S n / D n) atTop (𝓝 L) := by
  rw [← tendsto_add_atTop_iff_nat N]
  exact (Filter.tendsto_stolz_cesaro_atTop (a := fun m ↦ S (m + N))
    hB_mono hB_top hAB).congr fun _ ↦ by simp only [smul_eq_mul, div_eq_inv_mul]

/-- Asymptotic limit $\lim_{n \to \infty} \frac{\sum_{k=K_0}^n k^\gamma \pi_k}{n^{\gamma + \beta}
\pi_n} = H^{-1}$ ($0 < \beta < 1$, $\gamma \in \mathbb{R}$). -/
theorem tendsto_sum_Icc_rpow_mul_piSeq_div {H β : ℝ} (hH : 0 < H) (hβ0 : 0 < β) (hβ1 : β < 1)
    {K₀ : ℕ} (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) (γ : ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc K₀ n, (k : ℝ) ^ γ * piSeq H β K₀ k) /
        ((n : ℝ) ^ (γ + β) * piSeq H β K₀ n)) atTop (𝓝 H⁻¹) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc K₀ n, (k : ℝ) ^ γ * piSeq H β K₀ k
  let D : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (γ + β) * piSeq H β K₀ n
  have hK₀_pos : 1 ≤ K₀ := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hH _).trans hK₀)
  have hterm_ratio : Tendsto (fun n : ℕ ↦ (D (n + 1) - D n) /
      (((n + 1 : ℕ) : ℝ) ^ γ * piSeq H β K₀ (n + 1))) atTop (𝓝 H) := by
    have hpow_diff : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (γ + β) - (n : ℝ) ^ (γ + β)) /
          ((n + 1 : ℕ) : ℝ) ^ γ) atTop (𝓝 0) :=
      ((isBigO_natCast_succ_sub_rpow (γ + β)).trans_isLittleO
        ((isLittleO_natCast_rpow_of_lt (by linarith : γ + β - 1 < γ)).trans_isBigO
          (isBigO_natCast_rpow_add 1 γ))).tendsto_div_nhds_zero
    have hratio : Tendsto (fun n : ℕ ↦
        H * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (γ + β)) atTop (𝓝 H) := by
      simpa only [mul_one] using
        (tendsto_rpow_ratio_one tendsto_natCast_div_succ (γ + β)).const_mul H
    simpa only [zero_add] using (hpow_diff.add hratio).congr' ((eventually_ge_atTop K₀).mono
      fun n hn ↦ (piSeq_mul_rpow_diff_div hH hβ0 hK₀ γ hn hK₀_pos).symm)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hterm_ratio.eventually (lt_mem_nhds (half_lt_self hH)))
  let N : ℕ := max K₀ N₁
  have hB_mono : StrictMono (fun m : ℕ ↦ D (m + N)) := strictMono_nat_of_lt_succ fun m ↦ by
    have hpos_ratio := (half_pos hH).trans
      (hN₁ (m + N) ((le_max_right K₀ N₁).trans (Nat.le_add_left N m)))
    have hden_pos : 0 < ((m + N + 1 : ℕ) : ℝ) ^ γ * piSeq H β K₀ (m + N + 1) :=
      mul_pos (natCast_rpow_pos (by omega) γ) (piSeq_pos hH hβ0 hK₀ (m + N + 1))
    rw [show m + 1 + N = m + N + 1 by omega]
    linarith [(div_pos_iff_of_pos_right hden_pos).mp hpos_ratio]
  have hAB_lim : Tendsto (fun m : ℕ ↦
      (D (m + 1 + N) - D (m + N))⁻¹ • (S (m + 1 + N) - S (m + N))) atTop (𝓝 H⁻¹) := by
    refine ((hterm_ratio.comp (tendsto_add_atTop_nat N)).inv₀ hH.ne').congr'
      (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [sum_Icc_rpow_mul_piSeq_succ_sub (le_max_left K₀ N₁) γ, show m + 1 + N = m + N + 1 by omega,
      smul_eq_mul, inv_div, div_eq_inv_mul, mul_comm]
  exact stolz_cesaro_shift (S := S) (D := D) hB_mono
    ((tendsto_rpow_mul_piSeq_atTop hH hβ0 hβ1 hK₀ γ).comp (tendsto_add_atTop_nat N)) hAB_lim

/-- Two-sided integrating-factor sum bounds for $0 < \beta < 1$ and $\gamma \in \mathbb{R}$. -/
theorem sum_Icc_rpow_mul_piSeq_bounds {H β : ℝ} (hH : 0 < H) (hβ0 : 0 < β) (hβ1 : β < 1)
    {K₀ : ℕ} (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) (γ : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ n : ℕ in atTop,
      C₁ * (n : ℝ) ^ (γ + β) * piSeq H β K₀ n ≤
          ∑ k ∈ Finset.Icc K₀ n, (k : ℝ) ^ γ * piSeq H β K₀ k ∧
        ∑ k ∈ Finset.Icc K₀ n, (k : ℝ) ^ γ * piSeq H β K₀ k ≤
          C₂ * (n : ℝ) ^ (γ + β) * piSeq H β K₀ n := by
  refine ⟨H⁻¹ / 2, 2 * H⁻¹, half_pos (inv_pos.mpr hH), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_sum_Icc_rpow_mul_piSeq_div hH hβ0 hβ1 hK₀ γ).eventually
      (Ioo_mem_nhds (by linarith [inv_pos.mpr hH] : H⁻¹ / 2 < H⁻¹)
        (by linarith [inv_pos.mpr hH] : H⁻¹ < 2 * H⁻¹))] with n hn hmem
  have hden_pos : 0 < (n : ℝ) ^ (γ + β) * piSeq H β K₀ n :=
    mul_pos (natCast_rpow_pos hn (γ + β)) (piSeq_pos hH hβ0 hK₀ n)
  exact ⟨by linarith [(le_div_iff₀ hden_pos).mp hmem.1.le],
    by linarith [(div_le_iff₀ hden_pos).mp hmem.2.le]⟩

/-- Summation-by-parts bound for `piSeq`: $\sum_{k = K_0 + 1}^n \pi_k (a_k - a_{k - 1}) \le
a_n \pi_n$ for $a_k \ge 0$. -/
theorem sum_Icc_piSeq_mul_sub_le {H β : ℝ} (hH : 0 < H) (hβ : 0 < β) {K₀ : ℕ}
    (hK₀ : H ^ (1 / β) < (K₀ : ℝ)) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    ∑ k ∈ Finset.Icc (K₀ + 1) n, piSeq H β K₀ k * (a k - a (k - 1)) ≤
      a n * piSeq H β K₀ n := by
  by_cases hn : n ≤ K₀
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
    exact mul_nonneg (ha n) (piSeq_pos hH hβ hK₀ n).le
  · have hsum_le : ∑ k ∈ Finset.Icc (K₀ + 1) n, piSeq H β K₀ k * (a k - a (k - 1)) ≤
        ∑ k ∈ Finset.Icc (K₀ + 1) n, (piSeq H β K₀ k * a k - piSeq H β K₀ (k - 1) * a (k - 1)) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hmul := mul_le_mul_of_nonneg_right (piSeq_monotone hH hβ hK₀ (Nat.sub_le k 1))
          (ha (k - 1)); linarith
    have htel : ∀ m ≥ K₀ + 1, ∑ k ∈ Finset.Icc (K₀ + 1) m,
        (piSeq H β K₀ k * a k - piSeq H β K₀ (k - 1) * a (k - 1)) =
        piSeq H β K₀ m * a m - piSeq H β K₀ K₀ * a K₀ := Nat.le_induction (by simp) fun m _ ih ↦ by
      have hIcc : Finset.Icc (K₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (K₀ + 1) m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; simp only [Nat.add_one_sub_one]; ring
    linarith [htel n (by omega), mul_nonneg (piSeq_pos hH hβ hK₀ K₀).le (ha K₀),
      show piSeq H β K₀ n * a n = a n * piSeq H β K₀ n from mul_comm _ _]

end ProductIntegratingFactor

end Papers.arxiv_2302_02115

end
