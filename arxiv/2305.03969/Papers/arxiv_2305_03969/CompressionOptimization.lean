module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Yang Li, Dongzhu Liu, Richeng
   Jin, Guangxu Zhu, Caijun Zhong, Tony Q. S. Quek, "Joint Compression and Deadline Optimization
   for Wireless Federated Learning", arXiv:2305.03969 (v2), https://arxiv.org/abs/2305.03969.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2305_03969.SystemModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Compression Ratio Optimization for Wireless Federated Learning

Formalization of the joint compression-deadline surrogate objective $\mathscr{P}_3$, the
per-device compression ratio subproblem $\mathscr{P}_4$, the Lambert-$W$ order isomorphism for
$h(x) = x 2^x$ on $[0, \infty)$, the closed-form optimal sparsity ratio (Proposition 2 and
Appendix D), comparative statics with respect to deadline and signal-to-noise ratio (Remark 3),
and concrete interior and boundary-saturated witnesses from Zhang, Li, Liu, Jin, Zhu, Zhong, and
Quek, *Joint Compression and Deadline Optimization for Wireless Federated Learning*
(`arXiv:2305.03969v2`, Sections 4.1, 4.2.1, and Appendix D).

## Main declarations

- `mulTwoPow`, `invMulTwoPow`, `mulTwoPowOrderIso`: the strictly increasing map $h(x) = x 2^x$
  on $[0, \infty)$, its exact inverse $h^{-1}(y) = W_0(y \ln 2) / \ln 2$ via `Real.lambertW`,
  cancellation identities, order equivalences, and bundled `OrderIso` on `Set.Ici 0`.
- `trainingStateCoeff`, `problemP3Obj`: current-round training state coefficient $B_t$ and the
  stationary-strategy per-round time-to-accuracy surrogate objective $\mathscr{P}_3$.
- `invMulExpTwoPow`, `optInvMulExpTwoPow`, `invMulExpTwoPow_opt_le`, `invMulExpTwoPow_opt_lt`,
  `optInvMulExpTwoPow_mono_c1_inv`, `optInvMulExpTwoPow_mono_c2_inv`: generic 1D rate-compression
  objective $r^{-1} \exp(c_1 (2^{c_2 r} - 1))$ and its unique global minimizer on $(0, 1]$.
- `problemP4Obj`, `problemP4LogObj`, `strictConvexOn_problemP4LogObj`,
  `deriv_problemP4LogObj_eq_zero_iff`: per-device compression-outage objective $1 / (r_m q_m)$
  and strict convexity plus stationary-point characterization of its logarithmic surrogate
  $g(r_m)$ on $(0, \infty)$.
- `optimalSparseRatio`, `optimalSparseRatio_mem_Ioc`, `prop2_optimal_sparse_ratio`,
  `prop2_optimal_sparse_ratio_unique`, `problemP3Obj_optimalSparseRatio_le`,
  `problemP3Obj_optimalSparseRatio_lt`: closed-form global minimizer $r_m^{(t)*}$ of Problem
  $\mathscr{P}_4$ on $(0, 1]$ and monotonic/strict descent of Problem $\mathscr{P}_3$.
- `optimalSparseRatio_mono_deadline`, `optimalSparseRatio_mono_snr`,
  `optimalSparseRatio_mono_task`, `remark3_optimalSparseRatio_mono`, `prop2_witness`: comparative
  statics in transmission deadline, task budget, and channel SNR, together with a concrete
  heterogeneous `FeelSystem` witness exhibiting both interior ($r^* = 1/2 < 1$) and
  boundary-saturated ($r^* = 1$) regimes under standard Lean axioms.

## Source correspondence

- `JCDO_formal_paper_final.tex` (`arXiv:2305.03969v2`):
  - Section 4.1 (Problem $\mathscr{P}_3$, lines 837--845): `trainingStateCoeff`, `problemP3Obj`,
    `problemP3Obj_optimalSparseRatio_le`, `problemP3Obj_optimalSparseRatio_lt`.
  - Section 4.2.1 (`\label{subsec: sparse coefficient optimization}` line 852,
    `\label{eq: comprehensive error minimization problem}` line 861,
    `\label{proposition: optimal solution of sparse coefficient}` lines 865--874,
    `\label{eq: optimal solution of sparse ratio}` line 867): `mulTwoPow`, `invMulTwoPow`,
    `mulTwoPowOrderIso`, `problemP4Obj`, `optimalSparseRatio`, `optimalSparseRatio_mem_Ioc`,
    `prop2_optimal_sparse_ratio`, `prop2_optimal_sparse_ratio_unique`.
  - Section 4.2.1 Remark 3 (lines 878--890): `optimalSparseRatio_mono_deadline`,
    `optimalSparseRatio_mono_snr`, `optimalSparseRatio_mono_task`,
    `remark3_optimalSparseRatio_mono`, `prop2_witness`.
  - Appendix D (`\label{subsecL proof of proposition 2}`, lines 1526--1539):
    `problemP4Obj_eq_invMulExpTwoPow`, `problemP4LogObj`, `log_problemP4Obj_eq`,
    `strictConvexOn_problemP4LogObj`, `deriv_problemP4LogObj_eq_zero_iff`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2305_03969
private lemma two_pos_real : (0 : ℝ) < 2 := by norm_num
private lemma one_lt_two_real : (1 : ℝ) < 2 := by norm_num
private lemma one_le_two_real : (1 : ℝ) ≤ 2 := by norm_num
private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two_real

private lemma neg_exp_neg_one_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : -Real.exp (-1) ≤ x :=
  le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) hx

/-! ### 1. Order Isomorphism $h(x) = x \cdot 2^x$ and Lambert-$W$ Inverse $h^{-1}$ -/

/-- The rate-scaling function `x ↦ x * (2 : ℝ) ^ x` on `ℝ`, strictly increasing on `[0, ∞)`. -/
def mulTwoPow (x : ℝ) : ℝ := x * (2 : ℝ) ^ x

/-- Definitional equality for `mulTwoPow`. -/
theorem mulTwoPow_def (x : ℝ) : mulTwoPow x = x * (2 : ℝ) ^ x := by rfl

/-- Value of `mulTwoPow` at `0`. -/
@[simp, grind =]
theorem mulTwoPow_zero : mulTwoPow 0 = 0 := by simp [mulTwoPow_def]

/-- Nonnegativity of `mulTwoPow` on `[0, ∞)`. -/
theorem mulTwoPow_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mulTwoPow x :=
  mul_nonneg hx (Real.rpow_nonneg zero_le_two x)

/-- Strict positivity of `mulTwoPow` on `(0, ∞)`. -/
theorem mulTwoPow_pos {x : ℝ} (hx : 0 < x) : 0 < mulTwoPow x :=
  mul_pos hx (Real.rpow_pos_of_pos two_pos_real x)

/-- Strict monotonicity of `mulTwoPow` on `[0, ∞)`. -/
theorem strictMonoOn_mulTwoPow : StrictMonoOn mulTwoPow (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [mulTwoPow_def, mulTwoPow_def]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos_real x
  have hpow_le : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
    Real.rpow_le_rpow_of_exponent_le one_le_two_real hxy.le
  calc x * (2 : ℝ) ^ x < y * (2 : ℝ) ^ x := mul_lt_mul_of_pos_right hxy hpow_pos
    _ ≤ y * (2 : ℝ) ^ y := mul_le_mul_of_nonneg_left hpow_le hy

/-- Inverse of `mulTwoPow` on `[0, ∞)`, expressed via the principal Lambert-$W$ branch as
`Real.lambertW (y * Real.log 2) / Real.log 2`. -/
def invMulTwoPow (y : ℝ) : ℝ := Real.lambertW (y * Real.log 2) / Real.log 2

/-- Definitional equality for `invMulTwoPow`. -/
theorem invMulTwoPow_def (y : ℝ) :
    invMulTwoPow y = Real.lambertW (y * Real.log 2) / Real.log 2 := by rfl

/-- Value of `invMulTwoPow` at `0`. -/
@[simp, grind =]
theorem invMulTwoPow_zero : invMulTwoPow 0 = 0 := by simp [invMulTwoPow_def]

/-- Nonnegativity of `invMulTwoPow` on `[0, ∞)`. -/
theorem invMulTwoPow_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ invMulTwoPow y :=
  div_nonneg (Real.lambertW_nonneg (mul_nonneg hy log_two_pos.le)) log_two_pos.le

/-- Strict positivity of `invMulTwoPow` on `(0, ∞)`. -/
theorem invMulTwoPow_pos {y : ℝ} (hy : 0 < y) : 0 < invMulTwoPow y :=
  div_pos (Real.lambertW_pos (mul_pos hy log_two_pos)) log_two_pos

/-- Strict monotonicity of `invMulTwoPow` on `[0, ∞)`. -/
theorem strictMonoOn_invMulTwoPow : StrictMonoOn invMulTwoPow (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [invMulTwoPow_def, invMulTwoPow_def]
  have hxlog : -Real.exp (-1) ≤ x * Real.log 2 :=
    neg_exp_neg_one_le_of_nonneg (mul_nonneg hx log_two_pos.le)
  have hylog : -Real.exp (-1) ≤ y * Real.log 2 :=
    neg_exp_neg_one_le_of_nonneg (mul_nonneg hy log_two_pos.le)
  exact div_lt_div_of_pos_right
    (Real.lambertW_strictMonoOn hxlog hylog (mul_lt_mul_of_pos_right hxy log_two_pos)) log_two_pos

/-- Right-inverse cancellation `mulTwoPow (invMulTwoPow y) = y` for `0 ≤ y`. -/
theorem mulTwoPow_invMulTwoPow {y : ℝ} (hy : 0 ≤ y) : mulTwoPow (invMulTwoPow y) = y := by
  have hylog : -Real.exp (-1) ≤ y * Real.log 2 :=
    neg_exp_neg_one_le_of_nonneg (mul_nonneg hy log_two_pos.le)
  set w : ℝ := Real.lambertW (y * Real.log 2)
  have hw : w * Real.exp w = y * Real.log 2 := Real.lambertW_mul_exp hylog
  rw [mulTwoPow_def, invMulTwoPow_def, Real.rpow_def_of_pos two_pos_real,
    mul_div_cancel₀ w log_two_pos.ne', div_mul_eq_mul_div, hw,
    mul_div_cancel_right₀ y log_two_pos.ne']

/-- Left-inverse cancellation `invMulTwoPow (mulTwoPow x) = x` for `0 ≤ x`. -/
theorem invMulTwoPow_mulTwoPow {x : ℝ} (hx : 0 ≤ x) : invMulTwoPow (mulTwoPow x) = x := by
  have hxlog : -1 ≤ x * Real.log 2 := by linarith [mul_nonneg hx log_two_pos.le]
  rw [invMulTwoPow_def, mulTwoPow_def, Real.rpow_def_of_pos two_pos_real,
    show Real.log 2 * x = x * Real.log 2 from mul_comm _ _,
    show x * Real.exp (x * Real.log 2) * Real.log 2 =
      (x * Real.log 2) * Real.exp (x * Real.log 2) by ring,
    Real.lambertW_mul_exp_self hxlog, mul_div_cancel_right₀ x log_two_pos.ne']

/-- Order equivalence `mulTwoPow x < y ↔ x < invMulTwoPow y` on `[0, ∞)`. -/
theorem mulTwoPow_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mulTwoPow x < y ↔ x < invMulTwoPow y := by
  conv_lhs => rw [← mulTwoPow_invMulTwoPow hy]
  exact strictMonoOn_mulTwoPow.lt_iff_lt hx (invMulTwoPow_nonneg hy)

/-- Order equivalence `y < mulTwoPow x ↔ invMulTwoPow y < x` on `[0, ∞)`. -/
theorem lt_mulTwoPow_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y < mulTwoPow x ↔ invMulTwoPow y < x := by
  conv_lhs => rw [← mulTwoPow_invMulTwoPow hy]
  exact strictMonoOn_mulTwoPow.lt_iff_lt (invMulTwoPow_nonneg hy) hx

/-- Order isomorphism of `[0, ∞)` with itself given by `mulTwoPow` and `invMulTwoPow`. -/
def mulTwoPowOrderIso : Set.Ici (0 : ℝ) ≃o Set.Ici (0 : ℝ) where
  toFun x := ⟨mulTwoPow x.1, mulTwoPow_nonneg x.2⟩
  invFun y := ⟨invMulTwoPow y.1, invMulTwoPow_nonneg y.2⟩
  left_inv x := Subtype.ext (invMulTwoPow_mulTwoPow x.2)
  right_inv y := Subtype.ext (mulTwoPow_invMulTwoPow y.2)
  map_rel_iff' {x y} := strictMonoOn_mulTwoPow.le_iff_le x.2 y.2

/-- Coerced forward action of `mulTwoPowOrderIso`. -/
@[simp]
theorem mulTwoPowOrderIso_apply (x : Set.Ici (0 : ℝ)) :
    (mulTwoPowOrderIso x : ℝ) = mulTwoPow x.1 := by rfl

/-- Coerced inverse action of `mulTwoPowOrderIso`. -/
@[simp]
theorem mulTwoPowOrderIso_symm_apply (y : Set.Ici (0 : ℝ)) :
    (mulTwoPowOrderIso.symm y : ℝ) = invMulTwoPow y.1 := by rfl

/-! ### 2. Problem $\mathscr{P}_3$ Objective & Training State Coefficient $B_t$ -/

/-- Current-round global model training state coefficient `B_t` weighting the loss suboptimality
gap `lossGap = L(w^{(t)}) - L(w^*)`, target accuracy `ε`, and SGD mini-batch variance `σ^2`. -/
def trainingStateCoeff (sys : FeelSystem) (t : ℕ) (ν χ μ ℓ ε σ G lossGap : ℝ) : ℝ :=
  ((t : ℝ) + ν) * (3 * μ * χ - 2) / (μ * χ ^ 2 * G) * (lossGap - (μ / ℓ) * ε) +
    ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (σ ^ 2 / G)

/-- Definitional equality for `trainingStateCoeff`. -/
theorem trainingStateCoeff_def (sys : FeelSystem) (t : ℕ) (ν χ μ ℓ ε σ G lossGap : ℝ) :
    trainingStateCoeff sys t ν χ μ ℓ ε σ G lossGap =
      ((t : ℝ) + ν) * (3 * μ * χ - 2) / (μ * χ ^ 2 * G) * (lossGap - (μ / ℓ) * ε) +
        ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (σ ^ 2 / G) := by rfl

/-- Joint compression-ratio and deadline optimization surrogate objective
`T_D * (B_t + ∑ m, (d_m / d)^2 * (α_m / (r_m * q_m(r_m, T_D)) - 1))`. -/
def problemP3Obj (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ) (r : Fin sys.M → ℝ)
    (T_D : ℝ) : ℝ :=
  T_D * (B_t + ∑ m : Fin sys.M,
    (deviceWeight sys.d m) ^ 2 * (α m / (r m * llnSuccessProb sys m (r m) T_D) - 1))

/-- Definitional equality for `problemP3Obj`. -/
theorem problemP3Obj_def (sys : FeelSystem) (B_t : ℝ) (α : Fin sys.M → ℝ) (r : Fin sys.M → ℝ)
    (T_D : ℝ) :
    problemP3Obj sys B_t α r T_D =
      T_D * (B_t + ∑ m : Fin sys.M,
        (deviceWeight sys.d m) ^ 2 * (α m / (r m * llnSuccessProb sys m (r m) T_D) - 1)) := by rfl

/-- Evaluation of `problemP3Obj` at zero deadline `T_D = 0`. -/
@[simp]
theorem problemP3Obj_zero (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ) :
    problemP3Obj sys B_t α r 0 = 0 := by simp [problemP3Obj_def]

/-! ### 3. Generic 1D Rate-Compression Minimization on `(0, 1]` -/

/-- Generic 1D rate-compression tradeoff function `r ↦ r⁻¹ * exp (c₁ * (2 ^ (c₂ * r) - 1))`. -/
def invMulExpTwoPow (c₁ c₂ r : ℝ) : ℝ := r⁻¹ * Real.exp (c₁ * ((2 : ℝ) ^ (c₂ * r) - 1))

/-- Definitional equality for `invMulExpTwoPow`. -/
theorem invMulExpTwoPow_def (c₁ c₂ r : ℝ) :
    invMulExpTwoPow c₁ c₂ r = r⁻¹ * Real.exp (c₁ * ((2 : ℝ) ^ (c₂ * r) - 1)) := by rfl

/-- Closed-form global minimizer `min (c₂⁻¹ * invMulTwoPow (c₁ * Real.log 2)⁻¹) 1` of
`invMulExpTwoPow c₁ c₂` on `(0, 1]`. -/
def optInvMulExpTwoPow (c₁ c₂ : ℝ) : ℝ := min (c₂⁻¹ * invMulTwoPow (c₁ * Real.log 2)⁻¹) 1

/-- Definitional equality for `optInvMulExpTwoPow`. -/
theorem optInvMulExpTwoPow_def (c₁ c₂ : ℝ) :
    optInvMulExpTwoPow c₁ c₂ = min (c₂⁻¹ * invMulTwoPow (c₁ * Real.log 2)⁻¹) 1 := by rfl

/-- Strict positivity of `optInvMulExpTwoPow c₁ c₂` when `0 < c₁` and `0 < c₂`. -/
theorem optInvMulExpTwoPow_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < optInvMulExpTwoPow c₁ c₂ := by
  rw [optInvMulExpTwoPow_def]
  exact lt_min (mul_pos (inv_pos.mpr hc₂)
    (invMulTwoPow_pos (inv_pos.mpr (mul_pos hc₁ log_two_pos)))) zero_lt_one

/-- Unit upper bound `optInvMulExpTwoPow c₁ c₂ ≤ 1`. -/
theorem optInvMulExpTwoPow_le_one (c₁ c₂ : ℝ) : optInvMulExpTwoPow c₁ c₂ ≤ 1 := min_le_right _ _

/-- Membership of `optInvMulExpTwoPow c₁ c₂` in `Set.Ioc 0 1` for `0 < c₁` and `0 < c₂`. -/
theorem optInvMulExpTwoPow_mem_Ioc {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    optInvMulExpTwoPow c₁ c₂ ∈ Set.Ioc 0 1 :=
  ⟨optInvMulExpTwoPow_pos hc₁ hc₂, optInvMulExpTwoPow_le_one c₁ c₂⟩

private lemma hasDerivAt_two_pow_linear (c₂ r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (c₂ * t))
      ((2 : ℝ) ^ (c₂ * r) * (Real.log 2 * c₂)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log 2 * (c₂ * t)))
      (Real.exp (Real.log 2 * (c₂ * r)) * (Real.log 2 * (c₂ * 1))) r :=
    (((hasDerivAt_id r).const_mul c₂).const_mul (Real.log 2)).exp
  convert h1 using 1
  · ext t; exact Real.rpow_def_of_pos two_pos_real (c₂ * t)
  · rw [← Real.rpow_def_of_pos two_pos_real (c₂ * r)]; ring

/-- First derivative of `invMulExpTwoPow c₁ c₂` at any `r ≠ 0`. -/
theorem hasDerivAt_invMulExpTwoPow (c₁ c₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (invMulExpTwoPow c₁ c₂)
      (Real.exp (c₁ * ((2 : ℝ) ^ (c₂ * r) - 1)) *
        (c₁ * Real.log 2 * mulTwoPow (c₂ * r) - 1) / r ^ 2) r := by
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (c₁ * ((2 : ℝ) ^ (c₂ * t) - 1)))
      (Real.exp (c₁ * ((2 : ℝ) ^ (c₂ * r) - 1)) *
        (c₁ * ((2 : ℝ) ^ (c₂ * r) * (Real.log 2 * c₂)))) r :=
    (((hasDerivAt_two_pow_linear c₂ r).sub_const 1).const_mul c₁).exp
  convert hinv.mul hexp using 1
  · ext t; simp [invMulExpTwoPow_def]
  · rw [mulTwoPow_def]; field_simp [hr]; ring

/-- Strict uniqueness of the global minimizer `optInvMulExpTwoPow c₁ c₂` on `Set.Ioc 0 1` for
`0 < c₁` and `0 < c₂`. -/
theorem invMulExpTwoPow_opt_lt {c₁ c₂ r : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hr : r ∈ Set.Ioc 0 1) (hne : r ≠ optInvMulExpTwoPow c₁ c₂) :
    invMulExpTwoPow c₁ c₂ (optInvMulExpTwoPow c₁ c₂) < invMulExpTwoPow c₁ c₂ r := by
  set r₀ : ℝ := c₂⁻¹ * invMulTwoPow (c₁ * Real.log 2)⁻¹
  have hc1log : 0 < c₁ * Real.log 2 := mul_pos hc₁ log_two_pos
  have hr₀_pos : 0 < r₀ := mul_pos (inv_pos.mpr hc₂) (invMulTwoPow_pos (inv_pos.mpr hc1log))
  have hcont : ContinuousOn (invMulExpTwoPow c₁ c₂) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_invMulExpTwoPow c₁ c₂ (ne_of_gt ht)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (invMulExpTwoPow c₁ c₂) (Set.Ioc 0 r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₀)
      (hcont.mono fun _ ht ↦ ht.1) fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_invMulExpTwoPow c₁ c₂ ht.1.ne').deriv]
    have hmul_lt : mulTwoPow (c₂ * t) < (c₁ * Real.log 2)⁻¹ := by
      rw [mulTwoPow_lt_iff (mul_pos hc₂ ht.1).le (inv_pos.mpr hc1log).le]
      calc c₂ * t < c₂ * r₀ := mul_lt_mul_of_pos_left ht.2 hc₂
        _ = invMulTwoPow (c₁ * Real.log 2)⁻¹ := by simp only [r₀]; field_simp [hc₂.ne']
    have hnum_neg : c₁ * Real.log 2 * mulTwoPow (c₂ * t) - 1 < 0 := by
      have h1 := mul_lt_mul_of_pos_left hmul_lt hc1log
      rw [mul_inv_cancel₀ hc1log.ne'] at h1; linarith
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (Real.exp_pos _) hnum_neg) (sq_pos_of_pos ht.1)
  have hmono : StrictMonoOn (invMulExpTwoPow c₁ c₂) (Set.Ici r₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici r₀)
      (hcont.mono fun _ ht ↦ hr₀_pos.trans_le ht) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := hr₀_pos.trans ht
    rw [(hasDerivAt_invMulExpTwoPow c₁ c₂ ht_pos.ne').deriv]
    have hmul_gt : (c₁ * Real.log 2)⁻¹ < mulTwoPow (c₂ * t) := by
      rw [lt_mulTwoPow_iff (mul_pos hc₂ ht_pos).le (inv_pos.mpr hc1log).le]
      calc invMulTwoPow (c₁ * Real.log 2)⁻¹ = c₂ * r₀ := by simp only [r₀]; field_simp [hc₂.ne']
        _ < c₂ * t := mul_lt_mul_of_pos_left ht hc₂
    have hnum_pos : 0 < c₁ * Real.log 2 * mulTwoPow (c₂ * t) - 1 := by
      have h1 := mul_lt_mul_of_pos_left hmul_gt hc1log
      rw [mul_inv_cancel₀ hc1log.ne'] at h1; linarith
    exact div_pos (mul_pos (Real.exp_pos _) hnum_pos) (sq_pos_of_pos ht_pos)
  change invMulExpTwoPow c₁ c₂ (min r₀ 1) < invMulExpTwoPow c₁ c₂ r
  change r ≠ min r₀ 1 at hne
  rcases le_total r₀ 1 with hr₀_le | h1_le
  · have hmin : min r₀ 1 = r₀ := min_eq_left hr₀_le
    rw [hmin] at hne ⊢
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hr.1, hlt.le⟩ ⟨hr₀_pos, le_rfl⟩ hlt
    · exact hmono self_mem_Ici hgt.le hgt
  · have hmin : min r₀ 1 = 1 := min_eq_right h1_le
    rw [hmin] at hne ⊢
    have hr_lt_one : r < 1 := lt_of_le_of_ne hr.2 hne
    exact hanti ⟨hr.1, hr.2.trans h1_le⟩ ⟨zero_lt_one, h1_le⟩ hr_lt_one

/-- Global optimality of `optInvMulExpTwoPow c₁ c₂` on `Set.Ioc 0 1` for `0 < c₁` and `0 < c₂`. -/
theorem invMulExpTwoPow_opt_le {c₁ c₂ r : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hr : r ∈ Set.Ioc 0 1) :
    invMulExpTwoPow c₁ c₂ (optInvMulExpTwoPow c₁ c₂) ≤ invMulExpTwoPow c₁ c₂ r := by
  by_cases h : r = optInvMulExpTwoPow c₁ c₂
  · rw [h]
  · exact (invMulExpTwoPow_opt_lt hc₁ hc₂ hr h).le

/-- Antitonicity of `optInvMulExpTwoPow` in `c₁` on `(0, ∞)`. -/
theorem optInvMulExpTwoPow_anti_c1 {c₁ c₁' c₂ : ℝ} (hc₁ : 0 < c₁) (h : c₁ ≤ c₁') (hc₂ : 0 < c₂) :
    optInvMulExpTwoPow c₁' c₂ ≤ optInvMulExpTwoPow c₁ c₂ := by
  rw [optInvMulExpTwoPow_def, optInvMulExpTwoPow_def]
  have hinv_le : (c₁' * Real.log 2)⁻¹ ≤ (c₁ * Real.log 2)⁻¹ :=
    inv_anti₀ (mul_pos hc₁ log_two_pos) (mul_le_mul_of_nonneg_right h log_two_pos.le)
  have hW_le : invMulTwoPow (c₁' * Real.log 2)⁻¹ ≤ invMulTwoPow (c₁ * Real.log 2)⁻¹ :=
    strictMonoOn_invMulTwoPow.monotoneOn
      (inv_pos.mpr (mul_pos (hc₁.trans_le h) log_two_pos)).le
      (inv_pos.mpr (mul_pos hc₁ log_two_pos)).le hinv_le
  exact min_le_min_right 1 (mul_le_mul_of_nonneg_left hW_le (inv_pos.mpr hc₂).le)

/-- Antitonicity of `optInvMulExpTwoPow` in `c₂` on `(0, ∞)`. -/
theorem optInvMulExpTwoPow_anti_c2 {c₁ c₂ c₂' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h : c₂ ≤ c₂') :
    optInvMulExpTwoPow c₁ c₂' ≤ optInvMulExpTwoPow c₁ c₂ := by
  rw [optInvMulExpTwoPow_def, optInvMulExpTwoPow_def]
  exact min_le_min_right 1 (mul_le_mul_of_nonneg_right (inv_anti₀ hc₂ h)
    (invMulTwoPow_nonneg (inv_pos.mpr (mul_pos hc₁ log_two_pos)).le))

/-- Monotonicity of `optInvMulExpTwoPow` in the inverse parameter `c₁⁻¹` on `(0, ∞)`. -/
theorem optInvMulExpTwoPow_mono_c1_inv {u v c₂ : ℝ} (hu : 0 < u) (h : u ≤ v) (hc₂ : 0 < c₂) :
    optInvMulExpTwoPow u⁻¹ c₂ ≤ optInvMulExpTwoPow v⁻¹ c₂ :=
  optInvMulExpTwoPow_anti_c1 (inv_pos.mpr (hu.trans_le h)) (inv_anti₀ hu h) hc₂

/-- Monotonicity of `optInvMulExpTwoPow` in the inverse parameter `c₂⁻¹` on `(0, ∞)`. -/
theorem optInvMulExpTwoPow_mono_c2_inv {c₁ u v : ℝ} (hc₁ : 0 < c₁) (hu : 0 < u) (h : u ≤ v) :
    optInvMulExpTwoPow c₁ u⁻¹ ≤ optInvMulExpTwoPow c₁ v⁻¹ :=
  optInvMulExpTwoPow_anti_c2 hc₁ (inv_pos.mpr (hu.trans_le h)) (inv_anti₀ hu h)

/-! ### 4. Subproblem $\mathscr{P}_4$, Logarithmic Convex Surrogate, & Proposition 2 -/

/-- Per-device compression-outage tradeoff objective `1 / (r * llnSuccessProb sys m r T_D)`. -/
def problemP4Obj (sys : FeelSystem) (m : Fin sys.M) (T_D r : ℝ) : ℝ :=
  1 / (r * llnSuccessProb sys m r T_D)

/-- Definitional equality for `problemP4Obj`. -/
theorem problemP4Obj_def (sys : FeelSystem) (m : Fin sys.M) (T_D r : ℝ) :
    problemP4Obj sys m T_D r = 1 / (r * llnSuccessProb sys m r T_D) := by rfl

/-- Strict positivity of `problemP4Obj sys m T_D r` for `0 < r`. -/
theorem problemP4Obj_pos (sys : FeelSystem) (m : Fin sys.M) (T_D : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < problemP4Obj sys m T_D r := by
  rw [problemP4Obj_def]; exact div_pos one_pos (mul_pos hr (llnSuccessProb_pos sys m r T_D))

/-- Representation of `problemP4Obj` via `invMulExpTwoPow`. -/
theorem problemP4Obj_eq_invMulExpTwoPow (sys : FeelSystem) (m : Fin sys.M) (T_D r : ℝ) :
    problemP4Obj sys m T_D r =
      invMulExpTwoPow (sys.B * sys.N₀ / (sys.P m * sys.σSq m))
        ((sys.b * (sys.S : ℝ)) / (sys.B * (T_D - compTime sys m))) r := by
  rw [problemP4Obj_def, llnSuccessProb_def, invMulExpTwoPow_def, one_div, mul_inv]; congr 1
  have hexp_arg : -(sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
      ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r) / (sys.B * (T_D - compTime sys m))) - 1) =
      -(sys.B * sys.N₀ / (sys.P m * sys.σSq m) *
        ((2 : ℝ) ^ (((sys.b * (sys.S : ℝ)) / (sys.B * (T_D - compTime sys m))) * r) - 1)) := by
    rw [div_mul_eq_mul_div (sys.b * (sys.S : ℝ)), neg_mul]
  rw [hexp_arg, Real.exp_neg, inv_inv]

/-- Decomposition of `problemP3Obj` in terms of the per-device objectives `problemP4Obj`. -/
theorem problemP3Obj_eq_sum_problemP4Obj (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ)
    (T_D : ℝ) :
    problemP3Obj sys B_t α r T_D =
      T_D * (B_t + ∑ m : Fin sys.M,
        (deviceWeight sys.d m) ^ 2 * (α m * problemP4Obj sys m T_D (r m) - 1)) := by
  rw [problemP3Obj_def]; congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [problemP4Obj_def, mul_one_div]

/-- Logarithmic surrogate objective
`(B * N₀ / (P_m * σ_m^2)) * (2 ^ ((b * S * r) / (B * (T_D - compTime sys m))) - 1) - log r`
for the single-device compression ratio optimization subproblem on `(0, ∞)`. -/
def problemP4LogObj (sys : FeelSystem) (m : Fin sys.M) (T_D r : ℝ) : ℝ :=
  (sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
    ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r) / (sys.B * (T_D - compTime sys m))) - 1) - Real.log r

/-- Definitional equality for `problemP4LogObj`. -/
theorem problemP4LogObj_def (sys : FeelSystem) (m : Fin sys.M) (T_D r : ℝ) :
    problemP4LogObj sys m T_D r =
      (sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
        ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r) / (sys.B * (T_D - compTime sys m))) - 1) -
        Real.log r := by rfl

/-- Exact logarithmic relation `Real.exp (problemP4LogObj sys m T_D r) = problemP4Obj sys m T_D r`
for `0 < r`. -/
theorem exp_problemP4LogObj_eq (sys : FeelSystem) (m : Fin sys.M) (T_D : ℝ) {r : ℝ}
    (hr : 0 < r) :
    Real.exp (problemP4LogObj sys m T_D r) = problemP4Obj sys m T_D r := by
  rw [problemP4LogObj_def, problemP4Obj_eq_invMulExpTwoPow, invMulExpTwoPow_def,
    Real.exp_sub, Real.exp_log hr, div_mul_eq_mul_div (sys.b * (sys.S : ℝ)), inv_mul_eq_div]

/-- Exact logarithmic relation `Real.log (problemP4Obj sys m T_D r) = problemP4LogObj sys m T_D r`
for `0 < r`. -/
theorem log_problemP4Obj_eq (sys : FeelSystem) (m : Fin sys.M) (T_D : ℝ) {r : ℝ} (hr : 0 < r) :
    Real.log (problemP4Obj sys m T_D r) = problemP4LogObj sys m T_D r := by
  rw [← exp_problemP4LogObj_eq sys m T_D hr, Real.log_exp]

private lemma hasDerivAt_two_pow_sub_log (c₁ c₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c₁ * ((2 : ℝ) ^ (c₂ * t) - 1) - Real.log t)
      (c₁ * ((2 : ℝ) ^ (c₂ * r) * (Real.log 2 * c₂)) - r⁻¹) r :=
  (((hasDerivAt_two_pow_linear c₂ r).sub_const 1).const_mul c₁).sub (Real.hasDerivAt_log hr)

private lemma strictConvexOn_two_pow_sub_log {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    StrictConvexOn ℝ (Set.Ioi 0)
      (fun t : ℝ ↦ c₁ * ((2 : ℝ) ^ (c₂ * t) - 1) - Real.log t) := by
  set g : ℝ → ℝ := fun t ↦ c₁ * ((2 : ℝ) ^ (c₂ * t) - 1) - Real.log t
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    (fun r hr ↦ (hasDerivAt_two_pow_sub_log c₁ c₂ (ne_of_gt hr)).continuousAt.continuousWithinAt)
    fun r hr ↦ ?_
  rw [interior_Ioi] at hr
  have hev : deriv g =ᶠ[𝓝 r]
      fun t : ℝ ↦ c₁ * ((2 : ℝ) ^ (c₂ * t) * (Real.log 2 * c₂)) - t⁻¹ := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (hasDerivAt_two_pow_sub_log c₁ c₂ (ne_of_gt ht)).deriv
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ c₁ * ((2 : ℝ) ^ (c₂ * t) * (Real.log 2 * c₂)) - t⁻¹)
      (c₁ * (((2 : ℝ) ^ (c₂ * r) * (Real.log 2 * c₂)) * (Real.log 2 * c₂)) - (-(r ^ 2)⁻¹)) r :=
    (((hasDerivAt_two_pow_linear c₂ r).mul_const (Real.log 2 * c₂)).const_mul c₁).sub
      (hasDerivAt_inv hr.ne')
  change 0 < deriv (deriv g) r
  rw [(hd2.congr_of_eventuallyEq hev).deriv]
  have hterm1 : 0 < c₁ * (((2 : ℝ) ^ (c₂ * r) * (Real.log 2 * c₂)) * (Real.log 2 * c₂)) :=
    mul_pos hc₁ (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos_real _)
      (mul_pos log_two_pos hc₂)) (mul_pos log_two_pos hc₂))
  linarith [inv_pos.mpr (sq_pos_of_pos hr)]

/-- Strict convexity of `problemP4LogObj sys m T_D` on `(0, ∞)` when `compTime sys m < T_D`. -/
theorem strictConvexOn_problemP4LogObj (sys : FeelSystem) (m : Fin sys.M) {T_D : ℝ}
    (hTD : compTime sys m < T_D) :
    StrictConvexOn ℝ (Set.Ioi 0) (problemP4LogObj sys m T_D) := by
  have hc₁ : 0 < sys.B * sys.N₀ / (sys.P m * sys.σSq m) :=
    div_pos (mul_pos sys.hB sys.hN₀) (mul_pos (sys.hP m) (sys.hσSq m))
  have hc₂ : 0 < (sys.b * (sys.S : ℝ)) / (sys.B * (T_D - compTime sys m)) :=
    div_pos (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)) (mul_pos sys.hB (sub_pos.mpr hTD))
  have heq : problemP4LogObj sys m T_D = fun r ↦
      (sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
        ((2 : ℝ) ^ (((sys.b * (sys.S : ℝ)) / (sys.B * (T_D - compTime sys m))) * r) - 1) -
        Real.log r := by
    ext r; rw [problemP4LogObj_def, div_mul_eq_mul_div (sys.b * (sys.S : ℝ))]
  rw [heq]; exact strictConvexOn_two_pow_sub_log hc₁ hc₂

/-- Convexity of `problemP4LogObj sys m T_D` on `(0, ∞)` when `compTime sys m < T_D`. -/
theorem convexOn_problemP4LogObj (sys : FeelSystem) (m : Fin sys.M) {T_D : ℝ}
    (hTD : compTime sys m < T_D) :
    ConvexOn ℝ (Set.Ioi 0) (problemP4LogObj sys m T_D) :=
  (strictConvexOn_problemP4LogObj sys m hTD).convexOn

/-- Unique unconstrained stationary point characterization for `problemP4LogObj` on `(0, ∞)`. -/
theorem deriv_problemP4LogObj_eq_zero_iff (sys : FeelSystem) (m : Fin sys.M) {T_D r : ℝ}
    (hTD : compTime sys m < T_D) (hr : 0 < r) :
    deriv (problemP4LogObj sys m T_D) r = 0 ↔
      r = (sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))) *
        invMulTwoPow (sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)) := by
  set c₁ : ℝ := sys.B * sys.N₀ / (sys.P m * sys.σSq m)
  set c₂ : ℝ := (sys.b * (sys.S : ℝ)) / (sys.B * (T_D - compTime sys m))
  have hc₁ : 0 < c₁ := div_pos (mul_pos sys.hB sys.hN₀) (mul_pos (sys.hP m) (sys.hσSq m))
  have hc₂ : 0 < c₂ :=
    div_pos (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)) (mul_pos sys.hB (sub_pos.mpr hTD))
  have hc1log : 0 < c₁ * Real.log 2 := mul_pos hc₁ log_two_pos
  have heq : problemP4LogObj sys m T_D =
      fun t ↦ c₁ * ((2 : ℝ) ^ (c₂ * t) - 1) - Real.log t := by
    ext t
    rw [problemP4LogObj_def, ← div_mul_eq_mul_div (sys.b * (sys.S : ℝ))]
  rw [heq, (hasDerivAt_two_pow_sub_log c₁ c₂ hr.ne').deriv, sub_eq_zero]
  have hmul_eq : c₁ * ((2 : ℝ) ^ (c₂ * r) * (Real.log 2 * c₂)) = r⁻¹ ↔
      c₁ * Real.log 2 * mulTwoPow (c₂ * r) = 1 := by
    rw [mulTwoPow_def]
    constructor <;> intro h <;> field_simp [hr.ne'] at h ⊢ <;> linarith
  have harg_eq : (c₁ * Real.log 2)⁻¹ =
      sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2) := by
    simp only [c₁]
    field_simp [sys.hB.ne', sys.hN₀.ne', (sys.hP m).ne', (sys.hσSq m).ne', log_two_pos.ne']
  have hc2_inv : c₂⁻¹ = sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ)) := by
    simp only [c₂, inv_div]
  rw [hmul_eq, ← hc2_inv, ← harg_eq]
  constructor
  · intro h
    have hinv := congrArg invMulTwoPow (eq_inv_of_mul_eq_one_right h)
    rw [invMulTwoPow_mulTwoPow (mul_pos hc₂ hr).le] at hinv
    calc r = c₂⁻¹ * (c₂ * r) := by field_simp [hc₂.ne']
      _ = c₂⁻¹ * invMulTwoPow (c₁ * Real.log 2)⁻¹ := by rw [hinv]
  · rintro rfl
    rw [mul_inv_cancel_left₀ hc₂.ne', mulTwoPow_invMulTwoPow (inv_pos.mpr hc1log).le,
      mul_inv_cancel₀ hc1log.ne']

/-- Closed-form optimal sparse compression ratio
`min ((B * (T_D - compTime sys m) / (b * S)) * invMulTwoPow (P_m * σ_m^2 / (B * N₀ * log 2))) 1`
for device `m` at deadline `T_D`. -/
def optimalSparseRatio (sys : FeelSystem) (m : Fin sys.M) (T_D : ℝ) : ℝ :=
  min ((sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))) *
    invMulTwoPow (sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2))) 1

/-- Definitional equality for `optimalSparseRatio`. -/
theorem optimalSparseRatio_def (sys : FeelSystem) (m : Fin sys.M) (T_D : ℝ) :
    optimalSparseRatio sys m T_D =
      min ((sys.B * (T_D - compTime sys m) / (sys.b * (sys.S : ℝ))) *
        invMulTwoPow (sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2))) 1 := by rfl

/-- Identification of `optimalSparseRatio` with `optInvMulExpTwoPow`. -/
theorem optimalSparseRatio_eq_optInvMulExpTwoPow (sys : FeelSystem) (m : Fin sys.M) (T_D : ℝ) :
    optimalSparseRatio sys m T_D =
      optInvMulExpTwoPow (sys.B * sys.N₀ / (sys.P m * sys.σSq m))
        ((sys.b * (sys.S : ℝ)) / (sys.B * (T_D - compTime sys m))) := by
  rw [optimalSparseRatio_def, optInvMulExpTwoPow_def, inv_div]
  have harg : (sys.B * sys.N₀ / (sys.P m * sys.σSq m) * Real.log 2)⁻¹ =
      sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2) := by
    field_simp [sys.hB.ne', sys.hN₀.ne', (sys.hP m).ne', (sys.hσSq m).ne', log_two_pos.ne']
  rw [harg]

/-- Strict positivity of `optimalSparseRatio sys m T_D` for `compTime sys m < T_D`. -/
theorem optimalSparseRatio_pos (sys : FeelSystem) (m : Fin sys.M) {T_D : ℝ}
    (hTD : compTime sys m < T_D) : 0 < optimalSparseRatio sys m T_D := by
  rw [optimalSparseRatio_eq_optInvMulExpTwoPow]
  exact optInvMulExpTwoPow_pos
    (div_pos (mul_pos sys.hB sys.hN₀) (mul_pos (sys.hP m) (sys.hσSq m)))
    (div_pos (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)) (mul_pos sys.hB (sub_pos.mpr hTD)))

/-- Unit upper bound `optimalSparseRatio sys m T_D ≤ 1`. -/
theorem optimalSparseRatio_le_one (sys : FeelSystem) (m : Fin sys.M) (T_D : ℝ) :
    optimalSparseRatio sys m T_D ≤ 1 :=
  min_le_right _ _

/-- Feasibility `optimalSparseRatio sys m T_D ∈ Set.Ioc 0 1` whenever `compTime sys m < T_D`. -/
theorem optimalSparseRatio_mem_Ioc (sys : FeelSystem) (m : Fin sys.M) {T_D : ℝ}
    (hTD : compTime sys m < T_D) :
    optimalSparseRatio sys m T_D ∈ Set.Ioc 0 1 :=
  ⟨optimalSparseRatio_pos sys m hTD, optimalSparseRatio_le_one sys m T_D⟩

/-- Global optimality of `optimalSparseRatio sys m T_D` for `problemP4Obj sys m T_D` over
`Set.Ioc 0 1` whenever `compTime sys m < T_D`. -/
theorem prop2_optimal_sparse_ratio (sys : FeelSystem) (m : Fin sys.M) {T_D r : ℝ}
    (hTD : compTime sys m < T_D) (hr : r ∈ Set.Ioc 0 1) :
    problemP4Obj sys m T_D (optimalSparseRatio sys m T_D) ≤ problemP4Obj sys m T_D r := by
  rw [problemP4Obj_eq_invMulExpTwoPow, problemP4Obj_eq_invMulExpTwoPow,
    optimalSparseRatio_eq_optInvMulExpTwoPow]
  exact invMulExpTwoPow_opt_le
    (div_pos (mul_pos sys.hB sys.hN₀) (mul_pos (sys.hP m) (sys.hσSq m)))
    (div_pos (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)) (mul_pos sys.hB (sub_pos.mpr hTD))) hr

/-- Strict uniqueness of `optimalSparseRatio sys m T_D` as the global minimizer of
`problemP4Obj sys m T_D` on `Set.Ioc 0 1` whenever `compTime sys m < T_D`. -/
theorem prop2_optimal_sparse_ratio_unique (sys : FeelSystem) (m : Fin sys.M) {T_D r : ℝ}
    (hTD : compTime sys m < T_D) (hr : r ∈ Set.Ioc 0 1)
    (hne : r ≠ optimalSparseRatio sys m T_D) :
    problemP4Obj sys m T_D (optimalSparseRatio sys m T_D) < problemP4Obj sys m T_D r := by
  rw [problemP4Obj_eq_invMulExpTwoPow, problemP4Obj_eq_invMulExpTwoPow]
  rw [optimalSparseRatio_eq_optInvMulExpTwoPow] at hne ⊢
  exact invMulExpTwoPow_opt_lt
    (div_pos (mul_pos sys.hB sys.hN₀) (mul_pos (sys.hP m) (sys.hσSq m)))
    (div_pos (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)) (mul_pos sys.hB (sub_pos.mpr hTD)))
    hr hne

/-- Characterization of `IsMinOn (problemP4Obj sys m T_D) (Set.Ioc 0 1)` by equality with
`optimalSparseRatio sys m T_D`. -/
theorem prop2_isMinOn_iff (sys : FeelSystem) (m : Fin sys.M) {T_D r : ℝ}
    (hTD : compTime sys m < T_D) (hr : r ∈ Set.Ioc 0 1) :
    IsMinOn (problemP4Obj sys m T_D) (Set.Ioc 0 1) r ↔ r = optimalSparseRatio sys m T_D := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · by_contra hne
    have hle : problemP4Obj sys m T_D r ≤
        problemP4Obj sys m T_D (optimalSparseRatio sys m T_D) :=
      hmin (optimalSparseRatio_mem_Ioc sys m hTD)
    linarith [prop2_optimal_sparse_ratio_unique sys m hTD hr hne]
  · rintro rfl _ hr'
    exact prop2_optimal_sparse_ratio sys m hTD hr'

/-- Coordinatewise optimization of `r` via `optimalSparseRatio` weakly decreases `problemP3Obj`
whenever `∀ m, compTime sys m < T_D`, `∀ m, 0 ≤ α m`, and `∀ m, r m ∈ Set.Ioc 0 1`. -/
theorem problemP3Obj_optimalSparseRatio_le (sys : FeelSystem) (B_t : ℝ)
    {α r : Fin sys.M → ℝ} {T_D : ℝ} (hTD : ∀ m, compTime sys m < T_D)
    (hα : ∀ m, 0 ≤ α m) (hr : ∀ m, r m ∈ Set.Ioc 0 1) :
    problemP3Obj sys B_t α (fun m ↦ optimalSparseRatio sys m T_D) T_D ≤
      problemP3Obj sys B_t α r T_D := by
  have hTD_pos : 0 < T_D := (compTime_nonneg sys ⟨0, sys.hM⟩).trans_lt (hTD ⟨0, sys.hM⟩)
  rw [problemP3Obj_eq_sum_problemP4Obj, problemP3Obj_eq_sum_problemP4Obj]
  refine mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum fun m _ ↦ ?_) B_t)
    hTD_pos.le
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (prop2_optimal_sparse_ratio sys m (hTD m) (hr m)) (hα m)

/-- Strict decrease of `problemP3Obj` under `optimalSparseRatio` whenever at least one device `m`
with positive weight `0 < α m` has `r m ≠ optimalSparseRatio sys m T_D`. -/
theorem problemP3Obj_optimalSparseRatio_lt (sys : FeelSystem) (B_t : ℝ)
    {α r : Fin sys.M → ℝ} {T_D : ℝ} (hTD : ∀ m, compTime sys m < T_D)
    (hα : ∀ m, 0 ≤ α m) (hr : ∀ m, r m ∈ Set.Ioc 0 1)
    (hstrict : ∃ m, 0 < α m ∧ r m ≠ optimalSparseRatio sys m T_D) :
    problemP3Obj sys B_t α (fun m ↦ optimalSparseRatio sys m T_D) T_D <
      problemP3Obj sys B_t α r T_D := by
  have hTD_pos : 0 < T_D := (compTime_nonneg sys ⟨0, sys.hM⟩).trans_lt (hTD ⟨0, sys.hM⟩)
  rw [problemP3Obj_eq_sum_problemP4Obj, problemP3Obj_eq_sum_problemP4Obj]
  refine mul_lt_mul_of_pos_left (add_lt_add_right ?_ B_t) hTD_pos
  refine Finset.sum_lt_sum (fun m _ ↦ ?_) ?_
  · refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (prop2_optimal_sparse_ratio sys m (hTD m) (hr m)) (hα m)
  · obtain ⟨m₀, hα₀, hne₀⟩ := hstrict
    refine ⟨m₀, Finset.mem_univ m₀, ?_⟩
    have hw_pos : 0 < (deviceWeight sys.d m₀) ^ 2 :=
      sq_pos_of_pos (deviceWeight_pos (sys.hd_pos m₀))
    have hp4_lt := prop2_optimal_sparse_ratio_unique sys m₀ (hTD m₀) (hr m₀) hne₀
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (mul_lt_mul_of_pos_left hp4_lt hα₀) 1) hw_pos

/-! ### 5. Remark 3 Comparative Statics & Concrete Interior/Boundary Witness -/

/-- Monotonicity of `optimalSparseRatio sys m` with respect to the deadline `T_D` on
`Set.Ioi (compTime sys m)`. -/
theorem optimalSparseRatio_mono_deadline (sys : FeelSystem) (m : Fin sys.M) :
    MonotoneOn (optimalSparseRatio sys m) (Set.Ioi (compTime sys m)) := by
  intro T₁ _ T₂ _ hle
  rw [optimalSparseRatio_def, optimalSparseRatio_def]
  have hsnr_nn : 0 ≤ invMulTwoPow (sys.P m * sys.σSq m / (sys.B * sys.N₀ * Real.log 2)) :=
    invMulTwoPow_nonneg (div_pos (mul_pos (sys.hP m) (sys.hσSq m))
      (mul_pos (mul_pos sys.hB sys.hN₀) log_two_pos)).le
  have htask_le : sys.B * (T₁ - compTime sys m) / (sys.b * (sys.S : ℝ)) ≤
      sys.B * (T₂ - compTime sys m) / (sys.b * (sys.S : ℝ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) sys.hB.le)
      (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)).le
  exact min_le_min_right 1 (mul_le_mul_of_nonneg_right htask_le hsnr_nn)

/-- Joint monotonicity of `optimalSparseRatio` in both the normalized upload budget
`B * (T_D - compTime) / (b * S)` and the channel SNR `P_m * σ_m^2 / (B * N₀)`. -/
theorem remark3_optimalSparseRatio_mono {sys₁ sys₂ : FeelSystem}
    {m₁ : Fin sys₁.M} {m₂ : Fin sys₂.M} {T₁ T₂ : ℝ} (hTD₁ : compTime sys₁ m₁ ≤ T₁)
    (htask : sys₁.B * (T₁ - compTime sys₁ m₁) / (sys₁.b * (sys₁.S : ℝ)) ≤
      sys₂.B * (T₂ - compTime sys₂ m₂) / (sys₂.b * (sys₂.S : ℝ)))
    (hsnr : sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀) ≤
      sys₂.P m₂ * sys₂.σSq m₂ / (sys₂.B * sys₂.N₀)) :
    optimalSparseRatio sys₁ m₁ T₁ ≤ optimalSparseRatio sys₂ m₂ T₂ := by
  rw [optimalSparseRatio_def, optimalSparseRatio_def]
  have htask₁_nn : 0 ≤ sys₁.B * (T₁ - compTime sys₁ m₁) / (sys₁.b * (sys₁.S : ℝ)) :=
    div_nonneg (mul_nonneg sys₁.hB.le (sub_nonneg.mpr hTD₁))
      (mul_pos sys₁.hb (Nat.cast_pos.mpr sys₁.hS)).le
  have harg₁_nn : 0 ≤ sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀ * Real.log 2) :=
    div_nonneg (mul_pos (sys₁.hP m₁) (sys₁.hσSq m₁)).le
      (mul_pos (mul_pos sys₁.hB sys₁.hN₀) log_two_pos).le
  have harg₂_nn : 0 ≤ sys₂.P m₂ * sys₂.σSq m₂ / (sys₂.B * sys₂.N₀ * Real.log 2) :=
    div_nonneg (mul_pos (sys₂.hP m₂) (sys₂.hσSq m₂)).le
      (mul_pos (mul_pos sys₂.hB sys₂.hN₀) log_two_pos).le
  have harg_le : sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀ * Real.log 2) ≤
      sys₂.P m₂ * sys₂.σSq m₂ / (sys₂.B * sys₂.N₀ * Real.log 2) := by
    rw [← div_div _ (sys₁.B * sys₁.N₀), ← div_div _ (sys₂.B * sys₂.N₀)]
    exact div_le_div_of_nonneg_right hsnr log_two_pos.le
  have hW_le : invMulTwoPow (sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀ * Real.log 2)) ≤
      invMulTwoPow (sys₂.P m₂ * sys₂.σSq m₂ / (sys₂.B * sys₂.N₀ * Real.log 2)) :=
    strictMonoOn_invMulTwoPow.monotoneOn harg₁_nn harg₂_nn harg_le
  exact min_le_min_right 1
    (mul_le_mul htask hW_le (invMulTwoPow_nonneg harg₁_nn) (htask₁_nn.trans htask))

/-- Monotonicity of `optimalSparseRatio` in the channel SNR `P_m * σ_m^2 / (B * N₀)` when the
normalized upload budget `B * (T_D - compTime) / (b * S)` is held fixed. -/
theorem optimalSparseRatio_mono_snr {sys₁ sys₂ : FeelSystem}
    {m₁ : Fin sys₁.M} {m₂ : Fin sys₂.M} {T₁ T₂ : ℝ} (hTD₁ : compTime sys₁ m₁ ≤ T₁)
    (htask : sys₁.B * (T₁ - compTime sys₁ m₁) / (sys₁.b * (sys₁.S : ℝ)) =
      sys₂.B * (T₂ - compTime sys₂ m₂) / (sys₂.b * (sys₂.S : ℝ)))
    (hsnr : sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀) ≤
      sys₂.P m₂ * sys₂.σSq m₂ / (sys₂.B * sys₂.N₀)) :
    optimalSparseRatio sys₁ m₁ T₁ ≤ optimalSparseRatio sys₂ m₂ T₂ :=
  remark3_optimalSparseRatio_mono hTD₁ htask.le hsnr

/-- Monotonicity of `optimalSparseRatio` in the task upload-budget factor `(T_D - compTime) / b`
for fixed bandwidth `B`, dimension `S`, and channel SNR `P_m * σ_m^2 / (B * N₀)`. -/
theorem optimalSparseRatio_mono_task {sys₁ sys₂ : FeelSystem}
    {m₁ : Fin sys₁.M} {m₂ : Fin sys₂.M} {T₁ T₂ : ℝ} (hTD₁ : compTime sys₁ m₁ ≤ T₁)
    (hB : sys₁.B = sys₂.B) (hS : sys₁.S = sys₂.S)
    (htask : (T₁ - compTime sys₁ m₁) / sys₁.b ≤ (T₂ - compTime sys₂ m₂) / sys₂.b)
    (hsnr : sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀) =
      sys₂.P m₂ * sys₂.σSq m₂ / (sys₂.B * sys₂.N₀)) :
    optimalSparseRatio sys₁ m₁ T₁ ≤ optimalSparseRatio sys₂ m₂ T₂ := by
  refine remark3_optimalSparseRatio_mono hTD₁ ?_ hsnr.le
  have h1 : sys₁.B * (T₁ - compTime sys₁ m₁) / (sys₁.b * (sys₁.S : ℝ)) =
      (sys₁.B / (sys₁.S : ℝ)) * ((T₁ - compTime sys₁ m₁) / sys₁.b) := by ring
  have h2 : sys₂.B * (T₂ - compTime sys₂ m₂) / (sys₂.b * (sys₂.S : ℝ)) =
      (sys₁.B / (sys₁.S : ℝ)) * ((T₂ - compTime sys₂ m₂) / sys₂.b) := by rw [hB, hS]; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left htask (div_nonneg sys₁.hB.le (Nat.cast_nonneg _))

/-- Concrete heterogeneous two-device `FeelSystem` witness (`S = 2`, `M = 2`) exhibiting both the
strictly interior compression regime (`optimalSparseRatio sys 0 2 = 1 / 2 < 1`), the
boundary-saturated full-upload regime (`optimalSparseRatio sys 1 2 = 1` and
`optimalSparseRatio sys 0 4 = 1`), strict uniqueness of `problemP4Obj` minimization on `(0, 1]`,
and strict decrease of `problemP3Obj`. -/
theorem prop2_witness :
    ∃ (sys : FeelSystem) (hM2 : sys.M = 2),
      sys.S = 2 ∧
      (∀ m : Fin sys.M, compTime sys m < 2) ∧
      optimalSparseRatio sys ⟨0, sys.hM⟩ 2 = 1 / 2 ∧
      optimalSparseRatio sys ⟨1, by omega⟩ 2 = 1 ∧
      optimalSparseRatio sys ⟨0, sys.hM⟩ 4 = 1 ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) 1, r ≠ 1 / 2 →
        problemP4Obj sys ⟨0, sys.hM⟩ 2 (1 / 2) < problemP4Obj sys ⟨0, sys.hM⟩ 2 r) ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) 1, r ≠ 1 →
        problemP4Obj sys ⟨1, by omega⟩ 2 1 < problemP4Obj sys ⟨1, by omega⟩ 2 r) ∧
      problemP3Obj sys 1 (fun _ ↦ 1) (fun m ↦ optimalSparseRatio sys m 2) 2 <
        problemP3Obj sys 1 (fun _ ↦ 1) (fun _ ↦ 1) 2 := by
  let sys : FeelSystem :=
    { S := 2, hS := by norm_num, M := 2, hM := by norm_num, B := 1, hB := zero_lt_one
      N₀ := 1, hN₀ := zero_lt_one, κ := 1, hκ := zero_le_one, b := 1, hb := zero_lt_one
      d := ![2, 1], hd_pos := fun m ↦ by fin_cases m <;> simp
      P := ![2 * Real.log 2, 8 * Real.log 2]
      hP := fun m ↦ by fin_cases m <;> simp [log_two_pos]
      σSq := ![1, 1], hσSq := fun m ↦ by fin_cases m <;> simp
      f := ![1, 2], hf := fun m ↦ by fin_cases m <;> norm_num
      sampleLoss := fun _ _ _ ↦ 0 }
  have hinv2 : invMulTwoPow 2 = 1 := by
    have hmul1 : mulTwoPow 1 = 2 := by rw [mulTwoPow_def]; norm_num
    rw [← hmul1, invMulTwoPow_mulTwoPow zero_le_one]
  have hinv8 : invMulTwoPow 8 = 2 := by
    have hmul2 : mulTwoPow 2 = 8 := by rw [mulTwoPow_def]; norm_num
    rw [← hmul2, invMulTwoPow_mulTwoPow zero_le_two]
  have hcomp : ∀ m : Fin sys.M, compTime sys m < 2 := fun m ↦ by
    fin_cases m <;> norm_num [compTime_def, sys]
  have hopt0_2 : optimalSparseRatio sys ⟨0, sys.hM⟩ 2 = 1 / 2 := by
    rw [optimalSparseRatio_def, compTime_def]; dsimp [sys]
    have harg : 2 * Real.log 2 * 1 / (1 * 1 * Real.log 2) = 2 := by field_simp [log_two_pos.ne']
    rw [harg, hinv2]; norm_num
  have hopt1_2 : optimalSparseRatio sys ⟨1, by decide⟩ 2 = 1 := by
    rw [optimalSparseRatio_def, compTime_def]; dsimp [sys]
    have harg : 8 * Real.log 2 * 1 / (1 * 1 * Real.log 2) = 8 := by field_simp [log_two_pos.ne']
    rw [harg, hinv8]; norm_num
  have hopt0_4 : optimalSparseRatio sys ⟨0, sys.hM⟩ 4 = 1 := by
    rw [optimalSparseRatio_def, compTime_def]; dsimp [sys]
    have harg : 2 * Real.log 2 * 1 / (1 * 1 * Real.log 2) = 2 := by field_simp [log_two_pos.ne']
    rw [harg, hinv2]; norm_num
  refine ⟨sys, rfl, rfl, hcomp, hopt0_2, hopt1_2, hopt0_4, ?_, ?_, ?_⟩
  · intro r hr hne
    have h := prop2_optimal_sparse_ratio_unique sys ⟨0, sys.hM⟩ (hcomp _) hr (hopt0_2 ▸ hne)
    rwa [hopt0_2] at h
  · intro r hr hne
    have h := prop2_optimal_sparse_ratio_unique sys ⟨1, by decide⟩ (hcomp _) hr (hopt1_2 ▸ hne)
    rwa [hopt1_2] at h
  · refine problemP3Obj_optimalSparseRatio_lt sys 1 hcomp (fun _ ↦ zero_le_one)
      (fun _ ↦ ⟨zero_lt_one, le_rfl⟩) ⟨⟨0, sys.hM⟩, zero_lt_one, ?_⟩
    rw [hopt0_2]; norm_num

end Papers.arxiv_2305_03969

end
