module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Kereta, B. Jin, "On the Convergence of
   Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces", arXiv:2302.05197
   (v1), https://arxiv.org/abs/2302.05197. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2302_05197.BanachPreliminaries

import Mathlib.Analysis.Normed.Module.Dual

/-!
# Kaczmarz Product Model, SGD Iteration, Descent Property, and Filtration Machinery

This module formalizes the Kaczmarz linear inverse problem setup, SGD recursion, single-step
Bregman descent estimate, iterate monotonicity, and discrete filtration conditional expectation
identities for Z. Kereta and B. Jin, *On the Convergence of Stochastic Gradient Descent for
Linear Inverse Problems in Banach Spaces* (`arXiv:2302.05197v1`):
- Kaczmarz product forward operator `kaczmarzOp` on `PiLp r` (`eqn:Kaczmarz_model`–`eqn:Norm-Y`),
- Direct sum isometric equivalence (`rmk:product`),
- Sub-problem and full objectives `blockObj`, `totalObj`, stochastic gradient `stochGrad` for any
  single-valued duality selection `j_q^Y` on arbitrary `Y`, and basic subgradient/Bregman/norm
  estimates (`lem:Kaczmarz-basic`),
- SGD step `sgdStep` and iterate process `sgdIterates` (`eqn:sgd`, `eqn:q_kaczmarz`),
- Single-step Bregman descent estimate (`lem:descent_property`),
- Monotonic decrease of Bregman distance (`lem:iterate_boundedness`),
- Discrete filtration strong measurability and conditional expectation pull-out for functions of
  `sgdIterates`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2302_05197

section KaczmarzSetup

variable {N : ℕ} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Maximum operator norm `L_max = max_{i ∈ [N]} ‖A_i‖` (`lem:Kaczmarz-basic`). -/
noncomputable def maxBlockNorm [NeZero N] (A : Fin N → X →L[ℝ] Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖A i‖

/-- Definitional formula for `maxBlockNorm`. -/
theorem maxBlockNorm_def [NeZero N] (A : Fin N → X →L[ℝ] Y) :
    maxBlockNorm A = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖A i‖ :=
  rfl

/-- Block operator norm bound `‖A_i‖ ≤ L_max`. -/
theorem norm_le_maxBlockNorm [NeZero N] (A : Fin N → X →L[ℝ] Y) (i : Fin N) :
    ‖A i‖ ≤ maxBlockNorm A :=
  Finset.le_sup' (fun j ↦ ‖A j‖) (Finset.mem_univ i)

/-- Non-negativity of `maxBlockNorm A`. -/
theorem maxBlockNorm_nonneg [NeZero N] (A : Fin N → X →L[ℝ] Y) : 0 ≤ maxBlockNorm A :=
  (norm_nonneg (A 0)).trans (norm_le_maxBlockNorm A 0)

/-- The Kaczmarz forward operator `A : X →L[ℝ] PiLp r (fun _ : Fin N ↦ Y)` mapping
`x ↦ (A_1 x, ..., A_N x)` equipped with the `ℓ^r` product norm (`eqn:Kaczmarz_model`,
`eqn:Norm-Y`). -/
noncomputable def kaczmarzOp (r : ℝ≥0∞) (A : Fin N → X →L[ℝ] Y) :
    X →L[ℝ] PiLp r (fun _ : Fin N ↦ Y) :=
  (PiLp.continuousLinearEquiv r ℝ (fun _ : Fin N ↦ Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi A)

/-- Coordinate evaluation of `kaczmarzOp`. -/
@[simp]
theorem kaczmarzOp_apply (r : ℝ≥0∞) (A : Fin N → X →L[ℝ] Y) (x : X) (i : Fin N) :
    kaczmarzOp r A x i = A i x :=
  rfl

/-- Isometric equivalence between an internal/external `ℓ^r` direct sum of complemented Banach
subspaces `Z_i ≃ₗᵢ[ℝ] Y` and the product model `PiLp r (fun _ : Fin N ↦ Y)` (`rmk:product`). -/
noncomputable def directSumIso (r : ℝ≥0∞) [Fact (1 ≤ r)] {Z : Fin N → Type*}
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (e : ∀ i : Fin N, Z i ≃ₗᵢ[ℝ] Y) :
    PiLp r Z ≃ₗᵢ[ℝ] PiLp r (fun _ : Fin N ↦ Y) where
  toFun x := WithLp.toLp r fun i ↦ e i (x i)
  invFun y := WithLp.toLp r fun i ↦ (e i).symm (y i)
  left_inv x := by
    ext i
    simp
  right_inv y := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp
  norm_map' x := by
    rcases eq_top_or_lt_top r with rfl | hr_top
    · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      change (⨆ i, ‖e i (x i)‖) = ⨆ i, ‖x i‖
      simp only [(e _).norm_map]
    · have hr : 0 < r.toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hr_top.ne
      rw [PiLp.norm_eq_sum hr, PiLp.norm_eq_sum hr]
      change (∑ i, ‖e i (x i)‖ ^ r.toReal) ^ ((1 : ℝ) / r.toReal) =
        (∑ i, ‖x i‖ ^ r.toReal) ^ ((1 : ℝ) / r.toReal)
      simp only [(e _).norm_map]

/-- Single-block objective `Ψ_i(x) = (1 / q) ‖A_i x - y_i‖^q`. -/
noncomputable def blockObj (q : ℝ) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (i : Fin N)
    (x : X) : ℝ :=
  ‖A i x - y i‖ ^ q / q

/-- Definitional formula for `blockObj`. -/
theorem blockObj_def (q : ℝ) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (i : Fin N) (x : X) :
    blockObj q A y i x = ‖A i x - y i‖ ^ q / q :=
  rfl

/-- Finite-sum objective `Ψ(x) = (1 / N) ∑_{i=1}^N Ψ_i(x)`. -/
noncomputable def totalObj (q : ℝ) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (x : X) : ℝ :=
  (∑ i : Fin N, blockObj q A y i x) / (N : ℝ)

/-- Definitional formula for `totalObj`. -/
theorem totalObj_def (q : ℝ) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (x : X) :
    totalObj q A y x = (∑ i : Fin N, blockObj q A y i x) / (N : ℝ) :=
  rfl

/-- Non-negativity of `blockObj`. -/
theorem blockObj_nonneg {q : ℝ} (hq : 0 ≤ q) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (i : Fin N) (x : X) :
    0 ≤ blockObj q A y i x := by
  dsimp only [blockObj]
  exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) q) hq

/-- Non-negativity of `totalObj`. -/
theorem totalObj_nonneg {q : ℝ} (hq : 0 ≤ q) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (x : X) :
    0 ≤ totalObj q A y x :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ blockObj_nonneg hq A y i x) (Nat.cast_nonneg N)

/-- Any selection `jY` of `NormedSpace.dualitySetP q` maps `0` to `0` (`defn:duality_map`). -/
theorem selection_zero {q : ℝ} (hq : 1 < q) {jY : Y → StrongDual ℝ Y}
    (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP q w) :
    jY 0 = 0 := by
  have hnorm := ((NormedSpace.mem_dualitySetP_iff_of_one_lt hq).mp (hjY 0)).2
  rw [norm_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0)] at hnorm
  exact norm_eq_zero.mp hnorm

/-- Stochastic subgradient direction `g_q(x, y, i) = A_i^* j_q^Y(A_i x - y_i)` for a single-valued
selection `jY` of `J_q^Y` on an arbitrary normed space `Y` (`eqn:Kaczmarz_linear_gradients`,
`eqn:q_kaczmarz`, `ass:space-basic`). -/
noncomputable def stochGrad (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (i : Fin N) (x : X) : StrongDual ℝ X :=
  (ContinuousLinearMap.precomp ℝ (A i) : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X)
    (jY (A i x - y i))

/-- Definitional evaluation formula for `stochGrad`. -/
theorem stochGrad_apply (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (i : Fin N) (x z : X) :
    stochGrad jY A y i x z = jY (A i x - y i) (A i z) :=
  rfl

/-- Definitional formula for `stochGrad`. -/
theorem stochGrad_def (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (i : Fin N) (x : X) :
    stochGrad jY A y i x =
      (ContinuousLinearMap.precomp ℝ (A i) : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X)
        (jY (A i x - y i)) :=
  rfl

/-- Full subgradient `∂Ψ(x) = (1 / N) ∑_{i=1}^N g_q(x, y, i)` (`lem:Kaczmarz-basic`). -/
noncomputable def fullSubgrad (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (x : X) : StrongDual ℝ X :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, stochGrad jY A y i x

/-- Application of `stochGrad` to `x - xHat` when `A_i xHat = y_i` (`lem:Kaczmarz-basic`). -/
theorem stochGrad_apply_sub {q : ℝ} (hq : 1 < q) {jY : Y → StrongDual ℝ Y}
    (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP q w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (i : Fin N) (x xHat : X) (hx : A i xHat = y i) :
    stochGrad jY A y i x (x - xHat) = q * blockObj q A y i x := by
  have hq0 : q ≠ 0 := by linarith
  have hsub : A i x - A i xHat = A i x - y i := by rw [hx]
  have hself : jY (A i x - y i) (A i x - y i) = ‖A i x - y i‖ ^ q :=
    ((NormedSpace.mem_dualitySetP_iff_of_one_lt hq).mp (hjY (A i x - y i))).1
  dsimp only [stochGrad, blockObj]
  rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    map_sub, hsub, hself, mul_div_cancel₀ _ hq0]

/-- Application of `fullSubgrad` to `x - xHat` when `A xHat = y` (`lem:Kaczmarz-basic`). -/
theorem fullSubgrad_apply_sub {q : ℝ} (hq : 1 < q) {jY : Y → StrongDual ℝ Y}
    (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP q w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (x xHat : X) (hx : ∀ i : Fin N, A i xHat = y i) :
    fullSubgrad jY A y x (x - xHat) = q * totalObj q A y x := by
  dsimp only [fullSubgrad, totalObj]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  have hsum : (∑ i : Fin N, stochGrad jY A y i x (x - xHat)) =
      q * ∑ i : Fin N, blockObj q A y i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ stochGrad_apply_sub hq hjY A y i x xHat (hx i)
  rw [hsum]
  ring

/-- Dual norm bound `‖g_q(x, y, i)‖ ≤ L_max ‖A_i x - y_i‖^{q - 1}`. -/
theorem norm_stochGrad_le [NeZero N] {q : ℝ} (hq : 1 < q) {jY : Y → StrongDual ℝ Y}
    (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP q w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (i : Fin N) (x : X) :
    ‖stochGrad jY A y i x‖ ≤ maxBlockNorm A * ‖A i x - y i‖ ^ (q - 1) := by
  have hjY_norm : ‖jY (A i x - y i)‖ = ‖A i x - y i‖ ^ (q - 1) :=
    ((NormedSpace.mem_dualitySetP_iff_of_one_lt hq).mp (hjY (A i x - y i))).2
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (maxBlockNorm_nonneg A) (Real.rpow_nonneg (norm_nonneg _) _)) fun z ↦ ?_
  dsimp only [stochGrad]
  rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
  calc
    ‖jY (A i x - y i) (A i z)‖
      ≤ ‖jY (A i x - y i)‖ * ‖A i z‖ := (jY (A i x - y i)).le_opNorm (A i z)
    _ ≤ ‖A i x - y i‖ ^ (q - 1) * (‖A i‖ * ‖z‖) := by
        rw [hjY_norm]
        exact mul_le_mul_of_nonneg_left ((A i).le_opNorm z) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = ‖A i‖ * ‖A i x - y i‖ ^ (q - 1) * ‖z‖ := by ring
    _ ≤ maxBlockNorm A * ‖A i x - y i‖ ^ (q - 1) * ‖z‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_le_maxBlockNorm A i)
            (Real.rpow_nonneg (norm_nonneg _) _))
          (norm_nonneg z)

/-- Upper bound `Ψ_i(x) ≤ (‖A_i‖^p / C_p) B_p(x, xHat)` (`lem:Kaczmarz-basic`). -/
theorem blockObj_le_bregman [NormedSpace.IsSmoothNorm X] {p C : ℝ} (hp : 1 < p)
    (hC : NormedSpace.IsPConvexWith X p C) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (i : Fin N) (x xHat : X) (hx : A i xHat = y i) :
    blockObj p A y i x ≤ ‖A i‖ ^ p / C * bregman p x xHat := by
  have hp_pos : 0 < p := by linarith
  have hC_pos : 0 < C := And.left (NormedSpace.isPConvexWith_iff.mp hC)
  have hnorm_res : ‖A i x - y i‖ ≤ ‖A i‖ * ‖x - xHat‖ := by
    rw [← hx, ← map_sub]
    exact (A i).le_opNorm (x - xHat)
  have hpow_res : ‖A i x - y i‖ ^ p ≤ ‖A i‖ ^ p * ‖x - xHat‖ ^ p := by
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm_res hp_pos.le
  have hlow := bregman_lower_bound hp hC x xHat
  have hnorm_breg : ‖x - xHat‖ ^ p ≤ p / C * bregman p x xHat := by
    rw [← neg_sub xHat x, norm_neg]
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ p / C)
    have hsimp : p / C * (C / p * ‖xHat - x‖ ^ p) = ‖xHat - x‖ ^ p := by
      field_simp
    linarith [hmul, hsimp]
  dsimp only [blockObj]
  calc
    ‖A i x - y i‖ ^ p / p
      ≤ (‖A i‖ ^ p * ‖x - xHat‖ ^ p) / p := div_le_div_of_nonneg_right hpow_res hp_pos.le
    _ ≤ (‖A i‖ ^ p * (p / C * bregman p x xHat)) / p := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm_breg (Real.rpow_nonneg (norm_nonneg _) p)) hp_pos.le
    _ = ‖A i‖ ^ p / C * bregman p x xHat := by
        field_simp

/-- Upper bound `Ψ(x) ≤ (L_max^p / C_p) B_p(x, xHat)` (`lem:Kaczmarz-basic`). -/
theorem totalObj_le_bregman [NeZero N] [NormedSpace.IsSmoothNorm X] {p C : ℝ} (hp : 1 < p)
    (hC : NormedSpace.IsPConvexWith X p C) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (x xHat : X) (hx : ∀ i : Fin N, A i xHat = y i) :
    totalObj p A y x ≤ maxBlockNorm A ^ p / C * bregman p x xHat := by
  have hp_pos : 0 < p := by linarith
  have hC_pos : 0 < C := And.left (NormedSpace.isPConvexWith_iff.mp hC)
  have hbreg_nonneg : 0 ≤ bregman p x xHat := bregman_nonneg hp x xHat
  have hi : ∀ i : Fin N, blockObj p A y i x ≤ maxBlockNorm A ^ p / C * bregman p x xHat := by
    intro i
    have h1 := blockObj_le_bregman hp hC A y i x xHat (hx i)
    have h2 : ‖A i‖ ^ p ≤ maxBlockNorm A ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_le_maxBlockNorm A i) hp_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 hC_pos.le)
      hbreg_nonneg)
  dsimp only [totalObj]
  have hsum : (∑ i : Fin N, blockObj p A y i x) ≤
      ∑ _i : Fin N, (maxBlockNorm A ^ p / C * bregman p x xHat) :=
    Finset.sum_le_sum fun i _ ↦ hi i
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact (div_le_iff₀ hN_pos).mpr (by simpa [mul_comm (N : ℝ)] using hsum)

/-- Sharp norm-equivalence constant `C_N = N^{-max(1, p / r)} > 0` for the Kaczmarz product
space `(∏_{i=1}^N Y, ℓ^r)` (`lem:Kaczmarz-basic`, `rem:stability`(ii)); equals `N⁻¹` whenever
`p ≤ r` (including `r = ∞`) and `N^{-p/r}` when `r < p`. -/
noncomputable def kaczmarzNormConst (N : ℕ) (r : ℝ≥0∞) (p : ℝ) : ℝ :=
  (N : ℝ) ^ (-max 1 (p / r.toReal))

/-- Positivity of `kaczmarzNormConst N r p` whenever `N ≠ 0`. -/
theorem kaczmarzNormConst_pos (N : ℕ) [NeZero N] (r : ℝ≥0∞) (p : ℝ) :
    0 < kaczmarzNormConst N r p := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact Real.rpow_pos_of_pos hN_pos _

/-- Whenever `p ≤ r.toReal` or `r = ∞`, `kaczmarzNormConst N r p = N⁻¹`
(`lem:Kaczmarz-basic`, `rem:stability`(ii)). -/
theorem kaczmarzNormConst_eq_inv_of_le (N : ℕ) {r : ℝ≥0∞} {p : ℝ}
    (hrp : p ≤ r.toReal ∨ r = ⊤) :
    kaczmarzNormConst N r p = (N : ℝ)⁻¹ := by
  dsimp only [kaczmarzNormConst]
  rcases hrp with hle | rfl
  · rcases eq_or_lt_of_le ENNReal.toReal_nonneg with hr0 | hr_pos
    · rw [← hr0, div_zero, max_eq_left zero_le_one, Real.rpow_neg_one]
    · rw [max_eq_left ((div_le_one hr_pos).mpr hle), Real.rpow_neg_one]
  · simp [ENNReal.toReal_top, Real.rpow_neg_one]

/-- Explicit sharp norm-equivalence lower bound
`(kaczmarzNormConst N r p / p) ‖A x - y‖_{ℓ^r}^p ≤ Ψ(x)` (`lem:Kaczmarz-basic`) for every
`1 ≤ r ≤ ∞`. -/
theorem kaczmarzNormConst_mul_norm_le_totalObj [NeZero N] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p : ℝ} (hp : 0 < p) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (x : X) :
    kaczmarzNormConst N r p / p * ‖kaczmarzOp r A x - WithLp.toLp r y‖ ^ p ≤
      totalObj p A y x := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let S : ℝ := ∑ i : Fin N, ‖A i x - y i‖ ^ p
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  set M : ℝ := S ^ ((1 : ℝ) / p)
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg hS_nonneg _
  have hcoord : ∀ i : Fin N, ‖A i x - y i‖ ≤ M := fun i ↦ by
    have hi_le : ‖A i x - y i‖ ^ p ≤ S :=
      Finset.single_le_sum (f := fun j : Fin N ↦ ‖A j x - y j‖ ^ p)
        (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ i)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hi_le
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / p)
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
    exact hpow
  have htotal_eq : totalObj p A y x = (N : ℝ)⁻¹ * S / p := by
    dsimp only [totalObj, blockObj, S]
    rw [← Finset.sum_div]
    ring
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · have hnorm_le : ‖kaczmarzOp ⊤ A x - WithLp.toLp ⊤ y‖ ≤ M := by
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      change ‖A i x - y i‖ ≤ M
      exact hcoord i
    have hnorm_p : ‖kaczmarzOp ⊤ A x - WithLp.toLp ⊤ y‖ ^ p ≤ S := by
      have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp.le
      rwa [← Real.rpow_mul hS_nonneg ((1 : ℝ) / p) p, one_div_mul_cancel hp.ne',
        Real.rpow_one] at hpow
    rw [htotal_eq, kaczmarzNormConst_eq_inv_of_le N (Or.inr rfl)]
    exact (mul_le_mul_of_nonneg_left hnorm_p
      (div_nonneg (inv_nonneg.mpr hN_pos.le) hp.le)).trans_eq (div_mul_eq_mul_div _ _ _)
  · have hr_pos : 0 < r.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hr_top
    rcases le_or_gt p r.toReal with hpr | hpr
    · have hnorm_p : ‖kaczmarzOp r A x - WithLp.toLp r y‖ ^ p ≤ S := by
        rw [PiLp.norm_eq_sum hr_pos]
        simp only [PiLp.sub_apply, kaczmarzOp_apply]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) r.toReal),
          one_div_mul_eq_div]
        have hsum_r : ∑ i : Fin N, ‖A i x - y i‖ ^ r.toReal ≤ S ^ (r.toReal / p) := by
          rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
          · have hM0 : M = 0 := by
              dsimp only [M]; rw [← hS0, Real.zero_rpow (by positivity)]
            have hterm0 : ∀ i : Fin N, ‖A i x - y i‖ ^ r.toReal = 0 := fun i ↦ by
              have hi0 : ‖A i x - y i‖ = 0 :=
                le_antisymm ((hcoord i).trans_eq hM0) (norm_nonneg _)
              rw [hi0, Real.zero_rpow hr_pos.ne']
            simp [hterm0, ← hS0, Real.zero_rpow (div_pos hr_pos hp).ne']
          · have hterm : ∀ i : Fin N,
                ‖A i x - y i‖ ^ r.toReal ≤ ‖A i x - y i‖ ^ p * M ^ (r.toReal - p) := fun i ↦ by
              rcases eq_or_lt_of_le (norm_nonneg (A i x - y i)) with ha0 | ha_pos
              · rw [← ha0, Real.zero_rpow hr_pos.ne', Real.zero_rpow hp.ne', zero_mul]
              · have hexp_split : r.toReal = p + (r.toReal - p) := by ring
                nth_rw 1 [hexp_split]
                rw [Real.rpow_add ha_pos]
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow ha_pos.le (hcoord i) (sub_nonneg.mpr hpr))
                  (Real.rpow_nonneg ha_pos.le p)
            have hsum_le : ∑ i : Fin N, ‖A i x - y i‖ ^ r.toReal ≤ S * M ^ (r.toReal - p) :=
              (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i).trans_eq
                (Finset.sum_mul Finset.univ _ _).symm
            refine hsum_le.trans_eq ?_
            dsimp only [M]
            rw [← Real.rpow_mul hS_pos.le, one_div_mul_eq_div, ← Real.rpow_one_add' hS_pos.le]
            · congr 1
              field_simp [hp.ne']
              ring
            · have hpos_ratio : 0 < 1 + (r.toReal - p) / p := by
                have h1 : 1 + (r.toReal - p) / p = r.toReal / p := by field_simp [hp.ne']; ring
                rw [h1]
                positivity
              exact hpos_ratio.ne'
        have hpow := Real.rpow_le_rpow
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) r.toReal)
          hsum_r (div_nonneg hp.le hr_pos.le)
        rwa [← Real.rpow_mul hS_nonneg, div_mul_div_cancel₀ hp.ne', div_self hr_pos.ne',
          Real.rpow_one] at hpow
      rw [htotal_eq, kaczmarzNormConst_eq_inv_of_le N (Or.inl hpr)]
      exact (mul_le_mul_of_nonneg_left hnorm_p
        (div_nonneg (inv_nonneg.mpr hN_pos.le) hp.le)).trans_eq (div_mul_eq_mul_div _ _ _)
    · set θ : ℝ := p / r.toReal
      have hθ1 : 1 ≤ θ := (one_le_div hr_pos).mpr hpr.le
      have hconst_eq : kaczmarzNormConst N r p = (N : ℝ) ^ (-θ) := by
        dsimp only [kaczmarzNormConst, θ]
        rw [max_eq_right hθ1]
      let u : Fin N → ℝ := fun i ↦ ‖A i x - y i‖ ^ r.toReal
      have hu_nn : ∀ i : Fin N, 0 ≤ u i := fun i ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hconv := (convexOn_rpow hθ1).map_sum_le
        (t := Finset.univ) (w := fun _ : Fin N ↦ (N : ℝ)⁻¹) (p := u)
        (fun _ _ ↦ by positivity) (by simp [hN_pos.ne']) (fun i _ ↦ hu_nn i)
      simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
      rw [Real.mul_rpow (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun i _ ↦ hu_nn i),
        ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_mul hN_pos.le, neg_one_mul] at hconv
      have hsum_uθ : ∑ i : Fin N, u i ^ θ = S := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [u, θ]
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p hr_pos.ne']
      have hnorm_u : (∑ i : Fin N, u i) ^ θ = ‖kaczmarzOp r A x - WithLp.toLp r y‖ ^ p := by
        rw [PiLp.norm_eq_sum hr_pos]
        simp only [PiLp.sub_apply, kaczmarzOp_apply]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ hu_nn i), one_div_mul_eq_div]
      rw [hsum_uθ, hnorm_u, ← hconst_eq, Real.rpow_neg_one] at hconv
      rw [htotal_eq]
      have hdiv := div_le_div_of_nonneg_right hconv hp.le
      rwa [div_mul_eq_mul_div]

/-- Norm-equivalence lower bound `∃ C_N > 0, (C_N / p) ‖A x - y‖_{ℓ^r}^p ≤ Ψ(x)`
(`lem:Kaczmarz-basic`). -/
theorem exists_kaczmarz_norm_equiv_const [NeZero N] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p : ℝ} (hp : 0 < p) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ x : X,
      C_N / p * ‖kaczmarzOp r A x - WithLp.toLp r y‖ ^ p ≤ totalObj p A y x :=
  ⟨kaczmarzNormConst N r p, kaczmarzNormConst_pos N r p,
    fun x ↦ kaczmarzNormConst_mul_norm_le_totalObj r hp A y x⟩

/-- Coordinate residual bound from total objective value `‖A_i x - y_i‖ ≤ (N q Ψ_q(x))^{1/q}`. -/
theorem norm_block_sub_le_of_totalObj [NeZero N] {q : ℝ} (hq : 0 < q) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (i : Fin N) (x : X) :
    ‖A i x - y i‖ ≤ ((N : ℝ) * q * totalObj q A y x) ^ ((1 : ℝ) / q) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hi_le : blockObj q A y i x ≤ ∑ j : Fin N, blockObj q A y j x :=
    Finset.single_le_sum (fun j _ ↦ blockObj_nonneg hq.le A y j x) (Finset.mem_univ i)
  have hpow_eq : ‖A i x - y i‖ ^ q = q * blockObj q A y i x := by
    dsimp only [blockObj]
    rw [mul_div_cancel₀ _ hq.ne']
  have hsum_eq : (N : ℝ) * q * totalObj q A y x = q * ∑ j : Fin N, blockObj q A y j x := by
    dsimp only [totalObj]
    field_simp
  have hle : ‖A i x - y i‖ ^ q ≤ (N : ℝ) * q * totalObj q A y x := by
    rw [hpow_eq, hsum_eq]
    exact mul_le_mul_of_nonneg_left hi_le hq.le
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) q) hle
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / q)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one] at hpow

/-- Characterization of exact data fit `totalObj p A y x = 0 ↔ ∀ i, A_i x = y_i`. -/
theorem totalObj_eq_zero_iff [NeZero N] {p : ℝ} (hp : 0 < p) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (x : X) :
    totalObj p A y x = 0 ↔ ∀ i : Fin N, A i x = y i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hle := norm_block_sub_le_of_totalObj hp A y i x
    rw [h, mul_zero, Real.zero_rpow (by positivity)] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  · dsimp only [totalObj, blockObj]
    simp [h, Real.zero_rpow hp.ne']

end KaczmarzSetup

section SGDIterationAndDescent

variable {N : ℕ} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
  [NormedSpace.IsSmoothNorm X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Single SGD update `x ↦ (J_p^X)^{-1}(J_p^X(x) - μ g_q(x, y, i))` (`eqn:sgd`,
`eqn:q_kaczmarz`). -/
noncomputable def sgdStep (p : ℝ) (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (μ_val : ℝ) (i : Fin N) (x : X) : X :=
  dualInvMap X p (NormedSpace.dualityMapP p x - μ_val • stochGrad jY A y i x)

/-- Definitional formula for `sgdStep`. -/
theorem sgdStep_def (p : ℝ) (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (μ_val : ℝ) (i : Fin N) (x : X) :
    sgdStep p jY A y μ_val i x =
      dualInvMap X p (NormedSpace.dualityMapP p x - μ_val • stochGrad jY A y i x) :=
  rfl

/-- Stochastic gradient descent iterates `(x_k)_{k ∈ ℕ}` starting from `x_0` under step sizes
`μ`, codomain duality selection `jY`, and random index sequence `idx` (`eqn:sgd`,
`eqn:q_kaczmarz`). -/
noncomputable def sgdIterates {Ω : Type*} (p : ℝ) (jY : Y → StrongDual ℝ Y)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (μ : ℕ → ℝ) (x₀ : X) (idx : ℕ → Ω → Fin N) :
    ℕ → Ω → X
  | 0, _ => x₀
  | k + 1, ω => sgdStep p jY A y (μ (k + 1)) (idx (k + 1) ω) (sgdIterates p jY A y μ x₀ idx k ω)

/-- Initial iterate equality `sgdIterates ... 0 ω = x₀`. -/
@[simp]
theorem sgdIterates_zero {Ω : Type*} (p : ℝ) (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (μ : ℕ → ℝ) (x₀ : X) (idx : ℕ → Ω → Fin N) (ω : Ω) :
    sgdIterates p jY A y μ x₀ idx 0 ω = x₀ :=
  rfl

/-- Recursive step equality for `sgdIterates`. -/
@[simp]
theorem sgdIterates_succ {Ω : Type*} (p : ℝ) (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (μ : ℕ → ℝ) (x₀ : X) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    sgdIterates p jY A y μ x₀ idx (k + 1) ω =
      sgdStep p jY A y (μ (k + 1)) (idx (k + 1) ω) (sgdIterates p jY A y μ x₀ idx k ω) :=
  rfl

/-- Range-closure invariance of `J_p^X(x_k)` along every sample path (`thm:as_lin_convergence`):
if `J_p^X(x_0) ∈ closure (range A^*)`, then `J_p^X(x_k ω) ∈ closure (range A^*)` for all `k`
and all `ω`. -/
theorem dualityMapP_sgdIterates_mem_closure {Ω : Type*} (r : ℝ≥0∞)
    {p : ℝ} (hp : 1 < p) (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (μ : ℕ → ℝ) (x₀ : X) (idx : ℕ → Ω → Fin N)
    (hx₀ : NormedSpace.dualityMapP p x₀ ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)))
    (k : ℕ) (ω : Ω) :
    NormedSpace.dualityMapP p (sgdIterates p jY A y μ x₀ idx k ω) ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)) := by
  set R : Submodule ℝ (StrongDual ℝ X) :=
    (ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
      StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range
  set S : Submodule ℝ (StrongDual ℝ X) := R.topologicalClosure
  change NormedSpace.dualityMapP p (sgdIterates p jY A y μ x₀ idx k ω) ∈ S
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    dsimp only [sgdIterates, sgdStep]
    rw [dualityMapP_dualInvMap hp]
    refine S.sub_mem ih (S.smul_mem _ ((Submodule.le_topologicalClosure R) ?_))
    set i := idx (k + 1) ω
    set g : StrongDual ℝ Y := jY (A i (sgdIterates p jY A y μ x₀ idx k ω) - y i)
    refine ⟨g.comp (PiLp.proj r (fun _ : Fin N ↦ Y) i), ?_⟩
    ext z
    rfl

/-- **Single-step Bregman descent inequality** (`lem:descent_property`):
`B_p(x_{k+1}, xHat) ≤ B_p(x_k, xHat) - μ_{k+1} ⟪g_{k+1}, x_k - xHat⟫ +
  (G_{p^*} / p^*) |μ_{k+1}|^{p^*} ‖g_{k+1}‖^{p^*}`. -/
theorem bregman_sgdStep_le {p G : ℝ} (hp : 1 < p)
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (μ_val : ℝ) (i : Fin N) (x xHat : X) :
    bregman p (sgdStep p jY A y μ_val i x) xHat ≤
      bregman p x xHat - μ_val * (stochGrad jY A y i x) (x - xHat) +
        G / Real.conjExponent p * |μ_val| ^ Real.conjExponent p *
          ‖stochGrad jY A y i x‖ ^ Real.conjExponent p := by
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hp0 : p ≠ 0 := by linarith
  have hq0 : qStar ≠ 0 := by linarith [hpq.symm.lt]
  have hexp : (p - 1) * qStar = p := by
    have hconj := hpq.inv_add_inv_eq_one
    field_simp [hp0, hq0] at hconj
    linarith
  have hc1 : (p - 1) / p = (qStar)⁻¹ := by
    have hconj := hpq.inv_add_inv_eq_one
    field_simp [hp0, hq0] at hconj ⊢
    linarith
  set xNext : X := sgdStep p jY A y μ_val i x
  set g : StrongDual ℝ X := stochGrad jY A y i x
  have hJ_next : NormedSpace.dualityMapP p xNext = NormedSpace.dualityMapP p x - μ_val • g :=
    dualityMapP_dualInvMap hp _
  have hnorm_next : ‖xNext‖ ^ p = ‖NormedSpace.dualityMapP p x - μ_val • g‖ ^ qStar := by
    have h1 : ‖xNext‖ ^ p = ‖NormedSpace.dualityMapP p xNext‖ ^ qStar := by
      rw [NormedSpace.norm_dualityMapP hp xNext, ← Real.rpow_mul (norm_nonneg xNext), hexp]
    rwa [hJ_next] at h1
  have hxu := hG.norm_add_rpow_le (NormedSpace.dualityMapP p x) (-(μ_val • g))
  rw [← sub_eq_add_neg, map_neg, map_smul, smul_eq_mul,
    NormedSpace.dualityMapP_strongDual_dualityMapP hpq x, norm_neg, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg μ_val) (norm_nonneg g)] at hxu
  change ‖NormedSpace.dualityMapP p x - μ_val • g‖ ^ qStar / qStar ≤
    ‖NormedSpace.dualityMapP p x‖ ^ qStar / qStar + -(μ_val * g x) +
      G / qStar * (|μ_val| ^ qStar * ‖g‖ ^ qStar) at hxu
  have hnorm_Jx : ‖NormedSpace.dualityMapP p x‖ ^ qStar = ‖x‖ ^ p := by
    rw [NormedSpace.norm_dualityMapP hp x, ← Real.rpow_mul (norm_nonneg x), hexp]
  have hstep1 :
      (p - 1) / p * ‖xNext‖ ^ p ≤
        (p - 1) / p * ‖x‖ ^ p - μ_val * g x +
          G / qStar * |μ_val| ^ qStar * ‖g‖ ^ qStar := by
    rw [hnorm_next, hc1, inv_mul_eq_div, inv_mul_eq_div,
      div_eq_mul_inv (‖NormedSpace.dualityMapP p x - μ_val • g‖ ^ qStar) qStar,
      div_eq_mul_inv (‖x‖ ^ p) qStar]
    rw [div_eq_mul_inv (‖NormedSpace.dualityMapP p x - μ_val • g‖ ^ qStar) qStar,
      div_eq_mul_inv (‖NormedSpace.dualityMapP p x‖ ^ qStar) qStar, hnorm_Jx] at hxu
    linarith
  have hJ_next_hat :
      (NormedSpace.dualityMapP p xNext) xHat =
        (NormedSpace.dualityMapP p x) xHat - μ_val * g xHat := by
    rw [hJ_next, sub_apply, smul_apply, smul_eq_mul]
  have hpair_sub : g (x - xHat) = g x - g xHat := map_sub g x xHat
  rw [bregman_eq_add_sub hp xNext xHat, bregman_eq_add_sub hp x xHat, hJ_next_hat, hpair_sub]
  linarith

/-- **Monotonicity of Bregman distances** (`lem:iterate_boundedness`): when `jY` is a selection of
`J_p^Y`, `A xHat = y`, and `L_max^{p^*} (G_{p^*} / p^*) μ_{k+1}^{p^* - 1} ≤ 1`, the sequence
`k ↦ B_p(x_k, xHat)` is pointwise non-increasing along every path. -/
theorem bregman_sgdIterates_antitone [NeZero N] {Ω : Type*} {p G : ℝ} (hp : 1 < p)
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (xHat : X) (hx : ∀ i : Fin N, A i xHat = y i)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hμ_bound : ∀ k, maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
      μ (k + 1) ^ (Real.conjExponent p - 1) ≤ 1)
    (x₀ : X) (idx : ℕ → Ω → Fin N) :
    ∀ k : ℕ, ∀ ω : Ω,
      bregman p (sgdIterates p jY A y μ x₀ idx (k + 1) ω) xHat ≤
        bregman p (sgdIterates p jY A y μ x₀ idx k ω) xHat := by
  intro k ω
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hp0 : p ≠ 0 := by linarith
  have hq0 : qStar ≠ 0 := by linarith [hpq.symm.lt]
  have hq_pos : 0 < qStar := hpq.symm.pos
  set xk : X := sgdIterates p jY A y μ x₀ idx k ω
  set ik : Fin N := idx (k + 1) ω
  set gk : StrongDual ℝ X := stochGrad jY A y ik xk
  have hdesc := bregman_sgdStep_le hp hG jY A y (μ (k + 1)) ik xk xHat
  rw [abs_of_nonneg (hμ_nonneg (k + 1))] at hdesc
  have hpair : gk (xk - xHat) = ‖A ik xk - y ik‖ ^ p := by
    have h := stochGrad_apply_sub hp hjY A y ik xk xHat (hx ik)
    dsimp only [blockObj] at h
    rw [h, mul_div_cancel₀ _ hp0]
  have hgnorm : ‖gk‖ ^ qStar ≤ maxBlockNorm A ^ qStar * ‖A ik xk - y ik‖ ^ p := by
    have h1 := norm_stochGrad_le hp hjY A y ik xk
    have hpow := Real.rpow_le_rpow (norm_nonneg gk) h1 hq_pos.le
    rw [Real.mul_rpow (maxBlockNorm_nonneg A) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _)] at hpow
    have hexp : (p - 1) * qStar = p := by
      have hconj := hpq.inv_add_inv_eq_one
      field_simp [hp0, hq0] at hconj
      linarith
    rwa [hexp] at hpow
  have hmu_pow : μ (k + 1) ^ qStar = μ (k + 1) * μ (k + 1) ^ (qStar - 1) := by
    rcases eq_or_lt_of_le (hμ_nonneg (k + 1)) with hzero | hpos
    · rw [← hzero, Real.zero_rpow hq_pos.ne', zero_mul]
    · rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (qStar - 1) ≠ 0),
        add_sub_cancel]
  have hstep1 :
      G / qStar * μ (k + 1) ^ qStar * ‖gk‖ ^ qStar ≤
        G / qStar * μ (k + 1) ^ qStar * (maxBlockNorm A ^ qStar * ‖A ik xk - y ik‖ ^ p) :=
    mul_le_mul_of_nonneg_left hgnorm
      (mul_nonneg (div_nonneg hG.1.le hq_pos.le) (Real.rpow_nonneg (hμ_nonneg _) qStar))
  have hrew :
      G / qStar * μ (k + 1) ^ qStar * (maxBlockNorm A ^ qStar * ‖A ik xk - y ik‖ ^ p) =
        (maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
          (μ (k + 1) * gk (xk - xHat)) := by
    rw [hmu_pow, ← hpair]
    ring
  have hcoef :
      (maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
          (μ (k + 1) * gk (xk - xHat)) ≤
        1 * (μ (k + 1) * gk (xk - xHat)) := by
    refine mul_le_mul_of_nonneg_right (hμ_bound k) ?_
    rw [hpair]
    exact mul_nonneg (hμ_nonneg (k + 1)) (Real.rpow_nonneg (norm_nonneg _) p)
  rw [one_mul] at hcoef
  change bregman p (sgdStep p jY A y (μ (k + 1)) ik xk) xHat ≤ bregman p xk xHat
  linarith [hdesc, hstep1, hrew, hcoef]

/-- Pointwise uniform bound `B_p(x_k ω, xHat) ≤ B_p(x_0, xHat)` under `lem:iterate_boundedness`. -/
theorem bregman_sgdIterates_le_initial [NeZero N] {Ω : Type*} {p G : ℝ} (hp : 1 < p)
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (xHat : X) (hx : ∀ i : Fin N, A i xHat = y i)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hμ_bound : ∀ k, maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
      μ (k + 1) ^ (Real.conjExponent p - 1) ≤ 1)
    (x₀ : X) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    bregman p (sgdIterates p jY A y μ x₀ idx k ω) xHat ≤ bregman p x₀ xHat := by
  induction k with
  | zero => simp [sgdIterates]
  | succ k ih =>
    exact (bregman_sgdIterates_antitone hp hG hjY A y xHat hx μ hμ_nonneg hμ_bound x₀ idx
      k ω).trans ih

end SGDIterationAndDescent

section DiscreteFiltrationMachinery

variable {N : ℕ} {Ω X : Type*}

/-- Deterministic path evaluation of any generic `k`-step transition `step : ℕ → Fin N → X → X`. -/
noncomputable def pathEval (step : ℕ → Fin N → X → X) (x₀ : X) :
    ∀ k : ℕ, (Fin k → Fin N) → X
  | 0, _ => x₀
  | k + 1, σ =>
    step k (σ ⟨k, Nat.lt_succ_self k⟩) (pathEval step x₀ k fun m ↦ σ (Fin.castSucc m))

/-- Restriction of an index sequence `idx : ℕ → Ω → Fin N` to the finite tuple `(i_1, ..., i_k)`. -/
def pathPrefix (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) : Fin k → Fin N :=
  fun m ↦ idx (m.1 + 1) ω

/-- Exact path identity linking any stochastic recursion to `pathEval`. -/
theorem iterate_eq_pathEval (step : ℕ → Fin N → X → X) (x₀ : X) (idx : ℕ → Ω → Fin N) (k : ℕ) :
    (Nat.rec (fun _ ↦ x₀) (fun m prev ω ↦ step m (idx (m + 1) ω) (prev ω)) k : Ω → X) =
      fun ω ↦ pathEval step x₀ k (pathPrefix idx k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext ω
    change step k (idx (k + 1) ω)
        (Nat.rec (fun _ ↦ x₀) (fun m prev ω ↦ step m (idx (m + 1) ω) (prev ω)) k ω) =
      pathEval step x₀ (k + 1) (pathPrefix idx (k + 1) ω)
    rw [ih]
    rfl

/-- Specific path identity for `sgdIterates`. -/
theorem sgdIterates_eq_pathEval {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X] [NormedSpace.IsSmoothNorm X]
    [NormedSpace.IsSmoothNorm (StrongDual ℝ X)] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : ℝ) (jY : Y → StrongDual ℝ Y) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (μ : ℕ → ℝ)
    (x₀ : X) (idx : ℕ → Ω → Fin N) (k : ℕ) :
    sgdIterates p jY A y μ x₀ idx k =
      fun ω ↦ pathEval (fun m i x ↦ sgdStep p jY A y (μ (m + 1)) i x) x₀ k
        (pathPrefix idx k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext ω
    change sgdStep p jY A y (μ (k + 1)) (idx (k + 1) ω) (sgdIterates p jY A y μ x₀ idx k ω) =
      pathEval (fun m i x ↦ sgdStep p jY A y (μ (m + 1)) i x) x₀ (k + 1) (pathPrefix idx (k + 1) ω)
    rw [ih]
    rfl

/-- Pointwise uniform boundedness of any real-valued function composed with `pathPrefix idx k`. -/
theorem exists_bound_pathPrefix [NeZero N] (idx : ℕ → Ω → Fin N) (k : ℕ)
    (φ : (Fin k → Fin N) → ℝ) :
    ∃ C : ℝ, ∀ ω : Ω, φ (pathPrefix idx k ω) ≤ C := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty φ, fun ω ↦ ?_⟩
  exact Finset.le_sup' φ (Finset.mem_univ (pathPrefix idx k ω))

/-- Pointwise uniform norm boundedness of any normed-valued function composed with
`pathPrefix idx k`. -/
theorem exists_norm_bound_pathPrefix [NeZero N] {E : Type*} [SeminormedAddCommGroup E]
    (idx : ℕ → Ω → Fin N) (k : ℕ) (φ : (Fin k → Fin N) → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : Ω, ‖φ (pathPrefix idx k ω)‖ ≤ C := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun τ ↦ ‖φ τ‖), ?_, fun ω ↦ ?_⟩
  · exact (norm_nonneg (φ default)).trans (Finset.le_sup' (fun τ ↦ ‖φ τ‖) (Finset.mem_univ default))
  · exact Finset.le_sup' (fun τ ↦ ‖φ τ‖) (Finset.mem_univ (pathPrefix idx k ω))

/-- Measurability of `pathPrefix idx k` with respect to any σ-algebra making `idx 1, ..., idx k`
measurable. -/
theorem measurable_pathPrefix {m : MeasurableSpace Ω} (idx : ℕ → Ω → Fin N) (k : ℕ)
    (hidx : ∀ j ≤ k, Measurable[m] (idx j)) :
    Measurable[m] (pathPrefix idx k) := by
  rw [measurable_pi_iff]
  intro j
  exact hidx (j.1 + 1) (Nat.succ_le_of_lt j.2)

/-- Strong measurability of any real-valued function composed with `pathPrefix idx k`. -/
theorem stronglyMeasurable_comp_pathPrefix {m : MeasurableSpace Ω} (idx : ℕ → Ω → Fin N) (k : ℕ)
    (hidx : ∀ j ≤ k, Measurable[m] (idx j)) (φ : (Fin k → Fin N) → ℝ) :
    StronglyMeasurable[m] (fun ω ↦ φ (pathPrefix idx k ω)) :=
  ((measurable_of_finite φ).comp (measurable_pathPrefix idx k hidx)).stronglyMeasurable

/-- Conditional expectation pull-out and averaging identity for any function of
`(pathPrefix idx k ω, idx (k + 1) ω)` when `idx (k + 1)` is independent of `ℱ k` and uniform on
`Fin N` (`thm:as_lin_convergence`, `thm:L1_q_Kaczmarz_convergence`,
`thm:regularisation_property`). -/
theorem condExp_comp_pathPrefix [NeZero N] {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (idx : ℕ → Ω → Fin N)
    (h_adap : ∀ k, Measurable[ℱ k] (idx k))
    (h_indep : ∀ k,
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (idx (k + 1)) inferInstance) (ℱ k) μ)
    (h_unif : ∀ k (j : Fin N), μ (idx (k + 1) ⁻¹' {j}) = (N : ℝ≥0∞)⁻¹)
    (k : ℕ) (h : (Fin k → Fin N) → Fin N → ℝ) :
    μ[fun ω ↦ h (pathPrefix idx k ω) (idx (k + 1) ω) | ℱ k] =ᵐ[μ]
      fun ω ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, h (pathPrefix idx k ω) j := by
  classical
  have hk_meas : ∀ m ≤ k, Measurable[ℱ k] (idx m) := fun m hm ↦
    (h_adap m).mono (ℱ.mono hm) le_rfl
  let ind : Fin N → Ω → ℝ := fun j ω ↦
    (idx (k + 1) ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) ω
  have h_decomp : (fun ω ↦ h (pathPrefix idx k ω) (idx (k + 1) ω)) =
      ∑ j : Fin N, fun ω ↦ h (pathPrefix idx k ω) j * ind j ω := by
    ext ω
    simp only [Finset.sum_apply, ind, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single (idx (k + 1) ω)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have h_term_int : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ h (pathPrefix idx k ω) j * ind j ω) μ := by
    intro j _
    obtain ⟨C, _, hC⟩ := exists_norm_bound_pathPrefix idx k (fun σ ↦ h σ j)
    refine Integrable.of_bound ?_ C (Eventually.of_forall fun ω ↦ ?_)
    · have h1 : AEStronglyMeasurable (fun ω ↦ h (pathPrefix idx k ω) j) μ :=
        ((stronglyMeasurable_comp_pathPrefix idx k hk_meas (fun σ ↦ h σ j)).mono
          (ℱ.le k)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (ind j) μ :=
        (((measurable_indicator_const_iff (1 : ℝ)).mpr
          ((h_adap (k + 1)).mono (ℱ.le (k + 1)) le_rfl
            (measurableSet_singleton j))).stronglyMeasurable).aestronglyMeasurable
      exact h1.mul h2
    · rw [Real.norm_eq_abs, abs_mul]
      have hind_le : |ind j ω| ≤ 1 := by
        dsimp only [ind]
        rw [Set.indicator_apply]
        split_ifs <;> norm_num
      exact (mul_le_mul_of_nonneg_left hind_le (abs_nonneg _)).trans
        (by simpa [Real.norm_eq_abs] using hC ω)
  have h_ind_int : ∀ j : Fin N, Integrable (ind j) μ := fun j ↦ by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact (((measurable_indicator_const_iff (1 : ℝ)).mpr
        ((h_adap (k + 1)).mono (ℱ.le (k + 1)) le_rfl
          (measurableSet_singleton j))).stronglyMeasurable).aestronglyMeasurable
    · dsimp only [ind]
      rw [Real.norm_eq_abs, Set.indicator_apply]
      split_ifs <;> norm_num
  have h_sum_ae :
      μ[fun ω ↦ h (pathPrefix idx k ω) (idx (k + 1) ω) | ℱ k] =ᵐ[μ]
        ∑ j : Fin N, μ[fun ω ↦ h (pathPrefix idx k ω) j * ind j ω | ℱ k] := by
    rw [h_decomp]
    exact MeasureTheory.condExp_finsetSum h_term_int (ℱ k)
  have h_j_ae : ∀ j : Fin N,
      μ[fun ω ↦ h (pathPrefix idx k ω) j * ind j ω | ℱ k] =ᵐ[μ]
        fun ω ↦ h (pathPrefix idx k ω) j * (N : ℝ)⁻¹ := by
    intro j
    have hsm : StronglyMeasurable[ℱ k] (fun ω ↦ h (pathPrefix idx k ω) j) :=
      stronglyMeasurable_comp_pathPrefix idx k hk_meas (fun σ ↦ h σ j)
    have hp1 := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hsm
      (h_term_int j (Finset.mem_univ j)) (h_ind_int j)
    have h_ind_sm :
        StronglyMeasurable[MeasurableSpace.comap (idx (k + 1)) inferInstance] (ind j) := by
      refine Measurable.stronglyMeasurable ?_
      rw [measurable_indicator_const_iff]
      exact ⟨{j}, measurableSet_singleton j, rfl⟩
    have hle1 : MeasurableSpace.comap (idx (k + 1)) inferInstance ≤ mΩ :=
      Measurable.comap_le ((h_adap (k + 1)).mono (ℱ.le (k + 1)) le_rfl)
    have hp2 := MeasureTheory.condExp_indep_eq hle1 (ℱ.le k) h_ind_sm (h_indep k)
    have hint_eq : ∫ ω, ind j ω ∂μ = (N : ℝ)⁻¹ := by
      dsimp only [ind]
      rw [MeasureTheory.integral_indicator_const 1
        ((h_adap (k + 1)).mono (ℱ.le (k + 1)) le_rfl (measurableSet_singleton j)),
        smul_eq_mul, mul_one, Measure.real, h_unif k j, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    filter_upwards [hp1, hp2] with ω hω1 hω2
    change μ[(fun ω ↦ h (pathPrefix idx k ω) j) * ind j | ℱ k] ω =
      h (pathPrefix idx k ω) j * (N : ℝ)⁻¹
    rw [hω1]
    change h (pathPrefix idx k ω) j * μ[ind j | ℱ k] ω = h (pathPrefix idx k ω) j * (N : ℝ)⁻¹
    rw [hω2, hint_eq]
  have h_all_ae : ∀ᵐ ω ∂μ, ∀ j : Fin N,
      μ[fun ω ↦ h (pathPrefix idx k ω) j * ind j ω | ℱ k] ω =
        h (pathPrefix idx k ω) j * (N : ℝ)⁻¹ :=
    ae_all_iff.mpr h_j_ae
  filter_upwards [h_sum_ae, h_all_ae] with ω hω_sum hω_all
  rw [hω_sum]
  simp only [Finset.sum_apply, hω_all]
  rw [← Finset.sum_mul, mul_comm _ (N : ℝ)⁻¹]

end DiscreteFiltrationMachinery

end Papers.arxiv_2302_05197
