module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitong Wang, Chang Liu, Jun Zhao,
   "Transforms for Multiplicative and Fractional Programming with Broad Applications in Edge
   Computing and Communication Networks", arXiv:2312.06202 (v1),
   https://arxiv.org/abs/2312.06202v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2312_06202.UpdatedTransform

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Partial Offloading with Resource Allocation

Formalizes Section IV-A and Appendix C of Yitong Wang, Chang Liu, and Jun Zhao
(`arXiv:2312.06202v1`) under standard Lean axioms.

## Main declarations
- Cost model: `localDelay`, `edgeDelay`, `totalDelay`, `totalEnergy`,
  `mecCostFactor`, `weightedDelayEnergy_eq_offloadingCost`, `strictConvexOn_mecCostFactor`,
  `offloadingObj`, `offloadingFeasibleSet`, `offloadingBoxFeasibleSet`.
- Surrogate & Algorithm 3: `offloadingUserSurrogate`,
  `offloadingSurrogate`, `offloadingLocalAux`, `offloadingEdgeAux`, `offloadingAdaptiveConst`,
  `convexOn_offloadingSurrogate`, `IsOffloadingAlgoSeq`, `offloadingSurrogate_algoSeq_antitone`.
- KKT, Theorem 4 & Algorithm 4 (`\label{lagrangefunction}`–`\label{offloadingdecisionKKT}`):
  `offloadingLagrangian`, `hasDerivAt_offloadingLagrangian_x`,
  `hasDerivAt_offloadingLagrangian_fl`, `hasDerivAt_offloadingLagrangian_fe`, `IsOffloadingKKT`,
  `clampInterval`, `clampInterval_kkt_of_monotone_root`, `isOffloadingKKT_and_isMinOn_of_roots`,
  `mecEdgeRoot`, `exists_mec_offloading_kkt_and_isMinOn`,
  `exists_mec_partialOffloading_witness_fin2`.

## Source correspondence
Eqs. 12–14 & `\label{p1}` (lines 697–738); `\label{g_n}` & Algorithm 3 (lines 739–786); KKT,
Theorem 4, Algorithm 4 & Appendix C (lines 788–882, 1291–1361).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2312_06202
open Set Filter
open scoped Topology BigOperators
variable {ι : Type*} [Fintype ι]

/-- Local computation delay `(1 - x) * C * qL / fl`. -/
noncomputable def localDelay (C qL x fl : ℝ) : ℝ := (1 - x) * C * qL / fl
theorem localDelay_def : localDelay = fun C qL x fl ↦ (1 - x) * C * qL / fl := by rfl
@[simp, grind =] theorem localDelay_apply (C qL x fl) :
    localDelay C qL x fl = (1 - x) * C * qL / fl := by rfl
/-- Edge server computation delay `x * C * qE / fe`. -/
noncomputable def edgeDelay (C qE x fe : ℝ) : ℝ := x * C * qE / fe
theorem edgeDelay_def : edgeDelay = fun C qE x fe ↦ x * C * qE / fe := by rfl
@[simp, grind =] theorem edgeDelay_apply (C q x f) : edgeDelay C q x f = x * C * q / f := by rfl
/-- Total task processing delay summing local and edge computation delays. -/
noncomputable def totalDelay (C qL qE x fl fe : ℝ) : ℝ := localDelay C qL x fl + edgeDelay C qE x fe
theorem totalDelay_def :
    totalDelay = fun C qL qE x fl fe ↦ localDelay C qL x fl + edgeDelay C qE x fe := by rfl
@[simp, grind =] theorem totalDelay_apply (C qL qE x fl fe) :
    totalDelay C qL qE x fl fe = localDelay C qL x fl + edgeDelay C qE x fe := by rfl
/-- Total dynamic computation energy `kL * localDelay * fl^3 + kE * edgeDelay * fe^3`. -/
noncomputable def totalEnergy (C qL qE kL kE x fl fe : ℝ) : ℝ :=
  kL * localDelay C qL x fl * fl ^ 3 + kE * edgeDelay C qE x fe * fe ^ 3
theorem totalEnergy_def : totalEnergy = fun C qL qE kL kE x fl fe ↦
    kL * localDelay C qL x fl * fl ^ 3 + kE * edgeDelay C qE x fe * fe ^ 3 := by rfl
@[simp, grind =] theorem totalEnergy_apply (C qL qE kL kE x fl fe) : totalEnergy C qL qE kL kE x
    fl fe = kL * localDelay C qL x fl * fl ^ 3 + kE * edgeDelay C qE x fe * fe ^ 3 := by rfl
/-- Per-unit rate-energy cost factor `C * q * (w₁ / f + w₂ * k * f ^ 2)` at frequency `f`. -/
noncomputable def mecCostFactor (C q w₁ w₂ k f : ℝ) : ℝ := C * q * (w₁ / f + w₂ * k * f ^ 2)
theorem mecCostFactor_def :
    mecCostFactor = fun C q w₁ w₂ k f ↦ C * q * (w₁ / f + w₂ * k * f ^ 2) := by rfl
@[simp, grind =] theorem mecCostFactor_apply (C q w₁ w₂ k f) :
    mecCostFactor C q w₁ w₂ k f = C * q * (w₁ / f + w₂ * k * f ^ 2) := by rfl
/-- Identity `w₁ * totalDelay + w₂ * totalEnergy = (1 - x) * H₁(fl) + x * H₂(fe)` (`fl, fe ≠ 0`). -/
theorem weightedDelayEnergy_eq_offloadingCost (C qL qE kL kE w₁ w₂ x : ℝ) {fl fe : ℝ}
    (hfl : fl ≠ 0) (hfe : fe ≠ 0) : w₁ * totalDelay C qL qE x fl fe +
      w₂ * totalEnergy C qL qE kL kE x fl fe =
      (1 - x) * mecCostFactor C qL w₁ w₂ kL fl + x * mecCostFactor C qE w₁ w₂ kE fe := by
  simp only [totalDelay_apply, totalEnergy_apply, localDelay_apply, edgeDelay_apply,
    mecCostFactor_apply]; field_simp [hfl, hfe]; ring
private lemma mecCostFactor_nonneg {C q w₁ w₂ k f : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hk : 0 ≤ k) (hf : 0 < f) : 0 ≤ mecCostFactor C q w₁ w₂ k f := by
  rw [mecCostFactor_apply]; positivity
/-- Strict positivity of `mecCostFactor` on `(0, ∞)` when `C, q, w₁ > 0` and `w₂, k ≥ 0`. -/
theorem mecCostFactor_pos {C q w₁ w₂ k f : ℝ} (hC : 0 < C) (hq : 0 < q) (hw₁ : 0 < w₁)
    (hw₂ : 0 ≤ w₂) (hk : 0 ≤ k) (hf : 0 < f) : 0 < mecCostFactor C q w₁ w₂ k f := by
  rw [mecCostFactor_apply]; exact mul_pos (mul_pos hC hq)
    (add_pos_of_pos_of_nonneg (div_pos hw₁ hf) (by positivity))
/-- Derivative of `mecCostFactor C q w₁ w₂ k` at any nonzero frequency `f ≠ 0`. -/
theorem hasDerivAt_mecCostFactor (C q w₁ w₂ k : ℝ) {f : ℝ} (hf : f ≠ 0) :
    HasDerivAt (mecCostFactor C q w₁ w₂ k) (C * q * (-w₁ / f ^ 2 + 2 * w₂ * k * f)) f := by
  have h1 : HasDerivAt (fun z : ℝ ↦ w₁ / z) (-w₁ / f ^ 2) f :=
    (((hasDerivAt_inv hf).const_mul w₁).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (div_eq_mul_inv w₁ z).symm)).congr_deriv (by field_simp)
  have h2 := ((hasDerivAt_pow 2 f).const_mul (w₂ * k)).congr_deriv
    (show w₂ * k * (2 * f ^ 1) = 2 * w₂ * k * f by ring)
  exact ((h1.add h2).const_mul (C * q)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by dsimp only [Pi.add_apply]; rw [mecCostFactor_apply])
/-- Closed-form first derivative of `mecCostFactor` at `f ≠ 0`. -/
theorem deriv_mecCostFactor (C q w₁ w₂ k : ℝ) {f : ℝ} (hf : f ≠ 0) :
    deriv (mecCostFactor C q w₁ w₂ k) f = C * q * (-w₁ / f ^ 2 + 2 * w₂ * k * f) :=
  (hasDerivAt_mecCostFactor C q w₁ w₂ k hf).deriv
/-- Strict convexity of `mecCostFactor` on `(0, ∞)` when `C, q, w₁ > 0` and `w₂, k ≥ 0`. -/
theorem strictConvexOn_mecCostFactor {C q w₁ w₂ k : ℝ} (hC : 0 < C) (hq : 0 < q) (hw₁ : 0 < w₁)
    (hw₂ : 0 ≤ w₂) (hk : 0 ≤ k) : StrictConvexOn ℝ (Ioi 0) (mecCostFactor C q w₁ w₂ k) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) (fun f hf ↦
    (hasDerivAt_mecCostFactor C q w₁ w₂ k (mem_Ioi.mp hf).ne').continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]; intro f₁ hf₁ f₂ hf₂ hlt; simp only [mem_Ioi] at hf₁ hf₂
  rw [deriv_mecCostFactor _ _ _ _ _ hf₁.ne', deriv_mecCostFactor _ _ _ _ _ hf₂.ne']
  have hsq : f₁ ^ 2 < f₂ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hf₁, abs_of_pos hf₂]; exact hlt)
  have hdiv : -w₁ / f₁ ^ 2 < -w₁ / f₂ ^ 2 := by
    rw [neg_div, neg_div, neg_lt_neg_iff]; exact div_lt_div_of_pos_left hw₁ (sq_pos_of_pos hf₁) hsq
  have hlin := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ 2 * w₂ * k)
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hC hq)
/-- Convexity of `mecCostFactor` on `(0, ∞)` when `C, q, w₁ > 0` and `w₂, k ≥ 0`. -/
theorem convexOn_mecCostFactor {C q w₁ w₂ k : ℝ} (hC : 0 < C) (hq : 0 < q) (hw₁ : 0 < w₁)
    (hw₂ : 0 ≤ w₂) (hk : 0 ≤ k) : ConvexOn ℝ (Ioi 0) (mecCostFactor C q w₁ w₂ k) :=
  (strictConvexOn_mecCostFactor hC hq hw₁ hw₂ hk).convexOn
/-- Convexity of `(mecCostFactor C q w₁ w₂ k ·) ^ 2` on `(0, ∞)`. -/
theorem convexOn_sq_mecCostFactor {C q w₁ w₂ k : ℝ} (hC : 0 < C) (hq : 0 < q) (hw₁ : 0 < w₁)
    (hw₂ : 0 ≤ w₂) (hk : 0 ≤ k) : ConvexOn ℝ (Ioi 0) (fun f ↦ (mecCostFactor C q w₁ w₂ k f) ^ 2) :=
  convexOn_sq_of_convexOn_nonneg (convexOn_mecCostFactor hC hq hw₁ hw₂ hk)
    fun _ hf ↦ mecCostFactor_nonneg hC.le hq.le hw₁.le hw₂ hk hf
/-- Multi-user partial-offloading cost `∑ n, ((1 - x n) * H₁ n (fl n) + x n * H₂ n (fe n))`. -/
noncomputable def offloadingObj (H₁ H₂ : ι → ℝ → ℝ) (x fl fe : ι → ℝ) : ℝ :=
  ∑ n, ((1 - x n) * H₁ n (fl n) + x n * H₂ n (fe n))
theorem offloadingObj_def (H₁ H₂ : ι → ℝ → ℝ) : offloadingObj H₁ H₂ =
    fun x fl fe ↦ ∑ n, ((1 - x n) * H₁ n (fl n) + x n * H₂ n (fe n)) := by rfl
@[simp, grind =] theorem offloadingObj_apply (H₁ H₂ : ι → ℝ → ℝ) (x fl fe) :
    offloadingObj H₁ H₂ x fl fe = ∑ n, ((1 - x n) * H₁ n (fl n) + x n * H₂ n (fe n)) := by rfl
/-- Feasible set with positive frequencies `fl n ∈ (0, FlMax n]` and `fe n ∈ (0, FeMax n]`. -/
def offloadingFeasibleSet (FeCap : ℝ) (FlMax FeMax : ι → ℝ) :
    Set ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) := {p | (∀ n, p.1 n ∈ Icc 0 1) ∧ (∑ n, p.2.2 n ≤ FeCap) ∧
      (∀ n, p.2.1 n ∈ Ioc 0 (FlMax n)) ∧ (∀ n, p.2.2 n ∈ Ioc 0 (FeMax n))}
theorem offloadingFeasibleSet_def (FeCap : ℝ) (FlMax FeMax : ι → ℝ) :
    offloadingFeasibleSet FeCap FlMax FeMax = {p | (∀ n, p.1 n ∈ Icc 0 1) ∧ (∑ n, p.2.2 n ≤ FeCap) ∧
      (∀ n, p.2.1 n ∈ Ioc 0 (FlMax n)) ∧ (∀ n, p.2.2 n ∈ Ioc 0 (FeMax n))} := by rfl
@[simp, grind =] theorem mem_offloadingFeasibleSet_iff {FeCap : ℝ} {FlMax FeMax : ι → ℝ} {p} :
    p ∈ offloadingFeasibleSet FeCap FlMax FeMax ↔ (∀ n, p.1 n ∈ Icc 0 1) ∧ (∑ n, p.2.2 n ≤ FeCap) ∧
      (∀ n, p.2.1 n ∈ Ioc 0 (FlMax n)) ∧ (∀ n, p.2.2 n ∈ Ioc 0 (FeMax n)) := by rfl
/-- Closed-box feasible set with `fl n ∈ [0, FlMax n]` and `fe n ∈ [0, FeMax n]`. -/
def offloadingBoxFeasibleSet (FeCap : ℝ) (FlMax FeMax : ι → ℝ) :
    Set ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) := {p | (∀ n, p.1 n ∈ Icc 0 1) ∧ (∑ n, p.2.2 n ≤ FeCap) ∧
      (∀ n, p.2.1 n ∈ Icc 0 (FlMax n)) ∧ (∀ n, p.2.2 n ∈ Icc 0 (FeMax n))}
theorem offloadingBoxFeasibleSet_def (FeCap : ℝ) (FlMax FeMax : ι → ℝ) :
    offloadingBoxFeasibleSet FeCap FlMax FeMax = {p | (∀ n, p.1 n ∈ Icc 0 1) ∧
      (∑ n, p.2.2 n ≤ FeCap) ∧ (∀ n, p.2.1 n ∈ Icc 0 (FlMax n)) ∧
      (∀ n, p.2.2 n ∈ Icc 0 (FeMax n))} := by rfl
@[simp, grind =] theorem mem_offloadingBoxFeasibleSet_iff {FeCap : ℝ} {FlMax FeMax : ι → ℝ} {p} :
    p ∈ offloadingBoxFeasibleSet FeCap FlMax FeMax ↔ (∀ n, p.1 n ∈ Icc 0 1) ∧
      (∑ n, p.2.2 n ≤ FeCap) ∧ (∀ n, p.2.1 n ∈ Icc 0 (FlMax n)) ∧
      (∀ n, p.2.2 n ∈ Icc 0 (FeMax n)) := by rfl
private lemma offloadingFeasibleSet_subset_box (FeCap : ℝ) (FlMax FeMax : ι → ℝ) :
    offloadingFeasibleSet FeCap FlMax FeMax ⊆ offloadingBoxFeasibleSet FeCap FlMax FeMax :=
  fun _ ⟨hx, hc, hl, he⟩ ↦ ⟨hx, hc, fun n ↦ Ioc_subset_Icc_self (hl n),
    fun n ↦ Ioc_subset_Icc_self (he n)⟩

/-- Per-user surrogate built from `updatedSurrogate` on `(1 - x) * H₁(fl)` and `x * H₂(fe)`. -/
noncomputable def offloadingUserSurrogate (H₁ H₂ : ℝ → ℝ) (x fl fe u v c : ℝ) : ℝ :=
  updatedSurrogate (fun q : ℝ × ℝ ↦ H₁ q.2) (fun q ↦ 1 - q.1) (x, fl) u c +
    updatedSurrogate (fun q : ℝ × ℝ ↦ H₂ q.2) Prod.fst (x, fe) v c
theorem offloadingUserSurrogate_def (H₁ H₂ : ℝ → ℝ) : offloadingUserSurrogate H₁ H₂ =
    fun x fl fe u v c ↦ updatedSurrogate (fun q : ℝ × ℝ ↦ H₁ q.2) (fun q ↦ 1 - q.1) (x, fl) u c +
      updatedSurrogate (fun q : ℝ × ℝ ↦ H₂ q.2) Prod.fst (x, fe) v c := by rfl
@[simp, grind =] theorem offloadingUserSurrogate_apply (H₁ H₂ x fl fe u v c) :
    offloadingUserSurrogate H₁ H₂ x fl fe u v c =
      updatedSurrogate (fun q : ℝ × ℝ ↦ H₁ q.2) (fun q ↦ 1 - q.1) (x, fl) u c +
        updatedSurrogate (fun q : ℝ × ℝ ↦ H₂ q.2) Prod.fst (x, fe) v c := by rfl
/-- Explicit four-term decoupled formula for `offloadingUserSurrogate`. -/
theorem offloadingUserSurrogate_eq (H₁ H₂ : ℝ → ℝ) (x fl fe u v c : ℝ) :
    offloadingUserSurrogate H₁ H₂ x fl fe u v c = (H₁ fl) ^ 2 * (u + c) +
      (1 - x) ^ 2 / (4 * (u + c)) + (H₂ fe) ^ 2 * (v + c) + x ^ 2 / (4 * (v + c)) := by
  simp only [offloadingUserSurrogate_apply, updatedSurrogate_apply]; ring
/-- Multi-user decoupled surrogate summing `offloadingUserSurrogate` across users. -/
noncomputable def offloadingSurrogate (H₁ H₂ : ι → ℝ → ℝ) (x fl fe u v c : ι → ℝ) : ℝ :=
  ∑ n, offloadingUserSurrogate (H₁ n) (H₂ n) (x n) (fl n) (fe n) (u n) (v n) (c n)
theorem offloadingSurrogate_def (H₁ H₂ : ι → ℝ → ℝ) : offloadingSurrogate H₁ H₂ = fun x fl fe u v
    c ↦ ∑ n, offloadingUserSurrogate (H₁ n) (H₂ n) (x n) (fl n) (fe n) (u n) (v n) (c n) := by rfl
@[simp, grind =] theorem offloadingSurrogate_apply (H₁ H₂ : ι → ℝ → ℝ) (x fl fe u v c) :
    offloadingSurrogate H₁ H₂ x fl fe u v c =
      ∑ n, offloadingUserSurrogate (H₁ n) (H₂ n) (x n) (fl n) (fe n) (u n) (v n) (c n) := by rfl
/-- Auxiliary variable `(1 - x) / (2 * H₁(fl))` associated with local computation. -/
noncomputable def offloadingLocalAux (H₁ : ℝ → ℝ) (x fl : ℝ) : ℝ := (1 - x) / (2 * H₁ fl)
theorem offloadingLocalAux_def (H) : offloadingLocalAux H = fun x f ↦ (1 - x) / (2 * H f) := by rfl
@[simp, grind =] theorem offloadingLocalAux_apply (H₁ x fl) :
    offloadingLocalAux H₁ x fl = (1 - x) / (2 * H₁ fl) := by rfl
/-- Auxiliary variable `x / (2 * H₂(fe))` associated with edge computation. -/
noncomputable def offloadingEdgeAux (H₂ : ℝ → ℝ) (x fe : ℝ) : ℝ := x / (2 * H₂ fe)
theorem offloadingEdgeAux_def (H) : offloadingEdgeAux H = fun x f ↦ x / (2 * H f) := by rfl
@[simp, grind =] theorem offloadingEdgeAux_apply (H₂ x fe) :
    offloadingEdgeAux H₂ x fe = x / (2 * H₂ fe) := by rfl
/-- Per-user adaptive shift constant equal to `0` on `(0, 1)` and `c₁` at `{0, 1}` (or outside). -/
noncomputable def offloadingAdaptiveConst (c₁ x : ℝ) : ℝ := if 0 < x ∧ x < 1 then 0 else c₁
theorem offloadingAdaptiveConst_def (c₁ : ℝ) :
    offloadingAdaptiveConst c₁ = fun x ↦ if 0 < x ∧ x < 1 then 0 else c₁ := by rfl
@[simp, grind =] theorem offloadingAdaptiveConst_apply (c₁ x) :
    offloadingAdaptiveConst c₁ x = if 0 < x ∧ x < 1 then 0 else c₁ := by rfl
/-- Strict positivity of `offloadingLocalAux H₁ x fl + offloadingAdaptiveConst c₁ x` on `[0, 1]`. -/
theorem offloadingLocalAux_add_adaptiveConst_pos {H₁ : ℝ → ℝ} {c₁ x fl : ℝ} (hx : x ∈ Icc 0 1)
    (hH₁ : 0 < H₁ fl) (hc₁ : 0 < c₁) :
    0 < offloadingLocalAux H₁ x fl + offloadingAdaptiveConst c₁ x := by
  rw [offloadingLocalAux_apply, offloadingAdaptiveConst_apply]; split_ifs with h
  · have := sub_pos.mpr h.2; rw [add_zero]; positivity
  · have := sub_nonneg.mpr hx.2; linarith [show 0 ≤ (1 - x) / (2 * H₁ fl) by positivity]
/-- Strict positivity of `offloadingEdgeAux H₂ x fe + offloadingAdaptiveConst c₁ x` on `[0, 1]`. -/
theorem offloadingEdgeAux_add_adaptiveConst_pos {H₂ : ℝ → ℝ} {c₁ x fe : ℝ} (hx : x ∈ Icc 0 1)
    (hH₂ : 0 < H₂ fe) (hc₁ : 0 < c₁) :
    0 < offloadingEdgeAux H₂ x fe + offloadingAdaptiveConst c₁ x := by
  rw [offloadingEdgeAux_apply, offloadingAdaptiveConst_apply]; split_ifs with h
  · have := h.1; rw [add_zero]; positivity
  · have := hx.1; linarith [show 0 ≤ x / (2 * H₂ fe) by positivity]
/-- Joint convexity of `offloadingSurrogate` on `[0, 1]^N × (0, ∞)^N × (0, ∞)^N`. -/
theorem convexOn_offloadingSurrogate {H₁ H₂ : ι → ℝ → ℝ} {u v c : ι → ℝ}
    (hH₁ : ∀ n, ConvexOn ℝ (Ioi 0) (H₁ n)) (hH₁0 : ∀ n, ∀ f > 0, 0 ≤ H₁ n f)
    (hH₂ : ∀ n, ConvexOn ℝ (Ioi 0) (H₂ n)) (hH₂0 : ∀ n, ∀ f > 0, 0 ≤ H₂ n f)
    (hu : ∀ n, 0 < u n + c n) (hv : ∀ n, 0 < v n + c n) :
    ConvexOn ℝ ({x : ι → ℝ | ∀ n, x n ∈ Icc 0 1} ×ˢ ({fl : ι → ℝ | ∀ n, 0 < fl n} ×ˢ
      {fe : ι → ℝ | ∀ n, 0 < fe n})) (fun p ↦ offloadingSurrogate H₁ H₂ p.1 p.2.1 p.2.2 u v c) := by
  have hD : Convex ℝ ({x : ι → ℝ | ∀ n, x n ∈ Icc 0 1} ×ˢ ({fl : ι → ℝ | ∀ n, 0 < fl n} ×ˢ
      {fe : ι → ℝ | ∀ n, 0 < fe n})) := fun _ h₁ _ h₂ _ _ ha hb hab ↦
    ⟨fun n ↦ convex_Icc (0 : ℝ) 1 (h₁.1 n) (h₂.1 n) ha hb hab,
     fun n ↦ convex_Ioi (0 : ℝ) (h₁.2.1 n) (h₂.2.1 n) ha hb hab,
     fun n ↦ convex_Ioi (0 : ℝ) (h₁.2.2 n) (h₂.2.2 n) ha hb hab⟩
  refine convexOn_finset_sum Finset.univ hD fun n _ ↦ ((convexOn_updatedSurrogate_x
      (A := fun p ↦ H₁ n (p.2.1 n)) (B := fun p ↦ 1 - p.1 n)
      ⟨hD, fun _ h₁ _ h₂ _ _ ha hb hab ↦ (hH₁ n).2 (h₁.2.1 n) (h₂.2.1 n) ha hb hab⟩
      (fun _ hp ↦ hH₁0 n _ (hp.2.1 n)) ⟨hD, fun _ _ _ _ _ _ _ _ hab ↦ by dsimp; linarith⟩
      (fun _ hp ↦ sub_nonneg.mpr (hp.1 n).2) (hu n)).add
    (convexOn_updatedSurrogate_x (A := fun p ↦ H₂ n (p.2.2 n)) (B := fun p ↦ p.1 n)
      ⟨hD, fun _ h₁ _ h₂ _ _ ha hb hab ↦ (hH₂ n).2 (h₁.2.2 n) (h₂.2.2 n) ha hb hab⟩
      (fun _ hp ↦ hH₂0 n _ (hp.2.2 n)) ⟨hD, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩
      (fun _ hp ↦ (hp.1 n).1) (hv n))).congr fun p _ ↦ by
        simp [offloadingUserSurrogate_apply, updatedSurrogate_apply]
/-- Pointwise upper bound `offloadingObj ≤ offloadingSurrogate` for positive denominators. -/
theorem offloadingObj_le_offloadingSurrogate (H₁ H₂ : ι → ℝ → ℝ) (x fl fe : ι → ℝ) {u v c : ι → ℝ}
    (hu : ∀ n, 0 < u n + c n) (hv : ∀ n, 0 < v n + c n) :
    offloadingObj H₁ H₂ x fl fe ≤ offloadingSurrogate H₁ H₂ x fl fe u v c :=
  Finset.sum_le_sum fun n _ ↦ by
    have h1 := mul_le_updatedSurrogate (fun q : ℝ × ℝ ↦ H₁ n q.2) (fun q ↦ 1 - q.1) (x n, fl n)
      (hu n)
    have h2 := mul_le_updatedSurrogate (fun q : ℝ × ℝ ↦ H₂ n q.2) Prod.fst (x n, fe n) (hv n)
    simp only [offloadingUserSurrogate_apply]; linarith
/-- Exact recovery `offloadingSurrogate = offloadingObj` on `x n ∈ (0, 1)` at `c = 0`. -/
theorem offloadingSurrogate_eq_offloadingObj_of_Ioo (H₁ H₂ : ι → ℝ → ℝ) (x fl fe : ι → ℝ)
    (hx : ∀ n, x n ∈ Ioo 0 1) (hH₁ : ∀ n, 0 < H₁ n (fl n)) (hH₂ : ∀ n, 0 < H₂ n (fe n)) :
    offloadingSurrogate H₁ H₂ x fl fe (fun n ↦ offloadingLocalAux (H₁ n) (x n) (fl n))
      (fun n ↦ offloadingEdgeAux (H₂ n) (x n) (fe n)) 0 = offloadingObj H₁ H₂ x fl fe :=
  Finset.sum_congr rfl fun n _ ↦ by
    have h1x := (sub_pos.mpr (hx n).2).ne'; have hx0 := (hx n).1.ne'
    have hH₁n := (hH₁ n).ne'; have hH₂n := (hH₂ n).ne'
    dsimp only; rw [Pi.zero_apply, offloadingUserSurrogate_eq, offloadingLocalAux_apply,
      offloadingEdgeAux_apply, add_zero, add_zero]; field_simp [h1x, hx0, hH₁n, hH₂n]; ring
/-- Alternating surrogate-minimization trajectory for partial offloading with shift vector `c`. -/
def IsOffloadingAlgoSeq (H₁ H₂ : ι → ℝ → ℝ) (X : Set ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))) (c : ι → ℝ)
    (pSeq : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) (uSeq vSeq : ℕ → ι → ℝ) : Prop :=
  (∀ t, pSeq t ∈ X) ∧ (∀ t n, uSeq t n = updatedAux (fun q : ℝ × ℝ ↦ H₁ n q.2) (fun q ↦ 1 - q.1)
      (c n) ((pSeq t).1 n, (pSeq t).2.1 n) ∧ vSeq t n = updatedAux (fun q : ℝ × ℝ ↦ H₂ n q.2)
      Prod.fst (c n) ((pSeq t).1 n, (pSeq t).2.2 n)) ∧
  (∀ t, IsMinOn (fun p ↦ offloadingSurrogate H₁ H₂ p.1 p.2.1 p.2.2 (uSeq t) (vSeq t) c) X
    (pSeq (t + 1)))
theorem isOffloadingAlgoSeq_def (H₁ H₂ : ι → ℝ → ℝ) : IsOffloadingAlgoSeq H₁ H₂ =
    fun X c pSeq uSeq vSeq ↦ (∀ t, pSeq t ∈ X) ∧ (∀ t n, uSeq t n = updatedAux
      (fun q : ℝ × ℝ ↦ H₁ n q.2) (fun q ↦ 1 - q.1) (c n) ((pSeq t).1 n, (pSeq t).2.1 n) ∧
      vSeq t n = updatedAux (fun q : ℝ × ℝ ↦ H₂ n q.2) Prod.fst (c n)
        ((pSeq t).1 n, (pSeq t).2.2 n)) ∧ (∀ t, IsMinOn
      (fun p ↦ offloadingSurrogate H₁ H₂ p.1 p.2.1 p.2.2 (uSeq t) (vSeq t) c) X (pSeq (t + 1))) :=
  by rfl
@[simp, grind =] theorem isOffloadingAlgoSeq_iff (H₁ H₂ : ι → ℝ → ℝ) (X c pSeq uSeq vSeq) :
    IsOffloadingAlgoSeq H₁ H₂ X c pSeq uSeq vSeq ↔ (∀ t, pSeq t ∈ X) ∧ (∀ t n, uSeq t n =
      updatedAux (fun q : ℝ × ℝ ↦ H₁ n q.2) (fun q ↦ 1 - q.1) (c n) ((pSeq t).1 n, (pSeq t).2.1 n) ∧
      vSeq t n = updatedAux (fun q : ℝ × ℝ ↦ H₂ n q.2) Prod.fst (c n)
        ((pSeq t).1 n, (pSeq t).2.2 n)) ∧ (∀ t, IsMinOn
      (fun p ↦ offloadingSurrogate H₁ H₂ p.1 p.2.1 p.2.2 (uSeq t) (vSeq t) c) X (pSeq (t + 1))) :=
  by rfl
private lemma updatedAux_denom_pos {A B : ℝ × ℝ → ℝ} {c : ℝ} {q : ℝ × ℝ}
    (hA : 0 < A q) (hB : 0 ≤ B q) (hBc : 0 < B q ∨ 0 < c) : 0 < updatedAux A B c q + c := by
  by_cases hle : c ≤ B q / (2 * A q)
  · rw [updatedAux_of_le hle, sub_add_cancel]
    exact hBc.elim (fun _ ↦ by positivity) (·.trans_le hle)
  · push Not at hle; rw [updatedAux_of_lt hle, zero_add]
    linarith [show 0 ≤ B q / (2 * A q) by positivity]
/-- Antitone descent of `offloadingSurrogate` along any `IsOffloadingAlgoSeq` trajectory. -/
theorem offloadingSurrogate_algoSeq_antitone {H₁ H₂ : ι → ℝ → ℝ}
    {X : Set ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))} {c : ι → ℝ}
    {pSeq : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {uSeq vSeq : ℕ → ι → ℝ}
    (hSeq : IsOffloadingAlgoSeq H₁ H₂ X c pSeq uSeq vSeq) (hx : ∀ p ∈ X, ∀ n, p.1 n ∈ Icc 0 1)
    (hH₁ : ∀ p ∈ X, ∀ n, 0 < H₁ n (p.2.1 n)) (hH₂ : ∀ p ∈ X, ∀ n, 0 < H₂ n (p.2.2 n))
    (hxc : ∀ p ∈ X, ∀ n, p.1 n ∈ Ioo 0 1 ∨ 0 < c n) : Antitone (fun t ↦
      offloadingSurrogate H₁ H₂ (pSeq t).1 (pSeq t).2.1 (pSeq t).2.2 (uSeq t) (vSeq t) c) := by
  rcases hSeq with ⟨hp, huv, hmin⟩
  refine antitone_nat_of_succ_le fun t ↦ (Finset.sum_le_sum fun n _ ↦ ?_).trans (hmin t (hp t))
  rw [offloadingUserSurrogate_apply, offloadingUserSurrogate_apply, (huv (t + 1) n).1,
    (huv (t + 1) n).2]
  exact add_le_add (updatedSurrogate_updatedAux_le (hH₁ _ (hp (t + 1)) n)
      (sub_nonneg.mpr (hx _ (hp (t + 1)) n).2) ((huv t n).1 ▸ updatedAux_nonneg _ _ _ _)
      ((huv t n).1 ▸ updatedAux_denom_pos (hH₁ _ (hp t) n) (sub_nonneg.mpr (hx _ (hp t) n).2)
        ((hxc _ (hp t) n).imp (sub_pos.mpr ·.2) id)))
    (updatedSurrogate_updatedAux_le (hH₂ _ (hp (t + 1)) n) (hx _ (hp (t + 1)) n).1
      ((huv t n).2 ▸ updatedAux_nonneg _ _ _ _) ((huv t n).2 ▸ updatedAux_denom_pos
        (hH₂ _ (hp t) n) (hx _ (hp t) n).1 ((hxc _ (hp t) n).imp (·.1) id)))
/-- On `x n ∈ (0, 1)` with `c = 0`, `offloadingObj` is antitone along any `IsOffloadingAlgoSeq`. -/
theorem offloadingObj_algoSeq_antitone_of_Ioo {H₁ H₂ : ι → ℝ → ℝ}
    {X : Set ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))} {pSeq : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    {uSeq vSeq : ℕ → ι → ℝ} (hSeq : IsOffloadingAlgoSeq H₁ H₂ X 0 pSeq uSeq vSeq)
    (hx : ∀ p ∈ X, ∀ n, p.1 n ∈ Ioo 0 1) (hH₁ : ∀ p ∈ X, ∀ n, 0 < H₁ n (p.2.1 n))
    (hH₂ : ∀ p ∈ X, ∀ n, 0 < H₂ n (p.2.2 n)) :
    Antitone (fun t ↦ offloadingObj H₁ H₂ (pSeq t).1 (pSeq t).2.1 (pSeq t).2.2) := by
  have hu (t : ℕ) : uSeq t = fun n ↦ offloadingLocalAux (H₁ n) ((pSeq t).1 n) ((pSeq t).2.1 n) :=
    funext fun n ↦ by
      have hp : (0 : ℝ) ≤ (1 - (pSeq t).1 n) / (2 * H₁ n ((pSeq t).2.1 n)) :=
        div_nonneg (sub_nonneg.mpr (hx _ (hSeq.1 t) n).2.le) (by linarith [hH₁ _ (hSeq.1 t) n])
      rw [(hSeq.2.1 t n).1, Pi.zero_apply, updatedAux_of_le hp, sub_zero]; rfl
  have hv (t : ℕ) : vSeq t = fun n ↦ offloadingEdgeAux (H₂ n) ((pSeq t).1 n) ((pSeq t).2.2 n) :=
    funext fun n ↦ by
      have hp : (0 : ℝ) ≤ (pSeq t).1 n / (2 * H₂ n ((pSeq t).2.2 n)) :=
        div_nonneg (hx _ (hSeq.1 t) n).1.le (by linarith [hH₂ _ (hSeq.1 t) n])
      rw [(hSeq.2.1 t n).2, Pi.zero_apply, updatedAux_of_le hp, sub_zero]; rfl
  rw [show (fun t ↦ offloadingObj H₁ H₂ (pSeq t).1 (pSeq t).2.1 (pSeq t).2.2) = fun t ↦
    offloadingSurrogate H₁ H₂ (pSeq t).1 (pSeq t).2.1 (pSeq t).2.2 (uSeq t) (vSeq t) 0 from
    funext fun t ↦ by rw [hu t, hv t, offloadingSurrogate_eq_offloadingObj_of_Ioo H₁ H₂ _ _ _
      (hx _ (hSeq.1 t)) (hH₁ _ (hSeq.1 t)) (hH₂ _ (hSeq.1 t))]]
  exact offloadingSurrogate_algoSeq_antitone hSeq (fun p hp n ↦ Ioo_subset_Icc_self (hx p hp n))
    hH₁ hH₂ (fun p hp n ↦ Or.inl (hx p hp n))

/-- Lagrangian associated with the decoupled partial-offloading subproblem. -/
noncomputable def offloadingLagrangian (H₁ H₂ : ι → ℝ → ℝ) (FeCap : ℝ)
    (FlMax FeMax u v c x fl fe β γ : ι → ℝ) (δ : ℝ) (ε ζ η θ : ι → ℝ) : ℝ :=
  offloadingSurrogate H₁ H₂ x fl fe u v c + (∑ n, (γ n * (x n - 1) - β n * x n)) +
    δ * ((∑ n, fe n) - FeCap) + (∑ n, (ζ n * (fl n - FlMax n) - ε n * fl n)) +
    (∑ n, (θ n * (fe n - FeMax n) - η n * fe n))
theorem offloadingLagrangian_def (H₁ H₂ : ι → ℝ → ℝ) : offloadingLagrangian H₁ H₂ =
    fun FeCap FlMax FeMax u v c x fl fe β γ δ ε ζ η θ ↦ offloadingSurrogate H₁ H₂ x fl fe u v c +
      (∑ n, (γ n * (x n - 1) - β n * x n)) + δ * ((∑ n, fe n) - FeCap) +
      (∑ n, (ζ n * (fl n - FlMax n) - ε n * fl n)) +
      (∑ n, (θ n * (fe n - FeMax n) - η n * fe n)) := by rfl
@[simp, grind =] theorem offloadingLagrangian_apply (H₁ H₂ : ι → ℝ → ℝ)
    (FeCap FlMax FeMax u v c x fl fe β γ δ ε ζ η θ) :
    offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x fl fe β γ δ ε ζ η θ =
      offloadingSurrogate H₁ H₂ x fl fe u v c + (∑ n, (γ n * (x n - 1) - β n * x n)) +
        δ * ((∑ n, fe n) - FeCap) + (∑ n, (ζ n * (fl n - FlMax n) - ε n * fl n)) +
        (∑ n, (θ n * (fe n - FeMax n) - η n * fe n)) := by rfl
/-- Marginal derivative `(x - 1) / (2 * (u + c)) + x / (2 * (v + c))` in `x`. -/
noncomputable def offloadingDerivX (u v c x : ℝ) : ℝ := (x - 1) / (2 * (u + c)) + x / (2 * (v + c))
theorem offloadingDerivX_def (u v c : ℝ) :
    offloadingDerivX u v c = fun x ↦ (x - 1) / (2 * (u + c)) + x / (2 * (v + c)) := by rfl
@[simp, grind =] theorem offloadingDerivX_apply (u v c x) :
    offloadingDerivX u v c x = (x - 1) / (2 * (u + c)) + x / (2 * (v + c)) := by rfl
/-- Marginal derivative `2 * H₁(fl) * H₁'(fl) * (u + c)` in `fl`. -/
noncomputable def offloadingDerivFl (H : ℝ → ℝ) (u c f : ℝ) : ℝ := 2 * H f * deriv H f * (u + c)
theorem offloadingDerivFl_def (H : ℝ → ℝ) (u c : ℝ) :
    offloadingDerivFl H u c = fun f ↦ 2 * H f * deriv H f * (u + c) := by rfl
@[simp, grind =] theorem offloadingDerivFl_apply (H₁ u c fl) :
    offloadingDerivFl H₁ u c fl = 2 * H₁ fl * deriv H₁ fl * (u + c) := by rfl
/-- Marginal derivative `2 * H₂(fe) * H₂'(fe) * (v + c) + δ` in `fe`. -/
noncomputable def offloadingDerivFe (H : ℝ → ℝ) (v c f δ : ℝ) : ℝ :=
  2 * H f * deriv H f * (v + c) + δ
theorem offloadingDerivFe_def (H : ℝ → ℝ) (v c : ℝ) :
    offloadingDerivFe H v c = fun f δ ↦ 2 * H f * deriv H f * (v + c) + δ := by rfl
@[simp, grind =] theorem offloadingDerivFe_apply (H₂ v c fe δ) :
    offloadingDerivFe H₂ v c fe δ = 2 * H₂ fe * deriv H₂ fe * (v + c) + δ := by rfl
/-- Complete Karush-Kuhn-Tucker optimality system for the partial-offloading subproblem. -/
def IsOffloadingKKT (H₁ H₂ : ι → ℝ → ℝ) (FeCap : ℝ) (FlMax FeMax u v c x fl fe β γ : ι → ℝ)
    (δ : ℝ) (ε ζ η θ : ι → ℝ) : Prop :=
  (∀ n, offloadingDerivX (u n) (v n) (c n) (x n) - β n + γ n = 0 ∧
    offloadingDerivFl (H₁ n) (u n) (c n) (fl n) - ε n + ζ n = 0 ∧
    offloadingDerivFe (H₂ n) (v n) (c n) (fe n) δ - η n + θ n = 0 ∧
    β n * (-x n) = 0 ∧ γ n * (x n - 1) = 0 ∧ ε n * (-fl n) = 0 ∧ ζ n * (fl n - FlMax n) = 0 ∧
    η n * (-fe n) = 0 ∧ θ n * (fe n - FeMax n) = 0 ∧ 0 ≤ β n ∧ 0 ≤ γ n ∧ 0 ≤ ε n ∧ 0 ≤ ζ n ∧
    0 ≤ η n ∧ 0 ≤ θ n) ∧ δ * ((∑ n, fe n) - FeCap) = 0 ∧ 0 ≤ δ ∧
    (x, fl, fe) ∈ offloadingBoxFeasibleSet FeCap FlMax FeMax
theorem isOffloadingKKT_def (H₁ H₂ : ι → ℝ → ℝ) : IsOffloadingKKT H₁ H₂ =
    fun FeCap FlMax FeMax u v c x fl fe β γ δ ε ζ η θ ↦
      (∀ n, offloadingDerivX (u n) (v n) (c n) (x n) - β n + γ n = 0 ∧
        offloadingDerivFl (H₁ n) (u n) (c n) (fl n) - ε n + ζ n = 0 ∧
        offloadingDerivFe (H₂ n) (v n) (c n) (fe n) δ - η n + θ n = 0 ∧
        β n * (-x n) = 0 ∧ γ n * (x n - 1) = 0 ∧ ε n * (-fl n) = 0 ∧ ζ n * (fl n - FlMax n) = 0 ∧
        η n * (-fe n) = 0 ∧ θ n * (fe n - FeMax n) = 0 ∧ 0 ≤ β n ∧ 0 ≤ γ n ∧ 0 ≤ ε n ∧ 0 ≤ ζ n ∧
        0 ≤ η n ∧ 0 ≤ θ n) ∧ δ * ((∑ n, fe n) - FeCap) = 0 ∧ 0 ≤ δ ∧
      (x, fl, fe) ∈ offloadingBoxFeasibleSet FeCap FlMax FeMax := by rfl
@[simp, grind =] theorem isOffloadingKKT_iff (H₁ H₂ : ι → ℝ → ℝ)
    (FeCap FlMax FeMax u v c x fl fe β γ δ ε ζ η θ) :
    IsOffloadingKKT H₁ H₂ FeCap FlMax FeMax u v c x fl fe β γ δ ε ζ η θ ↔
      (∀ n, offloadingDerivX (u n) (v n) (c n) (x n) - β n + γ n = 0 ∧
        offloadingDerivFl (H₁ n) (u n) (c n) (fl n) - ε n + ζ n = 0 ∧
        offloadingDerivFe (H₂ n) (v n) (c n) (fe n) δ - η n + θ n = 0 ∧
        β n * (-x n) = 0 ∧ γ n * (x n - 1) = 0 ∧ ε n * (-fl n) = 0 ∧ ζ n * (fl n - FlMax n) = 0 ∧
        η n * (-fe n) = 0 ∧ θ n * (fe n - FeMax n) = 0 ∧ 0 ≤ β n ∧ 0 ≤ γ n ∧ 0 ≤ ε n ∧ 0 ≤ ζ n ∧
        0 ≤ η n ∧ 0 ≤ θ n) ∧ δ * ((∑ n, fe n) - FeCap) = 0 ∧ 0 ≤ δ ∧
      (x, fl, fe) ∈ offloadingBoxFeasibleSet FeCap FlMax FeMax := by rfl
/-- Coordinate partial derivative `\partial L / \partial x_n = D_n(x_n) - \beta_n + \gamma_n` of
`offloadingLagrangian` (`\label{kktS}`, Eq. (17a)). -/
theorem hasDerivAt_offloadingLagrangian_x [DecidableEq ι] (H₁ H₂ : ι → ℝ → ℝ) (FeCap : ℝ)
    (FlMax FeMax u v c x fl fe β γ : ι → ℝ) (δ : ℝ) (ε ζ η θ : ι → ℝ) (n : ι) :
    HasDerivAt (fun t ↦ offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c
        (Function.update x n t) fl fe β γ δ ε ζ η θ)
      (offloadingDerivX (u n) (v n) (c n) (x n) - β n + γ n) (x n) := by
  let rest (i : ι) : ℝ := (H₁ i (fl i)) ^ 2 * (u i + c i) + (H₂ i (fe i)) ^ 2 * (v i + c i) +
    (ζ i * (fl i - FlMax i) - ε i * fl i) + (θ i * (fe i - FeMax i) - η i * fe i)
  let term (i : ι) (z : ℝ) : ℝ :=
    (1 - z) ^ 2 / (4 * (u i + c i)) + z ^ 2 / (4 * (v i + c i)) + (γ i * (z - 1) - β i * z)
  have hfn (t : ℝ) : offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c
      (Function.update x n t) fl fe β γ δ ε ζ η θ =
      (term n t - term n (x n)) + offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c
        x fl fe β γ δ ε ζ η θ := by
    simp only [offloadingLagrangian_apply, offloadingSurrogate_apply, offloadingUserSurrogate_eq]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ term i (Function.update x n t i))
      (Finset.mem_univ n)
    have hsplit' := Finset.add_sum_erase Finset.univ (fun i ↦ term i (x i)) (Finset.mem_univ n)
    have hsum_upd : ∑ i, term i (Function.update x n t i) =
        (term n t - term n (x n)) + ∑ i, term i (x i) := by
      have herase : ∑ i ∈ Finset.univ.erase n, term i (Function.update x n t i) =
          ∑ i ∈ Finset.univ.erase n, term i (x i) := Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [← hsplit, Function.update_self, herase]; linarith [hsplit']
    have hrewrite (z : ι → ℝ) : (∑ i, ((H₁ i (fl i)) ^ 2 * (u i + c i) +
        (1 - z i) ^ 2 / (4 * (u i + c i)) + (H₂ i (fe i)) ^ 2 * (v i + c i) +
        (z i) ^ 2 / (4 * (v i + c i)))) + (∑ i, (γ i * (z i - 1) - β i * z i)) +
        δ * ((∑ i, fe i) - FeCap) + (∑ i, (ζ i * (fl i - FlMax i) - ε i * fl i)) +
        (∑ i, (θ i * (fe i - FeMax i) - η i * fe i)) =
        (∑ i, term i (z i)) + (∑ i, rest i) + δ * ((∑ i, fe i) - FeCap) := by
      rw [show ∀ a b d e₁ e₂ : ℝ, a + b + d + e₁ + e₂ = (a + b + e₁ + e₂) + d from
        fun _ _ _ _ _ ↦ by ring]
      simp only [term, rest, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrewrite, hrewrite, hsum_upd]; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 / (4 * (u n + c n)))
      ((x n - 1) / (2 * (u n + c n))) (x n) := by
    have hd := ((((hasDerivAt_id' (x n)).const_sub 1).pow 2).div_const (4 * (u n + c n)))
    refine hd.congr_deriv ?_
    rw [show (4 : ℝ) * (u n + c n) = 2 * (2 * (u n + c n)) by ring, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (4 * (v n + c n)))
      (x n / (2 * (v n + c n))) (x n) := by
    have hd := (((hasDerivAt_id' (x n)).pow 2).div_const (4 * (v n + c n)))
    refine hd.congr_deriv ?_
    rw [show (4 : ℝ) * (v n + c n) = 2 * (2 * (v n + c n)) by ring, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]; ring
  have h3 : HasDerivAt (fun t : ℝ ↦ γ n * (t - 1) - β n * t) (-β n + γ n) (x n) := by
    have hd := (((hasDerivAt_id' (x n)).sub_const 1).const_mul (γ n)).sub
      ((hasDerivAt_id' (x n)).const_mul (β n))
    refine hd.congr_deriv ?_; ring
  have hterm : HasDerivAt (fun t ↦ term n t - term n (x n))
      (offloadingDerivX (u n) (v n) (c n) (x n) - β n + γ n) (x n) := by
    have ht := ((h1.add h2).add h3).sub_const (term n (x n))
    refine ht.congr_deriv ?_; rw [offloadingDerivX_apply]; ring
  simpa only [funext hfn] using hterm.add_const
    (offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x fl fe β γ δ ε ζ η θ)
/-- Coordinate partial derivative `\partial L / \partial f_n^l = Q_n(f_n^l) - \epsilon_n +
\zeta_n` of `offloadingLagrangian` (`\label{kktS}`, Eq. (17b)). -/
theorem hasDerivAt_offloadingLagrangian_fl [DecidableEq ι] {H₁ : ι → ℝ → ℝ} (H₂ : ι → ℝ → ℝ)
    (FeCap : ℝ) (FlMax FeMax u v c x fl fe β γ : ι → ℝ) (δ : ℝ) (ε ζ η θ : ι → ℝ) (n : ι)
    (hd : DifferentiableAt ℝ (H₁ n) (fl n)) :
    HasDerivAt (fun t ↦ offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x
        (Function.update fl n t) fe β γ δ ε ζ η θ)
      (offloadingDerivFl (H₁ n) (u n) (c n) (fl n) - ε n + ζ n) (fl n) := by
  let term (i : ι) (z : ℝ) : ℝ :=
    (H₁ i z) ^ 2 * (u i + c i) + (ζ i * (z - FlMax i) - ε i * z)
  let rest (i : ι) : ℝ := (1 - x i) ^ 2 / (4 * (u i + c i)) + (H₂ i (fe i)) ^ 2 * (v i + c i) +
    (x i) ^ 2 / (4 * (v i + c i)) + (γ i * (x i - 1) - β i * x i) +
    (θ i * (fe i - FeMax i) - η i * fe i)
  have hfn (t : ℝ) : offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x
      (Function.update fl n t) fe β γ δ ε ζ η θ =
      (term n t - term n (fl n)) + offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x
        fl fe β γ δ ε ζ η θ := by
    simp only [offloadingLagrangian_apply, offloadingSurrogate_apply, offloadingUserSurrogate_eq]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ term i (Function.update fl n t i))
      (Finset.mem_univ n)
    have hsplit' := Finset.add_sum_erase Finset.univ (fun i ↦ term i (fl i)) (Finset.mem_univ n)
    have hsum_upd : ∑ i, term i (Function.update fl n t i) =
        (term n t - term n (fl n)) + ∑ i, term i (fl i) := by
      have herase : ∑ i ∈ Finset.univ.erase n, term i (Function.update fl n t i) =
          ∑ i ∈ Finset.univ.erase n, term i (fl i) := Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [← hsplit, Function.update_self, herase]; linarith [hsplit']
    have hrewrite (z : ι → ℝ) : (∑ i, ((H₁ i (z i)) ^ 2 * (u i + c i) +
        (1 - x i) ^ 2 / (4 * (u i + c i)) + (H₂ i (fe i)) ^ 2 * (v i + c i) +
        (x i) ^ 2 / (4 * (v i + c i)))) + (∑ i, (γ i * (x i - 1) - β i * x i)) +
        δ * ((∑ i, fe i) - FeCap) + (∑ i, (ζ i * (z i - FlMax i) - ε i * z i)) +
        (∑ i, (θ i * (fe i - FeMax i) - η i * fe i)) =
        (∑ i, term i (z i)) + (∑ i, rest i) + δ * ((∑ i, fe i) - FeCap) := by
      rw [show ∀ a b d e₁ e₂ : ℝ, a + b + d + e₁ + e₂ = (a + b + e₁ + e₂) + d from
        fun _ _ _ _ _ ↦ by ring]
      simp only [term, rest, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrewrite, hrewrite, hsum_upd]; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (H₁ n t) ^ 2 * (u n + c n))
      (2 * H₁ n (fl n) * deriv (H₁ n) (fl n) * (u n + c n)) (fl n) :=
    ((hd.hasDerivAt.pow 2).mul_const (u n + c n)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ ζ n * (t - FlMax n) - ε n * t) (-ε n + ζ n) (fl n) :=
    ((((hasDerivAt_id' (fl n)).sub_const (FlMax n)).const_mul (ζ n)).sub
      ((hasDerivAt_id' (fl n)).const_mul (ε n))).congr_deriv (by ring)
  have hterm : HasDerivAt (fun t ↦ term n t - term n (fl n))
      (offloadingDerivFl (H₁ n) (u n) (c n) (fl n) - ε n + ζ n) (fl n) :=
    ((h1.add h2).sub_const (term n (fl n))).congr_deriv
      (by rw [offloadingDerivFl_apply]; ring)
  simpa only [funext hfn] using hterm.add_const
    (offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x fl fe β γ δ ε ζ η θ)
/-- Coordinate partial derivative `\partial L / \partial f_n^e = R_n(f_n^e, \delta) - \eta_n +
\theta_n` of `offloadingLagrangian` (`\label{kktS}`, Eq. (17c)). -/
theorem hasDerivAt_offloadingLagrangian_fe [DecidableEq ι] (H₁ : ι → ℝ → ℝ) {H₂ : ι → ℝ → ℝ}
    (FeCap : ℝ) (FlMax FeMax u v c x fl fe β γ : ι → ℝ) (δ : ℝ) (ε ζ η θ : ι → ℝ) (n : ι)
    (hd : DifferentiableAt ℝ (H₂ n) (fe n)) :
    HasDerivAt (fun t ↦ offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x fl
        (Function.update fe n t) β γ δ ε ζ η θ)
      (offloadingDerivFe (H₂ n) (v n) (c n) (fe n) δ - η n + θ n) (fe n) := by
  let term (i : ι) (z : ℝ) : ℝ :=
    (H₂ i z) ^ 2 * (v i + c i) + δ * z + (θ i * (z - FeMax i) - η i * z)
  let rest (i : ι) : ℝ := (H₁ i (fl i)) ^ 2 * (u i + c i) +
    (1 - x i) ^ 2 / (4 * (u i + c i)) + (x i) ^ 2 / (4 * (v i + c i)) +
    (γ i * (x i - 1) - β i * x i) + (ζ i * (fl i - FlMax i) - ε i * fl i)
  have hfn (t : ℝ) : offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x fl
      (Function.update fe n t) β γ δ ε ζ η θ =
      (term n t - term n (fe n)) + offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x fl
        fe β γ δ ε ζ η θ := by
    simp only [offloadingLagrangian_apply, offloadingSurrogate_apply, offloadingUserSurrogate_eq]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ term i (Function.update fe n t i))
      (Finset.mem_univ n)
    have hsplit' := Finset.add_sum_erase Finset.univ (fun i ↦ term i (fe i)) (Finset.mem_univ n)
    have hsum_upd : ∑ i, term i (Function.update fe n t i) =
        (term n t - term n (fe n)) + ∑ i, term i (fe i) := by
      have herase : ∑ i ∈ Finset.univ.erase n, term i (Function.update fe n t i) =
          ∑ i ∈ Finset.univ.erase n, term i (fe i) := Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [← hsplit, Function.update_self, herase]; linarith [hsplit']
    have hrewrite (z : ι → ℝ) : (∑ i, ((H₁ i (fl i)) ^ 2 * (u i + c i) +
        (1 - x i) ^ 2 / (4 * (u i + c i)) + (H₂ i (z i)) ^ 2 * (v i + c i) +
        (x i) ^ 2 / (4 * (v i + c i)))) + (∑ i, (γ i * (x i - 1) - β i * x i)) +
        δ * ((∑ i, z i) - FeCap) + (∑ i, (ζ i * (fl i - FlMax i) - ε i * fl i)) +
        (∑ i, (θ i * (z i - FeMax i) - η i * z i)) =
        (∑ i, term i (z i)) + (∑ i, rest i) - δ * FeCap := by
      rw [mul_sub, Finset.mul_sum, show ∀ a b d₁ d₂ e₁ e₂ : ℝ,
        a + b + (d₁ - d₂) + e₁ + e₂ = (a + b + d₁ + e₁ + e₂) - d₂ from
        fun _ _ _ _ _ _ ↦ by ring]
      simp only [term, rest, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrewrite, hrewrite, hsum_upd]; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (H₂ n t) ^ 2 * (v n + c n))
      (2 * H₂ n (fe n) * deriv (H₂ n) (fe n) * (v n + c n)) (fe n) :=
    ((hd.hasDerivAt.pow 2).mul_const (v n + c n)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ δ * t) δ (fe n) := by
    simpa using (hasDerivAt_id' (fe n)).const_mul δ
  have h3 : HasDerivAt (fun t : ℝ ↦ θ n * (t - FeMax n) - η n * t) (-η n + θ n) (fe n) := by
    have hd3 := (((hasDerivAt_id' (fe n)).sub_const (FeMax n)).const_mul (θ n)).sub
      ((hasDerivAt_id' (fe n)).const_mul (η n))
    refine hd3.congr_deriv ?_; ring
  have hterm : HasDerivAt (fun t ↦ term n t - term n (fe n))
      (offloadingDerivFe (H₂ n) (v n) (c n) (fe n) δ - η n + θ n) (fe n) := by
    have ht := ((h1.fun_add h2).fun_add h3).sub_const (term n (fe n))
    refine ht.congr_deriv ?_; rw [offloadingDerivFe_apply]; ring
  simpa only [funext hfn] using hterm.add_const
    (offloadingLagrangian H₁ H₂ FeCap FlMax FeMax u v c x fl fe β γ δ ε ζ η θ)
private lemma sq_convexOn_deriv_mul_sub_le {S : Set ℝ} {H : ℝ → ℝ} {s a b : ℝ}
    (hH : ConvexOn ℝ S H) (hH0 : ∀ z ∈ S, 0 ≤ H z) (hs : 0 ≤ s) (ha : a ∈ S) (hb : b ∈ S)
    (hd : DifferentiableAt ℝ H a) :
    (2 * H a * deriv H a * s) * (b - a) ≤ (H b) ^ 2 * s - (H a) ^ 2 * s := by
  have hc := ((convexOn_sq_of_convexOn_nonneg hH hH0).smul hs).congr
    (g := fun z ↦ (H z) ^ 2 * s) fun _ _ ↦ by simp [smul_eq_mul]; ring
  have hd_sq : HasDerivAt (fun z ↦ (H z) ^ 2 * s) (2 * H a * deriv H a * s) a :=
    ((hd.hasDerivAt.pow 2).mul_const s).congr_deriv (by ring)
  rw [← hd_sq.deriv]; rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hsl := hc.deriv_le_slope ha hb hlt hd_sq.differentiableAt
    rw [slope_def_field] at hsl; exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hsl
  · simp
  · have hsl := hc.slope_le_deriv hb ha hgt hd_sq.differentiableAt
    rw [slope_def_field] at hsl; linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp hsl]
private lemma monotone_deriv_sq_mul {H : ℝ → ℝ} {s : ℝ} (hH : ConvexOn ℝ univ H)
    (hH0 : ∀ z, 0 ≤ H z) (hd : Differentiable ℝ H) (hs : 0 ≤ s) :
    Monotone (fun z ↦ 2 * H z * deriv H z * s) := fun a b hab ↦ by
  rcases hab.eq_or_lt with rfl | hlt; · exact le_rfl
  have h1 := sq_convexOn_deriv_mul_sub_le hH (fun z _ ↦ hH0 z) hs trivial trivial (hd a) (b := b)
  have h2 := sq_convexOn_deriv_mul_sub_le hH (fun z _ ↦ hH0 z) hs trivial trivial (hd b) (b := a)
  have hmul : (2 * H a * deriv H a * s - 2 * H b * deriv H b * s) * (b - a) ≤ 0 :=
    (show (2 * H a * deriv H a * s - 2 * H b * deriv H b * s) * (b - a) =
      (2 * H a * deriv H a * s) * (b - a) + (2 * H b * deriv H b * s) * (a - b) by ring).trans_le
      ((add_le_add h1 h2).trans_eq (by ring))
  by_contra h; push Not at h; linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hlt)]
private lemma compl_slack_box_nonneg {β γ z zS U : ℝ} (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ)
    (hβc : β * (-zS) = 0) (hγc : γ * (zS - U) = 0) (hz : z ∈ Icc 0 U) : 0 ≤ (β - γ) * (z - zS) := by
  rw [show (β - γ) * (z - zS) = β * z + γ * (U - z) + β * (-zS) + γ * (zS - U) by ring,
    hβc, hγc, add_zero, add_zero]; have := hz.1; have := sub_nonneg.mpr hz.2; positivity

/-- Global optimality of any `IsOffloadingKKT` point on `offloadingBoxFeasibleSet` intersected
with convex non-negative frequency domains `S₁, S₂`. -/
theorem IsOffloadingKKT.isMinOn_offloadingSurrogate {H₁ H₂ : ι → ℝ → ℝ} {FeCap : ℝ}
    {FlMax FeMax u v c xS flS feS β γ : ι → ℝ} {δ : ℝ} {ε ζ η θ : ι → ℝ} {S₁ S₂ : ι → Set ℝ}
    (hk : IsOffloadingKKT H₁ H₂ FeCap FlMax FeMax u v c xS flS feS β γ δ ε ζ η θ)
    (hu : ∀ n, 0 < u n + c n) (hv : ∀ n, 0 < v n + c n) (hH₁ : ∀ n, ConvexOn ℝ (S₁ n) (H₁ n))
    (hH₁0 : ∀ n, ∀ z ∈ S₁ n, 0 ≤ H₁ n z) (hH₂ : ∀ n, ConvexOn ℝ (S₂ n) (H₂ n))
    (hH₂0 : ∀ n, ∀ z ∈ S₂ n, 0 ≤ H₂ n z) (hflS : ∀ n, flS n ∈ S₁ n) (hfeS : ∀ n, feS n ∈ S₂ n)
    (hd₁ : ∀ n, DifferentiableAt ℝ (H₁ n) (flS n)) (hd₂ : ∀ n, DifferentiableAt ℝ (H₂ n) (feS n)) :
    IsMinOn (fun p ↦ offloadingSurrogate H₁ H₂ p.1 p.2.1 p.2.2 u v c)
      {p ∈ offloadingBoxFeasibleSet FeCap FlMax FeMax |
        (∀ n, p.2.1 n ∈ S₁ n) ∧ (∀ n, p.2.2 n ∈ S₂ n)} (xS, flS, feS) := by
  rcases hk with ⟨hN, hCδ, hδ0, _⟩; rintro ⟨x, fl, fe⟩ ⟨⟨hx, hcap, hfl, hfe⟩, hfl_m, hfe_m⟩
  change offloadingSurrogate H₁ H₂ xS flS feS u v c ≤ offloadingSurrogate H₁ H₂ x fl fe u v c
  have hlow : (-δ) * ((∑ n, fe n) - ∑ n, feS n) ≤
      offloadingSurrogate H₁ H₂ x fl fe u v c - offloadingSurrogate H₁ H₂ xS flS feS u v c := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, offloadingSurrogate_apply,
      offloadingSurrogate_apply, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun n _ ↦ ?_
    obtain ⟨hSx, hSfl, hSfe, hCx1, hCx2, hCl1, hCl2, hCe1, hCe2, hb0, hg0, he0, hz0, hh0, ht0⟩ :=
      hN n
    have hx_n := (show offloadingDerivX (u n) (v n) (c n) (xS n) = β n - γ n by linarith) ▸
      compl_slack_box_nonneg hb0 hg0 hCx1 hCx2 (hx n)
    have hfl_n := (show offloadingDerivFl (H₁ n) (u n) (c n) (flS n) = ε n - ζ n by linarith) ▸
      compl_slack_box_nonneg he0 hz0 hCl1 hCl2 (hfl n)
    have hfe_n := compl_slack_box_nonneg hh0 ht0 hCe1 hCe2 (hfe n)
    have h1 : offloadingDerivX (u n) (v n) (c n) (xS n) * (x n - xS n) ≤
        ((1 - x n) ^ 2 / (4 * (u n + c n)) + (x n) ^ 2 / (4 * (v n + c n))) -
          ((1 - xS n) ^ 2 / (4 * (u n + c n)) + (xS n) ^ 2 / (4 * (v n + c n))) := by
      rw [offloadingDerivX_apply, ← sub_nonneg]; have hun := (hu n).ne'; have hvn := (hv n).ne'
      convert (show 0 ≤ (x n - xS n) ^ 2 / (4 * (u n + c n)) + (x n - xS n) ^ 2 /
          (4 * (v n + c n)) by have := hu n; have := hv n; positivity) using 1
      field_simp [hun, hvn]; ring
    have h2 := sq_convexOn_deriv_mul_sub_le (hH₁ n) (hH₁0 n) (hu n).le (hflS n) (hfl_m n) (hd₁ n)
    have h3 := sq_convexOn_deriv_mul_sub_le (hH₂ n) (hH₂0 n) (hv n).le (hfeS n) (hfe_m n) (hd₂ n)
    rw [offloadingDerivFe_apply] at hSfe; rw [offloadingDerivFl_apply] at hfl_n
    have h4 : (2 * H₂ n (feS n) * deriv (H₂ n) (feS n) * (v n + c n)) * (fe n - feS n) =
        (η n - θ n) * (fe n - feS n) + (-δ) * (fe n - feS n) := by
      rw [show 2 * H₂ n (feS n) * deriv (H₂ n) (feS n) * (v n + c n) = η n - θ n - δ by linarith]
      ring
    rw [offloadingUserSurrogate_eq, offloadingUserSurrogate_eq]; linarith
  linarith [mul_nonneg hδ0 (sub_nonneg.mpr hcap), hCδ, show (-δ) * ((∑ n, fe n) - ∑ n, feS n) =
    δ * (FeCap - ∑ n, fe n) + δ * ((∑ n, feS n) - FeCap) by ring]

/-- Clamping projection `max (min x U) 0` onto `[0, U]`. -/
def clampInterval (x U : ℝ) : ℝ := max (min x U) 0
theorem clampInterval_def : clampInterval = fun x U ↦ max (min x U) 0 := by rfl
@[simp, grind =] theorem clampInterval_apply (x U) : clampInterval x U = max (min x U) 0 := by rfl
/-- Three-case box KKT projection for any monotone `D` with unconstrained root `D xTilde = 0`. -/
theorem clampInterval_kkt_of_monotone_root {D : ℝ → ℝ} {xTilde U : ℝ} (hU : 0 ≤ U)
    (hMono : Monotone D) (hRoot : D xTilde = 0) : clampInterval xTilde U ∈ Icc 0 U ∧
      0 ≤ max (D 0) 0 ∧ 0 ≤ -min (D U) 0 ∧
      D (clampInterval xTilde U) - max (D 0) 0 + (-min (D U) 0) = 0 ∧
      max (D 0) 0 * (-clampInterval xTilde U) = 0 ∧
      (-min (D U) 0) * (clampInterval xTilde U - U) = 0 := by
  have hLow (x : ℝ) (hx : x ≤ xTilde) : D x ≤ 0 := (hMono hx).trans_eq hRoot
  have hHigh (x : ℝ) (hx : xTilde ≤ x) : 0 ≤ D x := hRoot.symm.trans_le (hMono hx)
  refine ⟨⟨le_max_right _ _, max_le (min_le_right _ _) hU⟩, le_max_right _ _,
    neg_nonneg.mpr (min_le_right _ _), ?_⟩
  by_cases h1 : U ≤ xTilde
  · rw [clampInterval_apply, min_eq_right h1, max_eq_left hU, max_eq_right (hLow 0 (hU.trans h1)),
      min_eq_left (hLow U h1)]; exact ⟨by ring, by ring, by ring⟩
  · push Not at h1; by_cases h3 : xTilde ≤ 0
    · rw [clampInterval_apply, min_eq_left h1.le, max_eq_right h3, max_eq_left (hHigh 0 h3),
        min_eq_right (hHigh U (h3.trans hU))]; exact ⟨by ring, by ring, by ring⟩
    · push Not at h3; rw [clampInterval_apply, min_eq_left h1.le, max_eq_left h3.le, hRoot,
        max_eq_right (hLow 0 h3.le), min_eq_right (hHigh U h1.le)]
      exact ⟨by ring, by ring, by ring⟩
private lemma monotone_offloadingDerivX {u v c : ℝ} (hu : 0 < u + c) (hv : 0 < v + c) :
    Monotone (offloadingDerivX u v c) := fun _ _ hle ↦ by
  rw [offloadingDerivX_apply, offloadingDerivX_apply]
  exact add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity))
    (div_le_div_of_nonneg_right hle (by positivity))
/-- Clamped KKT optimality for convex differentiable non-negative factors and `δStar` rule. -/
theorem isOffloadingKKT_and_isMinOn_of_roots {H₁ H₂ : ι → ℝ → ℝ} {FeCap : ℝ}
    {FlMax FeMax u v c xTilde flTilde : ι → ℝ} {feHat : ι → ℝ → ℝ} {δStar : ℝ}
    (hu : ∀ n, 0 < u n + c n) (hv : ∀ n, 0 < v n + c n) (hFlMax : ∀ n, 0 ≤ FlMax n)
    (hFeMax : ∀ n, 0 ≤ FeMax n) (hH₁ : ∀ n, ConvexOn ℝ univ (H₁ n)) (hH₁0 : ∀ n z, 0 ≤ H₁ n z)
    (hH₂ : ∀ n, ConvexOn ℝ univ (H₂ n)) (hH₂0 : ∀ n z, 0 ≤ H₂ n z)
    (hd₁ : ∀ n, Differentiable ℝ (H₁ n)) (hd₂ : ∀ n, Differentiable ℝ (H₂ n))
    (hxRoot : ∀ n, offloadingDerivX (u n) (v n) (c n) (xTilde n) = 0)
    (hflRoot : ∀ n, offloadingDerivFl (H₁ n) (u n) (c n) (flTilde n) = 0)
    (hfeRoot : ∀ n, offloadingDerivFe (H₂ n) (v n) (c n) (feHat n δStar) δStar = 0)
    (hδRule : (∑ n, clampInterval (feHat n 0) (FeMax n) ≤ FeCap ∧ δStar = 0) ∨
      (FeCap < ∑ n, clampInterval (feHat n 0) (FeMax n) ∧ 0 ≤ δStar ∧
        ∑ n, clampInterval (feHat n δStar) (FeMax n) = FeCap)) :
    let xS := fun n ↦ clampInterval (xTilde n) 1
    let flS := fun n ↦ clampInterval (flTilde n) (FlMax n)
    let feS := fun n ↦ clampInterval (feHat n δStar) (FeMax n)
    (∃ βS γS εS ζS ηS θS, IsOffloadingKKT H₁ H₂ FeCap FlMax FeMax u v c xS flS feS βS γS δStar εS
      ζS ηS θS) ∧ IsMinOn (fun p ↦ offloadingSurrogate H₁ H₂ p.1 p.2.1 p.2.2 u v c)
        (offloadingBoxFeasibleSet FeCap FlMax FeMax) (xS, flS, feS) := by
  intro xS flS feS
  have hxK (n : ι) := clampInterval_kkt_of_monotone_root zero_le_one
    (monotone_offloadingDerivX (hu n) (hv n)) (hxRoot n)
  have hflK (n : ι) := clampInterval_kkt_of_monotone_root (hFlMax n)
    (monotone_deriv_sq_mul (hH₁ n) (hH₁0 n) (hd₁ n) (hu n).le) (hflRoot n)
  have hfeK (n : ι) := clampInterval_kkt_of_monotone_root
    (D := fun z ↦ offloadingDerivFe (H₂ n) (v n) (c n) z δStar) (hFeMax n) (fun _ _ hab ↦ by
      simp only [offloadingDerivFe_apply]; linarith
        [monotone_deriv_sq_mul (hH₂ n) (hH₂0 n) (hd₂ n) (hv n).le hab]) (hfeRoot n)
  have hδF : 0 ≤ δStar ∧ ∑ n, feS n ≤ FeCap ∧ δStar * ((∑ n, feS n) - FeCap) = 0 := by
    rcases hδRule with ⟨h, rfl⟩ | ⟨_, h0, hEq⟩
    · exact ⟨le_rfl, h, by ring⟩
    · exact ⟨h0, hEq.le, by rw [show ∑ n, feS n = FeCap from hEq]; ring⟩
  have hkkt : IsOffloadingKKT H₁ H₂ FeCap FlMax FeMax u v c xS flS feS
      (fun n ↦ max (offloadingDerivX (u n) (v n) (c n) 0) 0)
      (fun n ↦ -min (offloadingDerivX (u n) (v n) (c n) 1) 0) δStar
      (fun n ↦ max (offloadingDerivFl (H₁ n) (u n) (c n) 0) 0)
      (fun n ↦ -min (offloadingDerivFl (H₁ n) (u n) (c n) (FlMax n)) 0)
      (fun n ↦ max (offloadingDerivFe (H₂ n) (v n) (c n) 0 δStar) 0)
      (fun n ↦ -min (offloadingDerivFe (H₂ n) (v n) (c n) (FeMax n) δStar) 0) :=
    ⟨fun n ↦ ⟨(hxK n).2.2.2.1, (hflK n).2.2.2.1, (hfeK n).2.2.2.1, (hxK n).2.2.2.2.1,
      (hxK n).2.2.2.2.2, (hflK n).2.2.2.2.1, (hflK n).2.2.2.2.2, (hfeK n).2.2.2.2.1,
      (hfeK n).2.2.2.2.2, (hxK n).2.1, (hxK n).2.2.1, (hflK n).2.1, (hflK n).2.2.1,
      (hfeK n).2.1, (hfeK n).2.2.1⟩, hδF.2.2, hδF.1,
      ⟨fun n ↦ (hxK n).1, hδF.2.1, fun n ↦ (hflK n).1, fun n ↦ (hfeK n).1⟩⟩
  exact ⟨⟨_, _, _, _, _, _, hkkt⟩, fun _ hp ↦ hkkt.isMinOn_offloadingSurrogate (S₁ := fun _ ↦ univ)
    (S₂ := fun _ ↦ univ) hu hv hH₁ (fun n z _ ↦ hH₁0 n z) hH₂ (fun n z _ ↦ hH₂0 n z)
    (fun _ ↦ trivial) (fun _ ↦ trivial) (fun n ↦ hd₁ n _) (fun n ↦ hd₂ n _)
    ⟨hp, fun _ ↦ trivial, fun _ ↦ trivial⟩⟩

/-- Closed-form unconstrained stationary offloading ratio `(v + c) / ((u + c) + (v + c))`. -/
noncomputable def offloadingUnconstrainedX (u v c : ℝ) : ℝ := (v + c) / ((u + c) + (v + c))
theorem offloadingUnconstrainedX_def :
    offloadingUnconstrainedX = fun u v c ↦ (v + c) / ((u + c) + (v + c)) := by rfl
@[simp, grind =] theorem offloadingUnconstrainedX_apply (u v c) :
    offloadingUnconstrainedX u v c = (v + c) / ((u + c) + (v + c)) := by rfl
/-- Unconstrained root `offloadingUnconstrainedX u v c ∈ (0, 1)` of `offloadingDerivX`. -/
theorem offloadingUnconstrainedX_mem_Ioo_and_deriv_eq_zero {u v c : ℝ} (hu : 0 < u + c)
    (hv : 0 < v + c) : offloadingUnconstrainedX u v c ∈ Ioo 0 1 ∧
      offloadingDerivX u v c (offloadingUnconstrainedX u v c) = 0 := by
  have hd : 0 < (u + c) + (v + c) := by linarith
  refine ⟨⟨by rw [offloadingUnconstrainedX_apply]; positivity,
    by rw [offloadingUnconstrainedX_apply, div_lt_one hd]; linarith⟩, ?_⟩
  rw [offloadingDerivX_apply, offloadingUnconstrainedX_apply]; field_simp [hu.ne', hv.ne', hd.ne']
  ring
/-- Closed-form unconstrained stationary frequency `(w₁ / (2 * w₂ * k)) ^ (1 / 3)`. -/
noncomputable def mecUnconstrainedFreq (w₁ w₂ k : ℝ) : ℝ := (w₁ / (2 * w₂ * k)) ^ ((1 : ℝ) / 3)
theorem mecUnconstrainedFreq_def :
    mecUnconstrainedFreq = fun w₁ w₂ k ↦ (w₁ / (2 * w₂ * k)) ^ ((1 : ℝ) / 3) := by rfl
@[simp, grind =] theorem mecUnconstrainedFreq_apply (w₁ w₂ k) :
    mecUnconstrainedFreq w₁ w₂ k = (w₁ / (2 * w₂ * k)) ^ ((1 : ℝ) / 3) := by rfl
/-- Positive root of `offloadingDerivFe (mecCostFactor C q w₁ w₂ k) v c · δ = 0`. -/
noncomputable def mecEdgeRoot (C q w₁ w₂ k v c δ : ℝ) : ℝ :=
  let b := w₁ * w₂ * k + δ / (2 * (v + c) * (C * q) ^ 2)
  (2 * w₁ ^ 2 / (b + Real.sqrt (b ^ 2 + 8 * (w₁ * w₂ * k) ^ 2))) ^ ((1 : ℝ) / 3)
theorem mecEdgeRoot_def : mecEdgeRoot = fun C q w₁ w₂ k v c δ ↦
    let b := w₁ * w₂ * k + δ / (2 * (v + c) * (C * q) ^ 2)
    (2 * w₁ ^ 2 / (b + Real.sqrt (b ^ 2 + 8 * (w₁ * w₂ * k) ^ 2))) ^ ((1 : ℝ) / 3) := by rfl
@[simp, grind =] theorem mecEdgeRoot_apply (C q w₁ w₂ k v c δ) : mecEdgeRoot C q w₁ w₂ k v c δ =
    let b := w₁ * w₂ * k + δ / (2 * (v + c) * (C * q) ^ 2)
    (2 * w₁ ^ 2 / (b + Real.sqrt (b ^ 2 + 8 * (w₁ * w₂ * k) ^ 2))) ^ ((1 : ℝ) / 3) := by rfl
private lemma offloadingDerivFe_mecCostFactor_eq {C q w₁ w₂ k v c f δ : ℝ} (hf : f ≠ 0) :
    offloadingDerivFe (mecCostFactor C q w₁ w₂ k) v c f δ = 2 * (v + c) * (C * q) ^ 2 *
      (-w₁ ^ 2 / f ^ 3 + w₁ * w₂ * k + 2 * w₂ ^ 2 * k ^ 2 * f ^ 3) + δ := by
  rw [offloadingDerivFe_apply, mecCostFactor_apply, deriv_mecCostFactor _ _ _ _ _ hf]
  field_simp [hf]; ring
/-- Strict monotonicity of `offloadingDerivFe (mecCostFactor C q w₁ w₂ k) v c · δ` on `(0, ∞)`. -/
theorem strictMonoOn_offloadingDerivFe_mecCostFactor {C q w₁ w₂ k v c δ : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hw₁ : 0 < w₁) (hv : 0 < v + c) :
    StrictMonoOn (fun f ↦ offloadingDerivFe (mecCostFactor C q w₁ w₂ k) v c f δ) (Ioi 0) :=
  fun f₁ hf₁ f₂ hf₂ hlt ↦ by
  simp only [mem_Ioi] at hf₁ hf₂; dsimp only
  rw [offloadingDerivFe_mecCostFactor_eq hf₁.ne', offloadingDerivFe_mecCostFactor_eq hf₂.ne']
  have hc : f₁ ^ 3 < f₂ ^ 3 := pow_lt_pow_left₀ hlt hf₁.le (by norm_num)
  have hi : -w₁ ^ 2 / f₁ ^ 3 < -w₁ ^ 2 / f₂ ^ 3 := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left (sq_pos_of_pos hw₁) (pow_pos hf₁ 3) hc
  have hl := mul_le_mul_of_nonneg_left hc.le (by positivity : 0 ≤ 2 * w₂ ^ 2 * k ^ 2)
  linarith [mul_lt_mul_of_pos_left (show -w₁ ^ 2 / f₁ ^ 3 + w₁ * w₂ * k +
    2 * w₂ ^ 2 * k ^ 2 * f₁ ^ 3 < -w₁ ^ 2 / f₂ ^ 3 + w₁ * w₂ * k +
    2 * w₂ ^ 2 * k ^ 2 * f₂ ^ 3 by linarith) (by positivity : 0 < 2 * (v + c) * (C * q) ^ 2)]
private lemma quad_denom_pos {p : ℝ} (b : ℝ) (hp : 0 < p) : 0 < b + Real.sqrt (b ^ 2 + p) := by
  have h := sq_lt_sq.mp (show (-b) ^ 2 < (Real.sqrt (b ^ 2 + p)) ^ 2 by
    rw [Real.sq_sqrt (by positivity)]; linarith)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h; linarith [le_abs_self (-b)]

section MECRootProps
variable {C q w₁ w₂ k v c : ℝ}
/-- Unique positive root of `offloadingDerivFe (mecCostFactor C q w₁ w₂ k) v c · δ = 0`. -/
theorem existsUnique_pos_offloadingDerivFe_mecCostFactor (δ : ℝ)
    (hC : 0 < C) (hq : 0 < q) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hk : 0 < k) (hv : 0 < v + c) :
    0 < mecEdgeRoot C q w₁ w₂ k v c δ ∧
      offloadingDerivFe (mecCostFactor C q w₁ w₂ k) v c (mecEdgeRoot C q w₁ w₂ k v c δ) δ = 0 ∧
      ∃! f : ℝ, 0 < f ∧ offloadingDerivFe (mecCostFactor C q w₁ w₂ k) v c f δ = 0 := by
  set m := 2 * (v + c) * (C * q) ^ 2; have hm : 0 < m := by positivity
  set b := w₁ * w₂ * k + δ / m; set disc := Real.sqrt (b ^ 2 + 8 * (w₁ * w₂ * k) ^ 2)
  have hden : 0 < b + disc := quad_denom_pos b (by positivity)
  have hd_sq : disc ^ 2 = b ^ 2 + 8 * (w₁ * w₂ * k) ^ 2 := Real.sq_sqrt (by positivity)
  set z := 2 * w₁ ^ 2 / (b + disc); have hz_pos : 0 < z := div_pos (by positivity) hden
  have hz_q : 2 * w₂ ^ 2 * k ^ 2 * z ^ 2 + b * z - w₁ ^ 2 = 0 := by
    dsimp only [z]; field_simp [hden.ne']; nlinarith [hd_sq, sq_pos_of_pos hw₁]
  have hf_pos : 0 < mecEdgeRoot C q w₁ w₂ k v c δ := Real.rpow_pos_of_pos hz_pos _
  have hf_cube : (mecEdgeRoot C q w₁ w₂ k v c δ) ^ 3 = z := by
    change (z ^ ((1 : ℝ) / 3)) ^ 3 = z
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
  have hroot : offloadingDerivFe (mecCostFactor C q w₁ w₂ k) v c (mecEdgeRoot C q w₁ w₂ k v c δ)
      δ = 0 := by
    rw [offloadingDerivFe_mecCostFactor_eq hf_pos.ne', hf_cube]
    change m * (-w₁ ^ 2 / z + w₁ * w₂ * k + 2 * w₂ ^ 2 * k ^ 2 * z) + δ = 0
    rw [show m * (-w₁ ^ 2 / z + w₁ * w₂ * k + 2 * w₂ ^ 2 * k ^ 2 * z) + δ =
      m * (2 * w₂ ^ 2 * k ^ 2 * z ^ 2 + b * z - w₁ ^ 2) / z by
      dsimp only [b]; field_simp [hm.ne', hz_pos.ne']; ring, hz_q, mul_zero, zero_div]
  exact ⟨hf_pos, hroot, mecEdgeRoot C q w₁ w₂ k v c δ, ⟨hf_pos, hroot⟩, fun f ⟨hf0, hf_z⟩ ↦
    (strictMonoOn_offloadingDerivFe_mecCostFactor hC hq hw₁ hv).injOn hf0 hf_pos
      (hf_z.trans hroot.symm)⟩
/-- At `δ = 0`, `mecEdgeRoot` reduces to `mecUnconstrainedFreq w₁ w₂ k`. -/
theorem mecEdgeRoot_zero_eq (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hk : 0 < k) :
    mecEdgeRoot C q w₁ w₂ k v c 0 = mecUnconstrainedFreq w₁ w₂ k := by
  rw [mecEdgeRoot_apply, mecUnconstrainedFreq_apply]; dsimp only
  rw [zero_div, add_zero, show (w₁ * w₂ * k) ^ 2 + 8 * (w₁ * w₂ * k) ^ 2 =
    (3 * (w₁ * w₂ * k)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  congr 1; field_simp [hw₁.ne', hw₂.ne', hk.ne']; ring
/-- Unique positive stationary root of `offloadingDerivFl (mecCostFactor C q w₁ w₂ k) v c`. -/
theorem existsUnique_pos_offloadingDerivFl_mecCostFactor (hC : 0 < C) (hq : 0 < q) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hk : 0 < k) (hv : 0 < v + c) : 0 < mecUnconstrainedFreq w₁ w₂ k ∧
      offloadingDerivFl (mecCostFactor C q w₁ w₂ k) v c (mecUnconstrainedFreq w₁ w₂ k) = 0 ∧
      ∃! f : ℝ, 0 < f ∧ offloadingDerivFl (mecCostFactor C q w₁ w₂ k) v c f = 0 := by
  have h := existsUnique_pos_offloadingDerivFe_mecCostFactor 0 hC hq hw₁ hw₂ hk hv
  rw [mecEdgeRoot_zero_eq hw₁ hw₂ hk] at h
  simp_rw [offloadingDerivFe_apply, add_zero, ← offloadingDerivFl_apply] at h; exact h
/-- Continuity of `δ ↦ min (mecEdgeRoot C q w₁ w₂ k v c δ) FeMax` on `ℝ`. -/
theorem continuous_clamped_mecEdgeRoot (C q v c FeMax : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hk : 0 < k) : Continuous (fun δ ↦ min (mecEdgeRoot C q w₁ w₂ k v c δ) FeMax) := by
  let bFn : ℝ → ℝ := fun δ ↦ w₁ * w₂ * k + δ / (2 * (v + c) * (C * q) ^ 2)
  have hb : Continuous bFn := continuous_const.add (continuous_id.div_const _)
  exact (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp
    (continuous_const.div (hb.add (Real.continuous_sqrt.comp ((hb.pow 2).add continuous_const)))
      fun δ ↦ (quad_denom_pos (bFn δ) (by positivity)).ne')).min continuous_const)
/-- Antitonicity of `δ ↦ min (mecEdgeRoot C q w₁ w₂ k v c δ) FeMax` on `[0, ∞)`. -/
theorem antitoneOn_clamped_mecEdgeRoot (FeMax : ℝ) (hC : 0 < C) (hq : 0 < q) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hk : 0 < k) (hv : 0 < v + c) :
    AntitoneOn (fun δ ↦ min (mecEdgeRoot C q w₁ w₂ k v c δ) FeMax) (Ici 0) :=
  fun δ₁ _ δ₂ _ hle ↦ min_le_min_right FeMax <| by
    by_contra hlt; push Not at hlt
    obtain ⟨hf₁, h₁, _⟩ := existsUnique_pos_offloadingDerivFe_mecCostFactor δ₁ hC hq hw₁ hw₂ hk hv
    obtain ⟨hf₂, h₂, _⟩ := existsUnique_pos_offloadingDerivFe_mecCostFactor δ₂ hC hq hw₁ hw₂ hk hv
    have hm := strictMonoOn_offloadingDerivFe_mecCostFactor (k := k) (w₂ := w₂) (δ := δ₁) hC hq hw₁
      hv hf₁ hf₂ hlt
    dsimp only at hm; rw [h₁] at hm; rw [offloadingDerivFe_apply] at hm h₂; linarith
/-- Limit `min (mecEdgeRoot C q w₁ w₂ k v c δ) FeMax → 0` as `δ → +∞` for `FeMax ≥ 0`. -/
theorem tendsto_clamped_mecEdgeRoot_atTop {FeMax : ℝ} (hC : 0 < C) (hq : 0 < q) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hk : 0 < k) (hv : 0 < v + c) (hFeMax : 0 ≤ FeMax) :
    Tendsto (fun δ ↦ min (mecEdgeRoot C q w₁ w₂ k v c δ) FeMax) atTop (𝓝 0) := by
  set m := 2 * (v + c) * (C * q) ^ 2; have hm : 0 < m := by positivity
  have hdiv : Tendsto (fun δ : ℝ ↦ (2 * w₁ ^ 2 * m) / δ) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (2 * w₁ ^ 2 * m); rw [mul_zero] at h
    exact h.congr fun δ ↦ (div_eq_mul_inv _ δ).symm
  have hr := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0
  rw [Real.zero_rpow (by norm_num)] at hr
  have hz_lim : Tendsto (fun δ : ℝ ↦ ((2 * w₁ ^ 2 * m) / δ) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    hr.comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with δ _
    have hp := (existsUnique_pos_offloadingDerivFe_mecCostFactor δ hC hq hw₁ hw₂ hk hv).1.le
    exact le_min hp hFeMax
  · filter_upwards [eventually_gt_atTop 0] with δ hδ
    refine (min_le_left _ _).trans ?_; rw [mecEdgeRoot_apply]; dsimp only
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [show (2 * w₁ ^ 2 * m) / δ = 2 * w₁ ^ 2 / (δ / m) by field_simp [hm.ne', hδ.ne']]
    refine div_le_div_of_nonneg_left (by positivity) (div_pos hδ hm) ?_
    have hw0 : 0 ≤ w₁ * w₂ * k := by positivity
    have hs0 := Real.sqrt_nonneg ((w₁ * w₂ * k + δ / m) ^ 2 + 8 * (w₁ * w₂ * k) ^ 2)
    change δ / m ≤ w₁ * w₂ * k + δ / m + _; linarith
end MECRootProps

private lemma finset_sum_tendsto_zero {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun δ ↦ ∑ i ∈ s, f i δ) atTop (𝓝 0) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; rw [← add_zero (0 : ℝ)]; exact
      (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma finset_sum_continuous {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun z ↦ ∑ i ∈ s, f i z) := by
  classical induction s using Finset.induction_on with
  | empty => exact continuous_const
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact
      (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma mec_freq_kkt {C q w₁ w₂ k s₀ c FMax : ℝ} (δ : ℝ) (hC : 0 < C) (hq : 0 < q)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hk : 0 < k) (hs : 0 < s₀ + c) (hF : 0 < FMax) :
    let r := mecEdgeRoot C q w₁ w₂ k s₀ c δ
    let θ := -min (offloadingDerivFe (mecCostFactor C q w₁ w₂ k) s₀ c FMax δ) 0
    clampInterval r FMax ∈ Ioc 0 FMax ∧ 0 ≤ θ ∧
      offloadingDerivFe (mecCostFactor C q w₁ w₂ k) s₀ c (clampInterval r FMax) δ - 0 + θ = 0 ∧
      (0 : ℝ) * (-clampInterval r FMax) = 0 ∧ θ * (clampInterval r FMax - FMax) = 0 := by
  intro r θ
  obtain ⟨hp, hr, _⟩ := existsUnique_pos_offloadingDerivFe_mecCostFactor δ hC hq hw₁ hw₂ hk hs
  have hm := strictMonoOn_offloadingDerivFe_mecCostFactor (k := k) (w₂ := w₂) (δ := δ) hC hq hw₁ hs
  have hm0 : 0 < min r FMax := lt_min hp hF; rw [clampInterval_apply, max_eq_left hm0.le]
  refine ⟨⟨hm0, min_le_right _ _⟩, neg_nonneg.mpr (min_le_right _ _), ?_⟩
  rcases le_or_gt FMax r with h1 | h2
  · rw [min_eq_right h1]; dsimp only [θ]
    rw [min_eq_left (h1.eq_or_lt.elim (· ▸ hr.le) fun h ↦ (hm hF hp h).le.trans_eq hr)]
    exact ⟨by ring, by ring, by ring⟩
  · rw [min_eq_left h2.le, hr]; dsimp only [θ]
    rw [min_eq_right (hr.symm.trans_le (hm hp hF h2).le)]; exact ⟨by ring, by ring, by ring⟩
/-- Complete rate-energy KKT optimality and multiplier existence via IVT when `FeCap > 0`. -/
theorem exists_mec_offloading_kkt_and_isMinOn {C qLocal qEdge kLocal FlMax FeMax u v c : ι → ℝ}
    {kEdge w₁ w₂ FeCap : ℝ} (hC : ∀ n, 0 < C n) (hqL : ∀ n, 0 < qLocal n) (hqE : ∀ n, 0 < qEdge n)
    (hkL : ∀ n, 0 < kLocal n) (hkE : 0 < kEdge) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hFeCap : 0 < FeCap)
    (hFlMax : ∀ n, 0 < FlMax n) (hFeMax : ∀ n, 0 < FeMax n) (hu : ∀ n, 0 < u n + c n)
    (hv : ∀ n, 0 < v n + c n) :
    let H₁ := fun n ↦ mecCostFactor (C n) (qLocal n) w₁ w₂ (kLocal n)
    let H₂ := fun n ↦ mecCostFactor (C n) (qEdge n) w₁ w₂ kEdge
    let feTilde := fun n δ ↦ min (mecEdgeRoot (C n) (qEdge n) w₁ w₂ kEdge (v n) (c n) δ) (FeMax n)
    ∃ δStar ≥ 0, ((∑ n, feTilde n 0 ≤ FeCap ∧ δStar = 0) ∨
        (FeCap < ∑ n, feTilde n 0 ∧ 0 < δStar ∧ ∑ n, feTilde n δStar = FeCap)) ∧
      let xStar := fun n ↦ clampInterval (offloadingUnconstrainedX (u n) (v n) (c n)) 1
      let flStar := fun n ↦ clampInterval (mecUnconstrainedFreq w₁ w₂ (kLocal n)) (FlMax n)
      let feStar := fun n ↦ clampInterval (mecEdgeRoot (C n) (qEdge n) w₁ w₂ kEdge (v n) (c n)
        δStar) (FeMax n)
      (∀ n, feStar n = feTilde n δStar) ∧
      (xStar, flStar, feStar) ∈ offloadingFeasibleSet FeCap FlMax FeMax ∧
      (∃ βS γS εS ζS ηS θS, IsOffloadingKKT H₁ H₂ FeCap FlMax FeMax u v c xStar flStar feStar
        βS γS δStar εS ζS ηS θS) ∧ IsMinOn (fun p ↦ offloadingSurrogate H₁ H₂ p.1 p.2.1 p.2.2 u v c)
        (offloadingFeasibleSet FeCap FlMax FeMax) (xStar, flStar, feStar) := by
  intro H₁ H₂ feTilde
  obtain ⟨δStar, hδ0, hδRule⟩ : ∃ δStar ≥ 0, (∑ n, feTilde n 0 ≤ FeCap ∧ δStar = 0) ∨
      (FeCap < ∑ n, feTilde n 0 ∧ 0 < δStar ∧ ∑ n, feTilde n δStar = FeCap) := by
    by_cases hcap0 : ∑ n, feTilde n 0 ≤ FeCap
    · exact ⟨0, le_rfl, Or.inl ⟨hcap0, rfl⟩⟩
    · push Not at hcap0
      have hlim := finset_sum_tendsto_zero Finset.univ fun n _ ↦
        tendsto_clamped_mecEdgeRoot_atTop (hC n) (hqE n) hw₁ hw₂ hkE (hv n) (hFeMax n).le
      obtain ⟨δHi, hltHi, hδHi0⟩ :=
        ((hlim.eventually (gt_mem_nhds hFeCap)).and (eventually_ge_atTop (0 : ℝ))).exists
      have hcont := finset_sum_continuous Finset.univ fun n _ ↦
        continuous_clamped_mecEdgeRoot (C n) (qEdge n) (v n) (c n) (FeMax n) hw₁ hw₂ hkE
      obtain ⟨δStar, ⟨hδ0, _⟩, hEq⟩ :=
        intermediate_value_Icc' hδHi0 hcont.continuousOn ⟨hltHi.le, hcap0.le⟩
      exact ⟨δStar, hδ0, Or.inr ⟨hcap0, hδ0.lt_of_ne fun h0 ↦ by subst h0; linarith, hEq⟩⟩
  refine ⟨δStar, hδ0, hδRule, ?_⟩
  let xStar := fun n ↦ clampInterval (offloadingUnconstrainedX (u n) (v n) (c n)) 1
  let flStar := fun n ↦ clampInterval (mecUnconstrainedFreq w₁ w₂ (kLocal n)) (FlMax n)
  let feStar := fun n ↦ clampInterval (mecEdgeRoot (C n) (qEdge n) w₁ w₂ kEdge (v n) (c n) δStar)
    (FeMax n)
  have hxK (n : ι) := clampInterval_kkt_of_monotone_root zero_le_one (monotone_offloadingDerivX
    (hu n) (hv n)) (offloadingUnconstrainedX_mem_Ioo_and_deriv_eq_zero (hu n) (hv n)).2
  have hflEq (n : ι) {z : ℝ} : offloadingDerivFe (H₁ n) (u n) (c n) z 0 =
      offloadingDerivFl (H₁ n) (u n) (c n) z := by
    rw [offloadingDerivFe_apply, add_zero, offloadingDerivFl_apply]
  have hflK (n : ι) := mec_freq_kkt 0 (hC n) (hqL n) hw₁ hw₂ (hkL n) (hu n) (hFlMax n)
  have hfeK (n : ι) := mec_freq_kkt δStar (hC n) (hqE n) hw₁ hw₂ hkE (hv n) (hFeMax n)
  have hflS_eq (n : ι) : clampInterval (mecEdgeRoot (C n) (qLocal n) w₁ w₂ (kLocal n) (u n) (c n) 0)
      (FlMax n) = flStar n := by rw [mecEdgeRoot_zero_eq hw₁ hw₂ (hkL n)]
  have hfeEq (n : ι) : feStar n = feTilde n δStar := max_eq_left (lt_min
    (existsUnique_pos_offloadingDerivFe_mecCostFactor δStar (hC n) (hqE n) hw₁ hw₂ hkE (hv n)).1
    (hFeMax n)).le
  have hcap : ∑ n, feStar n ≤ FeCap ∧ δStar * ((∑ n, feStar n) - FeCap) = 0 := by
    simp_rw [hfeEq]; rcases hδRule with ⟨hc, rfl⟩ | ⟨_, _, hEq⟩
    · exact ⟨hc, by ring⟩
    · exact ⟨hEq.le, by rw [hEq]; ring⟩
  have hFeas : (xStar, flStar, feStar) ∈ offloadingFeasibleSet FeCap FlMax FeMax :=
    ⟨fun n ↦ (hxK n).1, hcap.1, fun n ↦ by dsimp only; rw [← hflS_eq n]; exact (hflK n).1,
     fun n ↦ (hfeK n).1⟩
  have hkkt : IsOffloadingKKT H₁ H₂ FeCap FlMax FeMax u v c xStar flStar feStar
      (fun n ↦ max (offloadingDerivX (u n) (v n) (c n) 0) 0)
      (fun n ↦ -min (offloadingDerivX (u n) (v n) (c n) 1) 0) δStar
      0 (fun n ↦ -min (offloadingDerivFe (H₁ n) (u n) (c n) (FlMax n) 0) 0)
      0 (fun n ↦ -min (offloadingDerivFe (H₂ n) (v n) (c n) (FeMax n) δStar) 0) :=
    ⟨fun n ↦ ⟨(hxK n).2.2.2.1, by rw [← hflEq n, ← hflS_eq n]; exact (hflK n).2.2.1,
      (hfeK n).2.2.1, (hxK n).2.2.2.2.1, (hxK n).2.2.2.2.2, by simp,
      by rw [← hflS_eq n]; exact (hflK n).2.2.2.2, by simp, (hfeK n).2.2.2.2,
      (hxK n).2.1, (hxK n).2.2.1, le_rfl, (hflK n).2.1, le_rfl, (hfeK n).2.1⟩,
     hcap.2, hδ0, offloadingFeasibleSet_subset_box FeCap FlMax FeMax hFeas⟩
  exact ⟨hfeEq, hFeas, ⟨_, _, _, _, _, _, hkkt⟩, fun _ hp ↦ hkkt.isMinOn_offloadingSurrogate
    (S₁ := fun _ ↦ Ioi 0) (S₂ := fun _ ↦ Ioi 0) hu hv
    (fun n ↦ convexOn_mecCostFactor (hC n) (hqL n) hw₁ hw₂.le (hkL n).le)
    (fun n _ hz ↦ mecCostFactor_nonneg (hC n).le (hqL n).le hw₁.le hw₂.le (hkL n).le hz)
    (fun n ↦ convexOn_mecCostFactor (hC n) (hqE n) hw₁ hw₂.le hkE.le)
    (fun n _ hz ↦ mecCostFactor_nonneg (hC n).le (hqE n).le hw₁.le hw₂.le hkE.le hz)
    (fun n ↦ (hFeas.2.2.1 n).1) (fun n ↦ (hfeK n).1.1)
    (fun n ↦ (hasDerivAt_mecCostFactor _ _ _ _ _ (hFeas.2.2.1 n).1.ne').differentiableAt)
    (fun n ↦ (hasDerivAt_mecCostFactor _ _ _ _ _ (hfeK n).1.1.ne').differentiableAt)
    ⟨offloadingFeasibleSet_subset_box _ _ _ hp, fun n ↦ (hp.2.2.1 n).1, fun n ↦ (hp.2.2.2 n).1⟩⟩

/-- Concrete two-user (`Fin 2`) witness with boundary user `x₀ 0 = 0` (`c 0 = 1`) and interior
user `x₀ 1 = 1 / 2` (`c 1 = 0`), jointly inhabiting slack (`δ* = 0`) and binding (`δ* > 0`) KKT. -/
theorem exists_mec_partialOffloading_witness_fin2 :
    ∃ (C qLocal qEdge kLocal FlMax FeMax x₀ fl₀ fe₀ u v c : Fin 2 → ℝ) (kEdge w₁ w₂ : ℝ),
      let H₁ := fun n ↦ mecCostFactor (C n) (qLocal n) w₁ w₂ (kLocal n)
      let H₂ := fun n ↦ mecCostFactor (C n) (qEdge n) w₁ w₂ kEdge
      x₀ 0 = 0 ∧ x₀ 1 ∈ Ioo 0 1 ∧ c 0 = 1 ∧ c 1 = 0 ∧ (∀ n,
        u n = offloadingLocalAux (H₁ n) (x₀ n) (fl₀ n) ∧
        v n = offloadingEdgeAux (H₂ n) (x₀ n) (fe₀ n) ∧ 0 < u n + c n ∧ 0 < v n + c n) ∧
      (∃ δSlack xS flS feS, δSlack = 0 ∧ (xS, flS, feS) ∈ offloadingFeasibleSet 3 FlMax FeMax ∧
        (∃ β γ ε ζ η θ, IsOffloadingKKT H₁ H₂ 3 FlMax FeMax u v c xS flS feS β γ δSlack ε ζ η θ) ∧
        IsMinOn (fun p ↦ offloadingSurrogate H₁ H₂ p.1 p.2.1 p.2.2 u v c)
          (offloadingFeasibleSet 3 FlMax FeMax) (xS, flS, feS)) ∧
      (∃ δBind xB flB feB, 0 < δBind ∧ ∑ n, feB n = 1 ∧
        (xB, flB, feB) ∈ offloadingFeasibleSet 1 FlMax FeMax ∧
        (∃ β γ ε ζ η θ, IsOffloadingKKT H₁ H₂ 1 FlMax FeMax u v c xB flB feB β γ δBind ε ζ η θ) ∧
        IsMinOn (fun p ↦ offloadingSurrogate H₁ H₂ p.1 p.2.1 p.2.2 u v c)
          (offloadingFeasibleSet 1 FlMax FeMax) (xB, flB, feB)) := by
  let v1 : Fin 2 → ℝ := ![1, 1]; let v2 : Fin 2 → ℝ := ![2, 2]; let x₀ : Fin 2 → ℝ := ![0, 1 / 2]
  let H₁ : Fin 2 → ℝ → ℝ := fun n ↦ mecCostFactor (v1 n) (v1 n) 2 1 (v1 n)
  let H₂ : Fin 2 → ℝ → ℝ := fun n ↦ mecCostFactor (v1 n) (v1 n) 2 1 1
  let u : Fin 2 → ℝ := fun n ↦ offloadingLocalAux (H₁ n) (x₀ n) (v1 n)
  let v : Fin 2 → ℝ := fun n ↦ offloadingEdgeAux (H₂ n) (x₀ n) (v1 n)
  let c : Fin 2 → ℝ := fun n ↦ offloadingAdaptiveConst 1 (x₀ n)
  have h1 : ∀ n : Fin 2, 0 < v1 n := fun n ↦ by fin_cases n <;> norm_num [v1]
  have h2 : ∀ n : Fin 2, 0 < v2 n := fun n ↦ by fin_cases n <;> norm_num [v2]
  have hx₀ : ∀ n, x₀ n ∈ Icc 0 1 := fun n ↦ by fin_cases n <;> norm_num [x₀]
  have hu : ∀ n, 0 < u n + c n := fun n ↦ offloadingLocalAux_add_adaptiveConst_pos (hx₀ n)
    (mecCostFactor_pos (h1 n) (h1 n) (by norm_num) zero_le_one (h1 n).le (h1 n)) zero_lt_one
  have hv : ∀ n, 0 < v n + c n := fun n ↦ offloadingEdgeAux_add_adaptiveConst_pos (hx₀ n)
    (mecCostFactor_pos (h1 n) (h1 n) (by norm_num) zero_le_one zero_le_one (h1 n)) zero_lt_one
  have hsum0 : (∑ n : Fin 2, min (mecEdgeRoot (v1 n) (v1 n) 2 1 1 (v n) (c n) 0) (v2 n)) = 2 := by
    have h0 (n : Fin 2) : min (mecEdgeRoot (v1 n) (v1 n) 2 1 1 (v n) (c n) 0) (v2 n) = 1 := by
      rw [mecEdgeRoot_zero_eq (by norm_num) zero_lt_one zero_lt_one, mecUnconstrainedFreq_apply]
      fin_cases n <;> norm_num [v2, Real.one_rpow]
    rw [Fin.sum_univ_two, h0 0, h0 1]; norm_num
  obtain ⟨δS, _, hRuleS, _, hFeasS, hKKTS, hMinS⟩ := exists_mec_offloading_kkt_and_isMinOn
    h1 h1 h1 h1 zero_lt_one (by norm_num : (0 : ℝ) < 2) zero_lt_one (by norm_num : (0 : ℝ) < 3)
    h2 h2 hu hv
  obtain ⟨δB, _, hRuleB, hfeEqB, hFeasB, hKKTB, hMinB⟩ := exists_mec_offloading_kkt_and_isMinOn
    h1 h1 h1 h1 zero_lt_one (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_lt_one h2 h2 hu hv
  have hδS_eq : δS = 0 := hRuleS.elim And.right fun ⟨hgt, _, _⟩ ↦ by dsimp only at hgt; linarith
  obtain ⟨_, hδBp, hEqB⟩ := hRuleB.resolve_left fun ⟨hle, _⟩ ↦ by dsimp only at hle; linarith
  exact ⟨v1, v1, v1, v1, v2, v2, x₀, v1, v1, u, v, c, 1, 2, 1, by simp [x₀], by norm_num [x₀],
    by simp [c, x₀], by norm_num [c, x₀], fun n ↦ ⟨rfl, rfl, hu n, hv n⟩,
    ⟨δS, _, _, _, hδS_eq, hFeasS, hKKTS, hMinS⟩,
    ⟨δB, _, _, _, hδBp, by simp_rw [hfeEqB]; exact hEqB, hFeasB, hKKTB, hMinB⟩⟩

end Papers.arxiv_2312_06202
