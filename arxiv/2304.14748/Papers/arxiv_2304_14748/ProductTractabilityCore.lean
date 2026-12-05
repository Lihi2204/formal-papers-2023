module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2304_14748.Defs
public import Papers.arxiv_2304_14748.TractabilityDefs
public import Papers.arxiv_2304_14748.PeriodicApprox

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Core Tractability Engine for Abstract Product-Weight Periodic Spaces

Establishes the unified complexity, entropy, and tractability characterizations for periodic
smoothness spaces $H^\omega(\mathbb{T}^d)$ whose inverse squared Fourier weights factor as
$\omega_d(\mathbf{h})^{-2} = \prod_{j < d} w_j(h_j)$ with dominating weights $\{g_j\}_{j \ge 0}$.

## Main declarations

* `Papers.arxiv_2304_14748.logPlus`: truncated logarithm $\ln_+ x = \max(1, \ln x)$ and basic
  monotonicity properties.
* `Papers.arxiv_2304_14748.prodWorstAll`, `prodFactor`, `product_initialErr_ge_one`,
  `product_nor_le_abs`, `one_le_prodWorstAll`, `product_infoComplexity_le_of_rpow_trace`:
  product-weight complexity setup and trace-power upper bound.
* `Papers.arxiv_2304_14748.product_algSPT_pt_iff`: `ALG-SPT` and `ALG-PT` equivalence under
  `abs`/`nor`.
* `Papers.arxiv_2304_14748.product_entropy_lower_bound`, `product_algQPT_nor_iff`: Khartov
  entropy lower bound and `ALG-QPT` characterization under `nor`.
* `Papers.arxiv_2304_14748.product_algUWT_iff`, `product_algSTWT_gt_one`,
  `product_algWT_iff`, `product_algSTWT_lt_one_iff`: uniform and `(s, t)`-weak tractability
  characterizations.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Section 5, Subsection 5.1–5.2):
* Unified product-weight engine supporting Theorems 5.1, 5.2, 5.4, and 5.6.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 1. Truncated Logarithm `logPlus`, Elementary Bounds, and `EReal.liminf` Helpers -/

section LogPlusAndHelpers

/-- Truncated logarithm $\ln_+ x := \max(1, \ln x)$. -/
noncomputable def logPlus (x : ℝ) : ℝ := max 1 (Real.log x)

/-- Definitional unfolding of `logPlus`. -/
theorem logPlus_def (x : ℝ) : logPlus x = max 1 (Real.log x) := by rfl

/-- Evaluation `logPlus 1 = 1`. -/
@[simp, grind =] theorem logPlus_one : logPlus 1 = 1 := by
  simp [logPlus]

/-- Lower bound `1 ≤ logPlus x`. -/
theorem one_le_logPlus (x : ℝ) : 1 ≤ logPlus x :=
  le_max_left 1 (Real.log x)

/-- Positivity `0 < logPlus x`. -/
theorem logPlus_pos (x : ℝ) : 0 < logPlus x :=
  lt_of_lt_of_le zero_lt_one (one_le_logPlus x)

/-- Upper bound `Real.log x ≤ logPlus x`. -/
theorem log_le_logPlus (x : ℝ) : Real.log x ≤ logPlus x :=
  le_max_right 1 (Real.log x)

/-- Monotonicity of `logPlus` on `(0, ∞)`. -/
theorem logPlus_mono : MonotoneOn logPlus (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact max_le_max le_rfl (Real.log_le_log hx hxy)

/-- Pointwise monotonicity `x ≤ y → logPlus x ≤ logPlus y` for `0 < x`. -/
theorem logPlus_le_logPlus {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logPlus x ≤ logPlus y :=
  logPlus_mono hx (lt_of_lt_of_le hx hxy) hxy

/-- Subadditivity `logPlus (x * y) ≤ logPlus x + logPlus y` for `0 < x, y`. -/
theorem logPlus_mul_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logPlus (x * y) ≤ logPlus x + logPlus y := by
  rw [logPlus_def, Real.log_mul hx.ne' hy.ne']
  refine max_le ?_ ?_
  · linarith [one_le_logPlus x, one_le_logPlus y]
  · linarith [log_le_logPlus x, log_le_logPlus y]

private lemma mul_logPlus_inv_mono_left :
    MonotoneOn (fun x : ℝ ↦ x * logPlus x⁻¹) (Set.Ioc 0 (Real.exp (-1))) := by
  have hconv : Convex ℝ (Set.Ioc 0 (Real.exp (-1))) := convex_Ioc 0 (Real.exp (-1))
  have hint : interior (Set.Ioc 0 (Real.exp (-1))) = Set.Ioo 0 (Real.exp (-1)) :=
    interior_Ioc
  have heq : Set.EqOn (fun x : ℝ ↦ x * logPlus x⁻¹) (fun x : ℝ ↦ -(x * Real.log x))
      (Set.Ioc 0 (Real.exp (-1))) := by
    intro x hx
    dsimp only
    have hlog_ge : 1 ≤ Real.log x⁻¹ := by
      have hinv : Real.exp 1 ≤ x⁻¹ := by
        calc Real.exp 1 = (Real.exp (-1))⁻¹ := by rw [Real.exp_neg, inv_inv]
          _ ≤ x⁻¹ := inv_anti₀ hx.1 hx.2
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x⁻¹ := Real.log_le_log (Real.exp_pos 1) hinv
    rw [logPlus_def, max_eq_right hlog_ge, Real.log_inv]
    ring
  refine MonotoneOn.congr ?_ heq.symm
  refine monotoneOn_of_deriv_nonneg hconv ?_ ?_ ?_
  · refine ContinuousOn.neg (continuousOn_id.mul ?_)
    exact Real.continuousOn_log.mono fun x hx ↦ hx.1.ne'
  · rw [hint]
    refine DifferentiableOn.neg (differentiableOn_id.mul fun x hx ↦ ?_)
    exact (Real.differentiableAt_log hx.1.ne').differentiableWithinAt
  · rw [hint]
    intro x hx
    have hdx : HasDerivAt (fun y : ℝ ↦ -(y * Real.log y)) (-(1 * Real.log x + x * x⁻¹)) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.1.ne')).neg
    rw [hdx.deriv, one_mul, mul_inv_cancel₀ hx.1.ne']
    have hlog_lt : Real.log x ≤ -1 := by
      calc Real.log x ≤ Real.log (Real.exp (-1)) := Real.log_le_log hx.1 hx.2.le
        _ = -1 := Real.log_exp (-1)
    linarith

private lemma mul_logPlus_inv_mono_right :
    MonotoneOn (fun x : ℝ ↦ x * logPlus x⁻¹) (Set.Icc (Real.exp (-1)) 1) := by
  have heq : Set.EqOn (fun x : ℝ ↦ x * logPlus x⁻¹) id (Set.Icc (Real.exp (-1)) 1) := by
    intro x hx
    dsimp only
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos (-1)) hx.1
    have hlog_le : Real.log x⁻¹ ≤ 1 := by
      have hinv : x⁻¹ ≤ Real.exp 1 := by
        calc x⁻¹ ≤ (Real.exp (-1))⁻¹ := inv_anti₀ (Real.exp_pos (-1)) hx.1
          _ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
      calc Real.log x⁻¹ ≤ Real.log (Real.exp 1) := Real.log_le_log (inv_pos.mpr hx_pos) hinv
        _ = 1 := Real.log_exp 1
    rw [logPlus_def, max_eq_left hlog_le, mul_one]
    rfl
  exact (monotoneOn_id).congr heq.symm

/-- Monotonicity of $x \mapsto x \ln_+(x^{-1})$ on $(0, 1]$. -/
theorem mul_logPlus_inv_mono :
    MonotoneOn (fun x : ℝ ↦ x * logPlus x⁻¹) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_le : e1 ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rcases le_or_gt x e1 with hx1 | hx1
  · rcases le_or_gt y e1 with hy1 | hy1
    · exact mul_logPlus_inv_mono_left ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy
    · exact (mul_logPlus_inv_mono_left ⟨hx.1, hx1⟩ ⟨he1_pos, le_rfl⟩ hx1).trans
        (mul_logPlus_inv_mono_right ⟨le_rfl, he1_le⟩ ⟨hy1.le, hy.2⟩ hy1.le)
  · exact mul_logPlus_inv_mono_right ⟨hx1.le, hx.2⟩ ⟨(hx1.trans_le hxy).le, hy.2⟩ hxy

/-- Bound `v^α * logPlus v⁻¹ ≤ α⁻¹ + 1` for `0 < v ≤ 1` and `α > 0`. -/
theorem rpow_mul_logPlus_inv_le {v α : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (hα : 0 < α) :
    v ^ α * logPlus v⁻¹ ≤ α⁻¹ + 1 := by
  have hv_le1 : v ^ α ≤ 1 := Real.rpow_le_one hv0.le hv1 hα.le
  rw [logPlus_def]
  rcases max_cases (1 : ℝ) (Real.log v⁻¹) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax, mul_one]
    linarith [inv_pos.mpr hα]
  · rw [hmax]
    have hpow_pos : 0 < (v⁻¹) ^ α := Real.rpow_pos_of_pos (inv_pos.mpr hv0) α
    have hlog : α * Real.log v⁻¹ ≤ (v⁻¹) ^ α := by
      calc α * Real.log v⁻¹ = Real.log ((v⁻¹) ^ α) := (Real.log_rpow (inv_pos.mpr hv0) α).symm
        _ ≤ (v⁻¹) ^ α - 1 := Real.log_le_sub_one_of_pos hpow_pos
        _ ≤ (v⁻¹) ^ α := by linarith
    have hmul : α * (v ^ α * Real.log v⁻¹) ≤ v ^ α * (v⁻¹) ^ α := by
      calc α * (v ^ α * Real.log v⁻¹) = v ^ α * (α * Real.log v⁻¹) := by ring
        _ ≤ v ^ α * (v⁻¹) ^ α := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hv0.le α)
    have hcancel : v ^ α * (v⁻¹) ^ α = 1 := by
      rw [← Real.mul_rpow hv0.le (inv_pos.mpr hv0).le, mul_inv_cancel₀ hv0.ne', Real.one_rpow]
    rw [hcancel] at hmul
    have hdiv : v ^ α * Real.log v⁻¹ ≤ α⁻¹ := by
      rw [← mul_inv_cancel₀ hα.ne'] at hmul
      exact le_of_mul_le_mul_left hmul hα
    linarith

/-- Bernoulli-type bound `(1 + x)^θ ≤ 1 + θ x` for `0 ≤ x` and `0 < θ ≤ 1`. -/
theorem one_add_rpow_le_one_add_mul {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 + x) ^ θ ≤ 1 + θ * x := by
  have h1x : 0 < 1 + x := by linarith
  have hbase : 1 ≤ (1 + x) ^ θ := Real.one_le_rpow (by linarith) hθ0.le
  set s : ℝ := (1 + x) ^ θ - 1
  have hs : -1 ≤ s := by linarith
  have hp : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ0).mpr hθ1
  have hbern := one_add_mul_self_le_rpow_one_add hs hp
  have hrpow : (1 + s) ^ θ⁻¹ = 1 + x := by
    have heq : 1 + s = (1 + x) ^ θ := by ring
    rw [heq, ← Real.rpow_mul h1x.le, mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  rw [hrpow] at hbern
  have hmul : s ≤ θ * x := by
    have h2 : θ⁻¹ * s ≤ x := by linarith
    calc s = θ * (θ⁻¹ * s) := by field_simp [hθ0.ne']
      _ ≤ θ * x := mul_le_mul_of_nonneg_left h2 hθ0.le
  linarith

/-- Bound `exp u - 1 ≤ exp 1 * u` for `0 ≤ u ≤ 1`. -/
theorem exp_sub_one_le_exp_one_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ Real.exp 1 * u := by
  have h1 := Real.add_one_le_exp (-u)
  have hmul : (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hexp_le : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu1
  have h2 : Real.exp u - 1 ≤ u * Real.exp u := by linarith
  exact h2.trans ((mul_le_mul_of_nonneg_left hexp_le hu0).trans_eq (mul_comm _ _))

/-- Lower bound `u / 3 ≤ 1 - exp (-u)` for `0 ≤ u ≤ 1`. -/
theorem one_sub_exp_neg_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 3 ≤ 1 - Real.exp (-u) := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_le3 : Real.exp u ≤ 3 :=
    (Real.exp_le_exp.mpr hu1).trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  rw [Real.exp_neg]
  have hdiv : u / Real.exp u ≤ 1 - (Real.exp u)⁻¹ := by
    rw [sub_eq_add_neg, div_eq_mul_inv]
    have hmul : (u + 1) * (Real.exp u)⁻¹ ≤ Real.exp u * (Real.exp u)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hexp_pos.le)
    rw [mul_inv_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have h3 : u / 3 ≤ u / Real.exp u := div_le_div_of_nonneg_left hu0 hexp_pos hexp_le3
  exact h3.trans hdiv

/-- Distributivity of real power over a finite product of nonnegative factors. -/
theorem finset_prod_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Monotonicity of finite products for pointwise bounded nonnegative terms. -/
theorem finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Partial-sum upper bound `∑_{j ∈ [1, d)} j^{-r} ≤ (1 - r)⁻¹ * d^{1 - r}` for `0 < r < 1`. -/
theorem sum_Ico_rpow_neg_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (d : ℕ) :
    ∑ j ∈ Finset.Ico 1 d, (j : ℝ) ^ (-r) ≤ (1 - r)⁻¹ * (d : ℝ) ^ (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hstep : ∀ j : ℕ, 1 ≤ j →
      (1 - r) * (j : ℝ) ^ (-r) ≤ (j : ℝ) ^ (1 - r) - ((j - 1 : ℕ) : ℝ) ^ (1 - r) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hj1_nn : (0 : ℝ) ≤ (j : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
    rw [hcast]
    let u : ℝ := ((j : ℝ) - 1) / (j : ℝ)
    have hu0 : 0 ≤ u := div_nonneg hj1_nn hj_pos.le
    have hu1 : u ≤ 1 := (div_le_one hj_pos).mpr (by linarith)
    have hu_rpow0 : 0 ≤ u ^ (1 - r) := Real.rpow_nonneg hu0 _
    have hu_rpow1 : u ^ (1 - r) ≤ 1 := Real.rpow_le_one hu0 hu1 h1r.le
    have hp : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ h1r).mpr (by linarith)
    have hbern := one_add_mul_self_le_rpow_one_add (s := u ^ (1 - r) - 1) (by linarith) hp
    have hpow_eq : (1 + (u ^ (1 - r) - 1)) ^ (1 - r)⁻¹ = u := by
      have h1 : 1 + (u ^ (1 - r) - 1) = u ^ (1 - r) := by ring
      rw [h1, ← Real.rpow_mul hu0, mul_inv_cancel₀ h1r.ne', Real.rpow_one]
    rw [hpow_eq] at hbern
    have hu_le : u ^ (1 - r) ≤ 1 - (1 - r) / (j : ℝ) := by
      have h1 : 1 + (1 - r)⁻¹ * (u ^ (1 - r) - 1) ≤ 1 - 1 / (j : ℝ) := by
        calc 1 + (1 - r)⁻¹ * (u ^ (1 - r) - 1) ≤ u := hbern
          _ = 1 - 1 / (j : ℝ) := by dsimp [u]; field_simp [hj_pos.ne']
      have h2 : (1 - r)⁻¹ * (u ^ (1 - r) - 1) ≤ -(1 / (j : ℝ)) := by linarith
      have h3 : u ^ (1 - r) - 1 ≤ (1 - r) * (-(1 / (j : ℝ))) := by
        calc u ^ (1 - r) - 1 = (1 - r) * ((1 - r)⁻¹ * (u ^ (1 - r) - 1)) := by
              field_simp [h1r.ne']
          _ ≤ (1 - r) * (-(1 / (j : ℝ))) := mul_le_mul_of_nonneg_left h2 h1r.le
      have hneg : (1 - r) * (-(1 / (j : ℝ))) = -((1 - r) / (j : ℝ)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hu_le (Real.rpow_pos_of_pos hj_pos (1 - r)).le
    have hlhs : u ^ (1 - r) * (j : ℝ) ^ (1 - r) = ((j : ℝ) - 1) ^ (1 - r) := by
      rw [← Real.mul_rpow hu0 hj_pos.le]
      congr 1
      dsimp [u]
      field_simp [hj_pos.ne']
    have hrhs : (1 - (1 - r) / (j : ℝ)) * (j : ℝ) ^ (1 - r) =
        (j : ℝ) ^ (1 - r) - (1 - r) * (j : ℝ) ^ (-r) := by
      have hsub : (j : ℝ) ^ (1 - r) / (j : ℝ) = (j : ℝ) ^ (-r) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hj_pos]
        congr 1
        ring
      calc (1 - (1 - r) / (j : ℝ)) * (j : ℝ) ^ (1 - r)
          = (j : ℝ) ^ (1 - r) - (1 - r) * ((j : ℝ) ^ (1 - r) / (j : ℝ)) := by ring
        _ = (j : ℝ) ^ (1 - r) - (1 - r) * (j : ℝ) ^ (-r) := by rw [hsub]
    rw [hlhs, hrhs] at hmul
    linarith
  rcases le_or_gt d 1 with hd1 | hd1
  · have hIco : Finset.Ico 1 d = ∅ := Finset.Ico_eq_empty_of_le hd1
    rw [hIco, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr h1r.le) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · have hsum_le : (1 - r) * ∑ j ∈ Finset.Ico 1 d, (j : ℝ) ^ (-r) ≤
        ∑ j ∈ Finset.Ico 1 d, ((j : ℝ) ^ (1 - r) - ((j - 1 : ℕ) : ℝ) ^ (1 - r)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_Ico.mp hj).1
    have htele : ∑ j ∈ Finset.Ico 1 d, ((j : ℝ) ^ (1 - r) - ((j - 1 : ℕ) : ℝ) ^ (1 - r)) =
        ((d - 1 : ℕ) : ℝ) ^ (1 - r) - ((0 : ℕ) : ℝ) ^ (1 - r) := by
      have hIco_eq : Finset.Ico 1 d = Finset.image (fun j : ℕ ↦ j + 1) (Finset.range (d - 1)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          omega
      rw [hIco_eq, Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
      have hcongr : ∑ j ∈ Finset.range (d - 1),
            ((((j + 1 : ℕ) : ℝ) ^ (1 - r)) - (((j + 1 - 1 : ℕ) : ℝ) ^ (1 - r))) =
          ∑ j ∈ Finset.range (d - 1),
            ((((j + 1 : ℕ) : ℝ) ^ (1 - r)) - ((j : ℝ) ^ (1 - r))) :=
        Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hcongr, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - r)) (d - 1)]
    have h0 : ((0 : ℕ) : ℝ) ^ (1 - r) = 0 := by simp [Real.zero_rpow h1r.ne']
    have hd_le : ((d - 1 : ℕ) : ℝ) ^ (1 - r) ≤ (d : ℝ) ^ (1 - r) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le d 1) h1r.le
    rw [htele, h0, sub_zero] at hsum_le
    calc ∑ j ∈ Finset.Ico 1 d, (j : ℝ) ^ (-r)
        = (1 - r)⁻¹ * ((1 - r) * ∑ j ∈ Finset.Ico 1 d, (j : ℝ) ^ (-r)) := by
          field_simp [h1r.ne']
      _ ≤ (1 - r)⁻¹ * ((d - 1 : ℕ) : ℝ) ^ (1 - r) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1r.le)
      _ ≤ (1 - r)⁻¹ * (d : ℝ) ^ (1 - r) :=
          mul_le_mul_of_nonneg_left hd_le (inv_nonneg.mpr h1r.le)

/-- Logarithmic growth bound `Real.log x ≤ p⁻¹ * x ^ p` for `1 ≤ x` and `0 < p`. -/
theorem log_le_inv_mul_rpow {x p : ℝ} (hx : 1 ≤ x) (hp : 0 < p) :
    Real.log x ≤ p⁻¹ * x ^ p := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have h1 : p * Real.log x = Real.log (x ^ p) := (Real.log_rpow hx0 p).symm
  have h2 : Real.log (x ^ p) ≤ x ^ p := by linarith [Real.log_le_sub_one_of_pos hxp]
  calc Real.log x = p⁻¹ * (p * Real.log x) := by field_simp [hp.ne']
    _ ≤ p⁻¹ * x ^ p := mul_le_mul_of_nonneg_left (h1 ▸ h2) (inv_nonneg.mpr hp.le)

/-- Sublinear-power criterion for `(s, t)`-weak tractability (`ALG-(s, t)-WT` and `EXP-(s, t)-WT`):
if `c₁ ε⁻¹^α₁ + c₂ d^β₁ + c₃` has `0 < α₁ < α` and `0 < β₁ < β`, then its ratio to `ε⁻¹^α + d^β`
tends to `0` as `ε⁻¹ + d → ∞`. -/
theorem stwt_ratio_lt_of_bound {c₁ c₂ c₃ α₁ α β₁ β : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hα₁ : 0 < α₁) (hα : α₁ < α) (hβ₁ : 0 < β₁) (hβ : β₁ < β) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      M ≤ ε⁻¹ + (d : ℝ) →
        c₁ * ε⁻¹ ^ α₁ + c₂ * (d : ℝ) ^ β₁ + c₃ < δ * (ε⁻¹ ^ α + (d : ℝ) ^ β) := by
  intro δ hδ
  have hα_pos : 0 < α := hα₁.trans hα
  have hβ_pos : 0 < β := hβ₁.trans hβ
  have hα_diff : 0 < α - α₁ := sub_pos.mpr hα
  have hβ_diff : 0 < β - β₁ := sub_pos.mpr hβ
  let A : ℝ := max 1 (((3 * (c₁ + 1)) / δ) ^ (1 / (α - α₁)))
  let B : ℝ := max 1 (((3 * (c₂ + 1)) / δ) ^ (1 / (β - β₁)))
  let C_bnd : ℝ := max (c₁ * A ^ α₁) (max (c₂ * B ^ β₁) c₃)
  let K : ℝ := max 1 ((3 * (C_bnd + 1) / δ) ^ (1 / α)) +
    max 1 ((3 * (C_bnd + 1) / δ) ^ (1 / β))
  refine ⟨A + B + K, fun d ε hd hε _ hM ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_nn : 0 ≤ C_bnd := le_trans hc₃ (le_trans (le_max_right _ _) (le_max_right _ _))
  have hK1_le : max 1 ((3 * (C_bnd + 1) / δ) ^ (1 / α)) ≤ K :=
    le_add_of_nonneg_right (by positivity)
  have hK2_le : max 1 ((3 * (C_bnd + 1) / δ) ^ (1 / β)) ≤ K :=
    le_add_of_nonneg_left (by positivity)
  have h1 : c₁ * ε⁻¹ ^ α₁ < (δ / 3) * (ε⁻¹ ^ α + (d : ℝ) ^ β) := by
    rcases le_or_gt A ε⁻¹ with hA_le | hA_gt
    · have hpow : (3 * (c₁ + 1)) / δ ≤ ε⁻¹ ^ (α - α₁) := by
        calc (3 * (c₁ + 1)) / δ
            = (((3 * (c₁ + 1)) / δ) ^ (1 / (α - α₁))) ^ (α - α₁) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_diff.ne', Real.rpow_one]
          _ ≤ A ^ (α - α₁) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hα_diff.le
          _ ≤ ε⁻¹ ^ (α - α₁) := Real.rpow_le_rpow hA_pos.le hA_le hα_diff.le
      have hdiv : c₁ * ε⁻¹ ^ α₁ ≤ (δ / 3) * ε⁻¹ ^ α := by
        have hmul : (c₁ + 1) * ε⁻¹ ^ α₁ ≤ (δ / 3) * ε⁻¹ ^ (α - α₁) * ε⁻¹ ^ α₁ := by
          have hpow' : (c₁ + 1) ≤ (δ / 3) * ε⁻¹ ^ (α - α₁) := by
            have := mul_le_mul_of_nonneg_left hpow hδ.le
            linarith [show δ * ((3 * (c₁ + 1)) / δ) = 3 * (c₁ + 1) by field_simp [hδ.ne']]
          exact mul_le_mul_of_nonneg_right hpow' (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _)
        rw [mul_assoc, ← Real.rpow_add (inv_pos.mpr hε), sub_add_cancel] at hmul
        have hlt : c₁ * ε⁻¹ ^ α₁ < (c₁ + 1) * ε⁻¹ ^ α₁ := by
          have : 0 < ε⁻¹ ^ α₁ := Real.rpow_pos_of_pos (inv_pos.mpr hε) _
          linarith
        exact hlt.le.trans hmul
      have hpos_d : 0 < (δ / 3) * (d : ℝ) ^ β :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos hd_pos _)
      linarith
    · have hd_ge : (3 * (C_bnd + 1) / δ) ^ (1 / β) ≤ (d : ℝ) := by
        have h1' : K ≤ (d : ℝ) := by
          have hB0 : 0 ≤ B := hB_pos.le
          linarith
        exact (le_trans (le_max_right _ _) hK2_le).trans h1'
      have hd_pow : 3 * (C_bnd + 1) / δ ≤ (d : ℝ) ^ β := by
        calc 3 * (C_bnd + 1) / δ
            = ((3 * (C_bnd + 1) / δ) ^ (1 / β)) ^ β := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
          _ ≤ (d : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hd_ge hβ_pos.le
      have hc1_le : c₁ * ε⁻¹ ^ α₁ ≤ C_bnd := by
        have hpow_le : ε⁻¹ ^ α₁ ≤ A ^ α₁ :=
          Real.rpow_le_rpow (inv_nonneg.mpr hε.le) hA_gt.le hα₁.le
        exact (mul_le_mul_of_nonneg_left hpow_le hc₁).trans (le_max_left _ _)
      have hlt_d : C_bnd < (δ / 3) * (d : ℝ) ^ β := by
        have hmul := mul_le_mul_of_nonneg_left hd_pow (show 0 ≤ δ / 3 by positivity)
        have hsimpl : (δ / 3) * (3 * (C_bnd + 1) / δ) = C_bnd + 1 := by field_simp [hδ.ne']
        linarith
      have hpos_eps : 0 < (δ / 3) * ε⁻¹ ^ α :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos (inv_pos.mpr hε) _)
      linarith
  have h2 : c₂ * (d : ℝ) ^ β₁ < (δ / 3) * (ε⁻¹ ^ α + (d : ℝ) ^ β) := by
    rcases le_or_gt B (d : ℝ) with hB_le | hB_gt
    · have hpow : (3 * (c₂ + 1)) / δ ≤ (d : ℝ) ^ (β - β₁) := by
        calc (3 * (c₂ + 1)) / δ
            = (((3 * (c₂ + 1)) / δ) ^ (1 / (β - β₁))) ^ (β - β₁) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_diff.ne', Real.rpow_one]
          _ ≤ B ^ (β - β₁) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hβ_diff.le
          _ ≤ (d : ℝ) ^ (β - β₁) := Real.rpow_le_rpow hB_pos.le hB_le hβ_diff.le
      have hdiv : c₂ * (d : ℝ) ^ β₁ ≤ (δ / 3) * (d : ℝ) ^ β := by
        have hmul : (c₂ + 1) * (d : ℝ) ^ β₁ ≤ (δ / 3) * (d : ℝ) ^ (β - β₁) * (d : ℝ) ^ β₁ := by
          have hpow' : (c₂ + 1) ≤ (δ / 3) * (d : ℝ) ^ (β - β₁) := by
            have := mul_le_mul_of_nonneg_left hpow hδ.le
            linarith [show δ * ((3 * (c₂ + 1)) / δ) = 3 * (c₂ + 1) by field_simp [hδ.ne']]
          exact mul_le_mul_of_nonneg_right hpow' (Real.rpow_nonneg hd_pos.le _)
        rw [mul_assoc, ← Real.rpow_add hd_pos, sub_add_cancel] at hmul
        have hlt : c₂ * (d : ℝ) ^ β₁ < (c₂ + 1) * (d : ℝ) ^ β₁ := by
          have : 0 < (d : ℝ) ^ β₁ := Real.rpow_pos_of_pos hd_pos _
          linarith
        exact hlt.le.trans hmul
      have hpos_eps : 0 < (δ / 3) * ε⁻¹ ^ α :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos (inv_pos.mpr hε) _)
      linarith
    · have heps_ge : (3 * (C_bnd + 1) / δ) ^ (1 / α) ≤ ε⁻¹ := by
        have h1' : K ≤ ε⁻¹ := by
          have hA0 : 0 ≤ A := hA_pos.le
          linarith
        exact (le_trans (le_max_right _ _) hK1_le).trans h1'
      have heps_pow : 3 * (C_bnd + 1) / δ ≤ ε⁻¹ ^ α := by
        calc 3 * (C_bnd + 1) / δ
            = ((3 * (C_bnd + 1) / δ) ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
          _ ≤ ε⁻¹ ^ α := Real.rpow_le_rpow (by positivity) heps_ge hα_pos.le
      have hc2_le : c₂ * (d : ℝ) ^ β₁ ≤ C_bnd := by
        have hpow_le : (d : ℝ) ^ β₁ ≤ B ^ β₁ := Real.rpow_le_rpow hd_pos.le hB_gt.le hβ₁.le
        exact (mul_le_mul_of_nonneg_left hpow_le hc₂).trans
          (le_trans (le_max_left _ _) (le_max_right _ _))
      have hlt_eps : C_bnd < (δ / 3) * ε⁻¹ ^ α := by
        have hmul := mul_le_mul_of_nonneg_left heps_pow (show 0 ≤ δ / 3 by positivity)
        have hsimpl : (δ / 3) * (3 * (C_bnd + 1) / δ) = C_bnd + 1 := by field_simp [hδ.ne']
        linarith
      have hpos_d : 0 < (δ / 3) * (d : ℝ) ^ β :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos hd_pos _)
      linarith
  have h3 : c₃ < (δ / 3) * (ε⁻¹ ^ α + (d : ℝ) ^ β) := by
    rcases le_or_gt (max 1 ((3 * (C_bnd + 1) / δ) ^ (1 / α))) ε⁻¹ with hge | hlt
    · have heps_ge : (3 * (C_bnd + 1) / δ) ^ (1 / α) ≤ ε⁻¹ := (le_max_right _ _).trans hge
      have heps_pow : 3 * (C_bnd + 1) / δ ≤ ε⁻¹ ^ α := by
        calc 3 * (C_bnd + 1) / δ
            = ((3 * (C_bnd + 1) / δ) ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
          _ ≤ ε⁻¹ ^ α := Real.rpow_le_rpow (by positivity) heps_ge hα_pos.le
      have hlt_eps : C_bnd < (δ / 3) * ε⁻¹ ^ α := by
        have hmul := mul_le_mul_of_nonneg_left heps_pow (show 0 ≤ δ / 3 by positivity)
        have hsimpl : (δ / 3) * (3 * (C_bnd + 1) / δ) = C_bnd + 1 := by field_simp [hδ.ne']
        linarith
      have hc3_le : c₃ ≤ C_bnd := le_trans (le_max_right _ _) (le_max_right _ _)
      have hpos_d : 0 < (δ / 3) * (d : ℝ) ^ β :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos hd_pos _)
      linarith
    · have hd_ge : (3 * (C_bnd + 1) / δ) ^ (1 / β) ≤ (d : ℝ) := by
        have h1' : max 1 ((3 * (C_bnd + 1) / δ) ^ (1 / β)) ≤ (d : ℝ) := by
          have hA0 : 0 ≤ A := hA_pos.le
          have hB0 : 0 ≤ B := hB_pos.le
          dsimp [K] at hM
          linarith
        exact (le_max_right _ _).trans h1'
      have hd_pow : 3 * (C_bnd + 1) / δ ≤ (d : ℝ) ^ β := by
        calc 3 * (C_bnd + 1) / δ
            = ((3 * (C_bnd + 1) / δ) ^ (1 / β)) ^ β := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
          _ ≤ (d : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hd_ge hβ_pos.le
      have hlt_d : C_bnd < (δ / 3) * (d : ℝ) ^ β := by
        have hmul := mul_le_mul_of_nonneg_left hd_pow (show 0 ≤ δ / 3 by positivity)
        have hsimpl : (δ / 3) * (3 * (C_bnd + 1) / δ) = C_bnd + 1 := by field_simp [hδ.ne']
        linarith
      have hc3_le : c₃ ≤ C_bnd := le_trans (le_max_right _ _) (le_max_right _ _)
      have hpos_eps : 0 < (δ / 3) * ε⁻¹ ^ α :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos (inv_pos.mpr hε) _)
      linarith
  linarith

/-- `EReal` liminf strict inequality characterization for
`Real.log (g j)⁻¹ / Real.log (j : ℝ)`. -/
theorem ereal_one_lt_liminf_log_div_iff (g : ℕ → ℝ) :
    (1 : EReal) <
        Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop ↔
      ∃ α : ℝ, 1 < α ∧ ∀ᶠ j : ℕ in atTop, α * Real.log (j : ℝ) ≤ Real.log (g j)⁻¹ := by
  let u : ℕ → ℝ := fun j ↦ Real.log (g j)⁻¹ / Real.log (j : ℝ)
  constructor
  · intro hlim
    have h1 : ((1 : ℝ) : EReal) < Filter.liminf (fun j : ℕ ↦ (u j : EReal)) atTop := hlim
    obtain ⟨α, h1α, hα_lt⟩ := EReal.exists_between_coe_real h1
    have hα : 1 < α := EReal.coe_lt_coe_iff.mp h1α
    refine ⟨α, hα, ?_⟩
    have hev := Filter.eventually_lt_of_lt_liminf hα_lt
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with j hj_lt hj2
    have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
    have hlt_real : α < u j := EReal.coe_lt_coe_iff.mp hj_lt
    exact ((lt_div_iff₀ hlog_pos).mp hlt_real).le
  · rintro ⟨α, hα, hev⟩
    have hα_lt : (1 : EReal) < (α : EReal) := EReal.coe_lt_coe_iff.mpr hα
    have hle_ev : ∀ᶠ j : ℕ in atTop, (α : EReal) ≤ (u j : EReal) := by
      filter_upwards [hev, Filter.eventually_ge_atTop 2] with j hj hj2
      have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
      exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hlog_pos).mpr hj)
    exact lt_of_lt_of_le hα_lt (Filter.le_liminf_of_le (by isBoundedDefault) hle_ev)

/-- `EReal` liminf nonstrict inequality characterization for
`Real.log (g j)⁻¹ / Real.log (j : ℝ)`. -/
theorem ereal_one_le_liminf_log_div_iff (g : ℕ → ℝ) :
    (1 : EReal) ≤
        Filter.liminf (fun j : ℕ ↦ ((Real.log (g j)⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop ↔
      ∀ α : ℝ, α < 1 → ∀ᶠ j : ℕ in atTop, α * Real.log (j : ℝ) ≤ Real.log (g j)⁻¹ := by
  let u : ℕ → ℝ := fun j ↦ Real.log (g j)⁻¹ / Real.log (j : ℝ)
  constructor
  · intro hlim α hα
    have hα_lt : (α : EReal) < (1 : EReal) := EReal.coe_lt_coe_iff.mpr hα
    have hev := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hα_lt hlim)
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with j hj_lt hj2
    have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
    have hlt_real : α < u j := EReal.coe_lt_coe_iff.mp hj_lt
    exact ((lt_div_iff₀ hlog_pos).mp hlt_real).le
  · intro hall
    by_contra hlt
    push Not at hlt
    obtain ⟨α, hlim_lt, hα1⟩ := EReal.exists_between_coe_real hlt
    have hα : α < 1 := EReal.coe_lt_coe_iff.mp hα1
    have hle_ev : ∀ᶠ j : ℕ in atTop, (α : EReal) ≤ (u j : EReal) := by
      filter_upwards [hall α hα, Filter.eventually_ge_atTop 2] with j hj hj2
      have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
      exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hlog_pos).mpr hj)
    have hle_lim : (α : EReal) ≤ Filter.liminf (fun j : ℕ ↦ (u j : EReal)) atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault) hle_ev
    exact not_lt_of_ge hle_lim hlim_lt

end LogPlusAndHelpers

/-! ### 2. Product-Weight Complexity Setup, Factor Bounds, and Trace-Power Upper Bound -/

section ProductWeightCore

/-- Worst-case information complexity $n^\star(\varepsilon, d; \Lambda^{\mathrm{all}})$ for a
family of periodic smoothness spaces `PeriodicSobolevSpace d (ω d)`. -/
noncomputable def prodWorstAll (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (star : ErrorCriterion) (d : ℕ) (ε : ℝ) : ℕ :=
  infoComplexity
    (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
    star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε

/-- Definitional unfolding of `prodWorstAll`. -/
theorem prodWorstAll_def (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)] [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (star : ErrorCriterion) (d : ℕ) (ε : ℝ) :
    prodWorstAll ω star d ε =
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
        star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε := by rfl

/-- Univariate partition-function factor $Z_j(\tau) := \sum_{m \in \mathbb{Z}} w_j(m)^\tau$. -/
noncomputable def prodFactor (w : ℕ → ℤ → ℝ) (j : ℕ) (τ : ℝ) : ℝ :=
  ∑' m : ℤ, w j m ^ τ

/-- Definitional unfolding of `prodFactor`. -/
theorem prodFactor_def (w : ℕ → ℤ → ℝ) (j : ℕ) (τ : ℝ) :
    prodFactor w j τ = ∑' m : ℤ, w j m ^ τ := by rfl

private lemma summable_and_tsum_prod_fin (d : ℕ) (f : ℕ → ℤ → ℝ)
    (hf_nn : ∀ j m, 0 ≤ f j m) (hf_sum : ∀ j, Summable (f j)) :
    (Summable fun h : Fin d → ℤ ↦ ∏ j : Fin d, f j.1 (h j)) ∧
      ∑' h : Fin d → ℤ, (∏ j : Fin d, f j.1 (h j)) = ∏ j : Fin d, ∑' m : ℤ, f j.1 m := by
  induction d generalizing f with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype]
    simp
  | succ d ih =>
    let f' : ℕ → ℤ → ℝ := fun j m ↦ f (j + 1) m
    obtain ⟨ih_sum, ih_tsum⟩ := ih f' (fun j m ↦ hf_nn (j + 1) m) (fun j ↦ hf_sum (j + 1))
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ
    have hfactor : ∀ p : ℤ × (Fin d → ℤ),
        (∏ j : Fin (d + 1), f j.1 (e p j)) = f 0 p.1 * ∏ j : Fin d, f' j.1 (p.2 j) := by
      intro ⟨m, h'⟩
      rw [Fin.prod_univ_succ]
      simp [e, f']
    have hprod_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦
        f 0 p.1 * ∏ j : Fin d, f' j.1 (p.2 j) :=
      Summable.mul_of_nonneg (hf_sum 0) ih_sum
        (fun _ ↦ hf_nn 0 _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _ _)
    have hsum_succ : Summable fun h : Fin (d + 1) → ℤ ↦ ∏ j : Fin (d + 1), f j.1 (h j) :=
      e.summable_iff.mp (hprod_sum.congr fun p ↦ (hfactor p).symm)
    refine ⟨hsum_succ, ?_⟩
    rw [← e.tsum_eq, tsum_congr hfactor, ← (hf_sum 0).tsum_mul_tsum ih_sum hprod_sum,
      ih_tsum, Fin.prod_univ_succ]
    rfl

private lemma tsum_int_split_zero {f : ℤ → ℝ} (hf : Summable f) :
    ∑' m : ℤ, f m = f 0 + ∑' m : ℤ, (if m = 0 then (0 : ℝ) else f m) := by
  have h0 : Summable fun m : ℤ ↦ if m = 0 then f 0 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ite_eq_right (by simpa using hm)
  have h1 : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else f m := by
    have heq : (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else f m) =
        fun m ↦ f m - (if m = 0 then f 0 else 0) := funext fun m ↦ by
      split_ifs with hm <;> simp [hm]
    rw [heq]
    exact hf.sub h0
  have hsplit : (fun m : ℤ ↦ f m) =
      fun m ↦ (if m = 0 then f 0 else 0) + (if m = 0 then (0 : ℝ) else f m) := funext fun m ↦ by
    split_ifs with hm <;> simp [hm]
  conv_lhs => rw [hsplit]
  rw [h0.tsum_add h1, tsum_ite_eq]

/-- Summability of $m \mapsto w_j(m)^\tau$ and nonzero-tail bound for $\tau \ge \tau_0$. -/
theorem prodFactor_summable {w : ℕ → ℤ → ℝ} {g : ℕ → ℝ} {τ₀ C₀ τ : ℝ}
    (hg_pos : ∀ j, 0 < g j) (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1)
    (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j) (hτ0 : 0 < τ₀)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hτ_ge : τ₀ ≤ τ) (j : ℕ) :
    Summable (fun m : ℤ ↦ w j m ^ τ) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ) ≤ C₀ * g j ^ τ := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ0 hτ_ge
  have hpt : ∀ m : ℤ, m ≠ 0 → w j m ^ τ ≤ g j ^ (τ - τ₀) * w j m ^ τ₀ := by
    intro m hm
    rcases eq_or_lt_of_le (hw_nn j m) with hwm0 | hwm_pos
    · rw [← hwm0, Real.zero_rpow hτ_pos.ne', Real.zero_rpow hτ0.ne', mul_zero]
    · have hdiv_pos : 0 < w j m / g j := div_pos hwm_pos (hg_pos j)
      have hdiv_le1 : w j m / g j ≤ 1 := (div_le_one (hg_pos j)).mpr (hw_le j m hm)
      have hrpow := Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le1 hτ_ge
      have hmul := mul_le_mul_of_nonneg_right hrpow (Real.rpow_pos_of_pos (hg_pos j) τ).le
      rw [Real.div_rpow (hw_nn j m) (hg_pos j).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hg_pos j) τ).ne'] at hmul
      rw [Real.div_rpow (hw_nn j m) (hg_pos j).le] at hmul
      calc w j m ^ τ ≤ (w j m ^ τ₀ / g j ^ τ₀) * g j ^ τ := hmul
        _ = (g j ^ τ / g j ^ τ₀) * w j m ^ τ₀ := by ring
        _ = g j ^ (τ - τ₀) * w j m ^ τ₀ := by rw [← Real.rpow_sub (hg_pos j)]
  have hdom : Summable fun m : ℤ ↦ (if m = 0 then (1 : ℝ) else 0) +
      g j ^ (τ - τ₀) * (if m = 0 then (0 : ℝ) else w j m ^ τ₀) := by
    refine Summable.add (summable_of_ne_finset_zero
      (f := fun m : ℤ ↦ if m = 0 then (1 : ℝ) else 0) (s := {0}) fun m hm ↦
      ite_eq_right (by simpa using hm)) ?_
    refine ((hw_tau j).1.sub (summable_of_ne_finset_zero
      (f := fun m : ℤ ↦ if m = 0 then w j m ^ τ₀ else 0) (s := {0}) fun m hm ↦
      ite_eq_right (by simpa using hm))).congr (fun m ↦ ?_) |>.mul_left _
    split_ifs with hm <;> simp [hm]
  have hsum : Summable fun m : ℤ ↦ w j m ^ τ := by
    refine hdom.of_nonneg_of_le (fun m ↦ Real.rpow_nonneg (hw_nn j m) τ) fun m ↦ ?_
    by_cases hm : m = 0
    · simp [hm, hw0 j]
    · simp only [hm, ↓reduceIte, zero_add]
      exact hpt m hm
  have hsum_ne : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m ^ τ := by
    refine (hsum.sub (summable_of_ne_finset_zero
      (f := fun m : ℤ ↦ if m = 0 then w j m ^ τ else 0) (s := {0}) fun m hm ↦
      ite_eq_right (by simpa using hm))).congr fun m ↦ ?_
    split_ifs with hm <;> simp [hm, hw0 j]
  have hsum_ne0 : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m ^ τ₀ := by
    refine ((hw_tau j).1.sub (summable_of_ne_finset_zero
      (f := fun m : ℤ ↦ if m = 0 then w j m ^ τ₀ else 0) (s := {0}) fun m hm ↦
      ite_eq_right (by simpa using hm))).congr fun m ↦ ?_
    split_ifs with hm <;> simp [hm, hw0 j]
  refine ⟨hsum, ?_⟩
  calc (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ)
      ≤ ∑' m : ℤ, g j ^ (τ - τ₀) * (if m = 0 then (0 : ℝ) else w j m ^ τ₀) :=
        hsum_ne.tsum_le_tsum (fun m ↦ by
          by_cases hm : m = 0
          · simp [hm]
          · simp only [hm, ↓reduceIte]; exact hpt m hm) (hsum_ne0.mul_left _)
    _ = g j ^ (τ - τ₀) * ∑' m : ℤ, (if m = 0 then (0 : ℝ) else w j m ^ τ₀) := tsum_mul_left
    _ ≤ g j ^ (τ - τ₀) * (C₀ * g j ^ τ₀) :=
        mul_le_mul_of_nonneg_left (hw_tau j).2 (Real.rpow_nonneg (hg_pos j).le _)
    _ = C₀ * g j ^ τ := by
        rw [mul_left_comm, ← Real.rpow_add (hg_pos j), sub_add_cancel]

/-- Lower bound `1 + 2 * g j ^ τ ≤ prodFactor w j τ` for `τ ≥ τ₀`. -/
theorem prodFactor_ge {w : ℕ → ℤ → ℝ} {g : ℕ → ℝ} {τ₀ C₀ τ : ℝ}
    (hg_pos : ∀ j, 0 < g j) (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1)
    (hw1 : ∀ j, w j 1 = g j) (hwm1 : ∀ j, w j (-1) = g j)
    (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j) (hτ0 : 0 < τ₀)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hτ_ge : τ₀ ≤ τ) (j : ℕ) :
    1 + 2 * g j ^ τ ≤ prodFactor w j τ := by
  have hsum := (prodFactor_summable hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ_ge j).1
  let s : Finset ℤ := {0, 1, -1}
  have h01 : (0 : ℤ) ∉ ({1, -1} : Finset ℤ) := by decide
  have h1m : (1 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
  have hs : ∑ m ∈ s, w j m ^ τ = 1 + 2 * g j ^ τ := by
    simp only [s, Finset.sum_insert h01, Finset.sum_insert h1m, Finset.sum_singleton,
      hw0 j, hw1 j, hwm1 j, Real.one_rpow]
    ring
  rw [← hs, prodFactor_def]
  exact hsum.sum_le_tsum s fun m _ ↦ Real.rpow_nonneg (hw_nn j m) τ

/-- Upper bound `prodFactor w j τ ≤ 1 + C₀ * g j ^ τ` for `τ ≥ τ₀`. -/
theorem prodFactor_le {w : ℕ → ℤ → ℝ} {g : ℕ → ℝ} {τ₀ C₀ τ : ℝ}
    (hg_pos : ∀ j, 0 < g j) (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1)
    (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j) (hτ0 : 0 < τ₀)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hτ_ge : τ₀ ≤ τ) (j : ℕ) :
    prodFactor w j τ ≤ 1 + C₀ * g j ^ τ := by
  obtain ⟨hsum, htail⟩ := prodFactor_summable hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ_ge j
  rw [prodFactor_def, tsum_int_split_zero hsum, hw0 j, Real.one_rpow]
  linarith

/-- Lower bound `1 + c₆ * g j ^ τ ≤ prodFactor w j τ / prodFactor w j 1 ^ τ` for `τ ∈ [τ₀, 1)`. -/
theorem prodFactor_ratio_ge {w : ℕ → ℤ → ℝ} {g : ℕ → ℝ} {τ₀ C₀ τ : ℝ}
    (hg0 : g 0 ≤ 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1) (hw1 : ∀ j, w j 1 = g j)
    (hwm1 : ∀ j, w j (-1) = g j) (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hτ_ge : τ₀ ≤ τ) (hτ_lt : τ < 1) :
    ∃ c₆ : ℝ, 0 < c₆ ∧ ∀ j : ℕ, 1 + c₆ * g j ^ τ ≤ prodFactor w j τ / prodFactor w j 1 ^ τ := by
  have hC₀_ge2 : 2 ≤ C₀ := by
    have hsum1 := prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau le_rfl 0
    have hsum2 := prodFactor_le hg_pos hw_nn hw0 hw_le hτ0 hw_tau le_rfl 0
    have hg0_pos : 0 < g 0 ^ τ₀ := Real.rpow_pos_of_pos (hg_pos 0) τ₀
    nlinarith
  have hC₀_pos : 0 < C₀ := by linarith
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ_lt
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ0 hτ_ge
  let u₀ : ℝ := C₀ / (1 + C₀)
  have hu₀_pos : 0 < u₀ := div_pos hC₀_pos (by linarith)
  have hu₀_lt1 : u₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hc₆_pos : 0 < (1 - u₀ ^ (1 - τ)) * (2 / (1 + C₀)) ^ τ := by
    have hpow_lt1 : u₀ ^ (1 - τ) < 1 := Real.rpow_lt_one hu₀_pos.le hu₀_lt1 h1τ
    exact mul_pos (sub_pos.mpr hpow_lt1) (Real.rpow_pos_of_pos (by positivity) τ)
  refine ⟨(1 - u₀ ^ (1 - τ)) * (2 / (1 + C₀)) ^ τ, hc₆_pos, fun j ↦ ?_⟩
  have hsum1 := (prodFactor_summable hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ1.le j).1
  have hsumτ := (prodFactor_summable hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ_ge j).1
  let M : ℝ := ∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m
  let Mτ : ℝ := ∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ
  have hM_sum : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m := by
    refine (hsum1.sub (summable_of_ne_finset_zero
      (f := fun m : ℤ ↦ if m = 0 then w j m ^ (1 : ℝ) else 0) (s := {0}) fun m hm ↦
      ite_eq_right (by simpa using hm))).congr fun m ↦ ?_
    split_ifs with hm <;> simp [hm, hw0 j]
  have hMτ_sum : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m ^ τ := by
    refine (hsumτ.sub (summable_of_ne_finset_zero
      (f := fun m : ℤ ↦ if m = 0 then w j m ^ τ else 0) (s := {0}) fun m hm ↦
      ite_eq_right (by simpa using hm))).congr fun m ↦ ?_
    split_ifs with hm <;> simp [hm, hw0 j]
  have hZ1_eq : prodFactor w j 1 = 1 + M := by
    rw [prodFactor_def, tsum_int_split_zero (by simpa only [Real.rpow_one] using hsum1), hw0 j]
    simp only [Real.rpow_one, M]
  have hZτ_eq : prodFactor w j τ = 1 + Mτ := by
    rw [prodFactor_def, tsum_int_split_zero hsumτ, hw0 j, Real.one_rpow]
  have hM_ge : 2 * g j ≤ M := by
    have h1 := prodFactor_ge hg_pos hw_nn hw0 hw1 hwm1 hw_le hτ0 hw_tau hτ1.le j
    rw [hZ1_eq, Real.rpow_one] at h1
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos zero_lt_two (hg_pos j)) hM_ge
  have hM_le : M ≤ C₀ * g j := by
    have h1 := (prodFactor_summable hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ1.le j).2
    simpa only [Real.rpow_one] using h1
  have hg_le1 : g j ≤ 1 := (hg_anti (Nat.zero_le j)).trans hg0
  have hM_le_C₀ : M ≤ C₀ := hM_le.trans (mul_le_of_le_one_right hC₀_pos.le hg_le1)
  have hMτ_ge : M ^ τ ≤ Mτ := by
    have hterm : ∀ m : ℤ,
        M ^ (τ - 1) * (if m = 0 then (0 : ℝ) else w j m) ≤
          (if m = 0 then (0 : ℝ) else w j m ^ τ) := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        rcases eq_or_lt_of_le (hw_nn j m) with hwm0 | hwm_pos
        · rw [← hwm0, mul_zero, Real.zero_rpow hτ_pos.ne']
        · have hle_M : w j m ≤ M := by
            have hsingle := hM_sum.le_tsum m fun k _ ↦ by
              split_ifs <;> simp [hw_nn j k]
            simpa only [hm, ↓reduceIte] using hsingle
          have hdiv_pos : 0 < w j m / M := div_pos hwm_pos hM_pos
          have hdiv_le1 : w j m / M ≤ 1 := (div_le_one hM_pos).mpr hle_M
          have hrpow := Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le1 hτ_lt.le
          rw [Real.rpow_one, Real.div_rpow (hw_nn j m) hM_pos.le] at hrpow
          have hmul := mul_le_mul_of_nonneg_right hrpow (Real.rpow_pos_of_pos hM_pos τ).le
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hM_pos τ).ne'] at hmul
          calc M ^ (τ - 1) * w j m = (w j m / M) * M ^ τ := by
                rw [Real.rpow_sub hM_pos, Real.rpow_one]; ring
            _ ≤ w j m ^ τ := hmul
    calc M ^ τ = M ^ (τ - 1) * M := by
          rw [← Real.rpow_add_one hM_pos.ne']; congr 1; ring
      _ = ∑' m : ℤ, M ^ (τ - 1) * (if m = 0 then (0 : ℝ) else w j m) := tsum_mul_left.symm
      _ ≤ Mτ := (hM_sum.mul_left _).tsum_le_tsum hterm hMτ_sum
  let u : ℝ := M / (1 + M)
  have hu_pos : 0 < u := div_pos hM_pos (by linarith)
  have hu_le_u₀ : u ≤ u₀ := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h1u_nn : 0 ≤ 1 - u := by
    have : u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have h1u_le1 : 1 - u ≤ 1 := by linarith
  have h1u_rpow : 1 - u ≤ (1 - u) ^ τ := by
    rcases eq_or_lt_of_le h1u_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow hτ_pos.ne']
    · calc 1 - u = (1 - u) ^ (1 : ℝ) := (Real.rpow_one (1 - u)).symm
        _ ≤ (1 - u) ^ τ := Real.rpow_le_rpow_of_exponent_ge hpos h1u_le1 hτ_lt.le
  have hratio_ge : (1 - u) ^ τ + u ^ τ ≤ prodFactor w j τ / prodFactor w j 1 ^ τ := by
    rw [hZ1_eq, hZτ_eq]
    have hsplit : (1 - u) ^ τ + u ^ τ = (1 + M ^ τ) / (1 + M) ^ τ := by
      have h1u_eq : 1 - u = 1 / (1 + M) := by
        dsimp [u]
        field_simp [show 1 + M ≠ 0 by linarith]
        ring
      rw [h1u_eq, Real.div_rpow zero_le_one (by linarith), Real.one_rpow,
        Real.div_rpow hM_pos.le (by linarith), ← add_div]
    rw [hsplit]
    exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos (by linarith) τ).le
  have hu_ge_g : (2 / (1 + C₀)) * g j ≤ u := by
    have h1M_le : 1 + M ≤ 1 + C₀ := by linarith
    calc (2 / (1 + C₀)) * g j = (2 * g j) / (1 + C₀) := by ring
      _ ≤ M / (1 + C₀) := div_le_div_of_nonneg_right hM_ge (by linarith)
      _ ≤ M / (1 + M) := div_le_div_of_nonneg_left hM_pos.le (by linarith) h1M_le
  have hu_sub : u ^ τ - u = u ^ τ * (1 - u ^ (1 - τ)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
  have h1_sub_ge : 1 - u₀ ^ (1 - τ) ≤ 1 - u ^ (1 - τ) := by
    have := Real.rpow_le_rpow hu_pos.le hu_le_u₀ h1τ.le
    linarith
  have huτ_ge : (2 / (1 + C₀)) ^ τ * g j ^ τ ≤ u ^ τ := by
    have hnn : 0 ≤ (2 / (1 + C₀)) * g j :=
      mul_nonneg (div_nonneg zero_le_two (by linarith)) (hg_pos j).le
    rw [← Real.mul_rpow (by positivity) (hg_pos j).le]
    exact Real.rpow_le_rpow hnn hu_ge_g hτ_pos.le
  have hfinal : (1 - u₀ ^ (1 - τ)) * (2 / (1 + C₀)) ^ τ * g j ^ τ ≤ (1 - u) ^ τ + u ^ τ - 1 := by
    calc (1 - u₀ ^ (1 - τ)) * (2 / (1 + C₀)) ^ τ * g j ^ τ
        = ((2 / (1 + C₀)) ^ τ * g j ^ τ) * (1 - u₀ ^ (1 - τ)) := by ring
      _ ≤ u ^ τ * (1 - u ^ (1 - τ)) := by
          have h1u0 : 0 ≤ 1 - u₀ ^ (1 - τ) :=
            sub_nonneg.mpr (Real.rpow_le_one hu₀_pos.le hu₀_lt1.le h1τ.le)
          exact mul_le_mul huτ_ge h1_sub_ge h1u0 (Real.rpow_pos_of_pos hu_pos τ).le
      _ = u ^ τ - u := hu_sub.symm
      _ ≤ (1 - u) ^ τ + u ^ τ - 1 := by linarith
  linarith

/-- Product factorization of the $\tau$-power trace for `τ ≥ τ₀`. -/
theorem tsum_prod_rpow_eq {ω : (d : ℕ) → (Fin d → ℤ) → ℝ}
    {w : ℕ → ℤ → ℝ} {g : ℕ → ℝ} {τ₀ C₀ τ : ℝ}
    (hg_pos : ∀ j, 0 < g j) (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1)
    (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j) (hτ0 : 0 < τ₀)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    (hτ_ge : τ₀ ≤ τ) (d : ℕ) :
    (Summable fun h : Fin d → ℤ ↦ ((ω d h ^ 2)⁻¹) ^ τ) ∧
      ∑' h : Fin d → ℤ, ((ω d h ^ 2)⁻¹) ^ τ = ∏ j : Fin d, prodFactor w j.1 τ := by
  have heq : (fun h : Fin d → ℤ ↦ ((ω d h ^ 2)⁻¹) ^ τ) =
      fun h : Fin d → ℤ ↦ ∏ j : Fin d, w j.1 (h j) ^ τ := funext fun h ↦ by
    rw [hw_prod d h, finset_prod_rpow Finset.univ (fun j _ ↦ hw_nn j.1 (h j)) τ]
  rw [heq]
  exact summable_and_tsum_prod_fin d (fun j m ↦ w j m ^ τ)
    (fun j m ↦ Real.rpow_nonneg (hw_nn j m) τ)
    fun j ↦ (prodFactor_summable hg_pos hw_nn hw0 hw_le hτ0 hw_tau hτ_ge j).1

/-- Initial error lower bound $1 \le e(0, \mathrm{APP}_{\infty, d})$ for product weights. -/
theorem product_initialErr_ge_one (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [hω_sum : ∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (hw0 : ∀ j, w j 0 = 1)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ initialErr ℂ (periodicEmbeddingInfty d (ω d)) := by
  rw [initialErr_periodicEmbeddingInfty d hd]
  refine Real.one_le_sqrt.mpr ?_
  have h0 : (ω d 0 ^ 2)⁻¹ = 1 := by
    rw [hw_prod d 0]
    exact Finset.prod_eq_one fun j _ ↦ hw0 j.1
  have hle := (hω_sum d).out.le_tsum 0 fun h _ ↦ inv_nonneg.mpr (hω_pos d |>.out h).le
  linarith

private lemma exists_product_err_le (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    {d : ℕ} (hd : 1 ≤ d) (star : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d (ω d)) n InfoClass.all ≤
      ε * criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) := by
  let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (ω d))
  have hcri_pos : 0 < criVal star e₀ := by
    cases star with
    | abs => simp
    | nor => simp only [criVal_nor]; exact initialErr_periodicEmbeddingInfty_pos d hd (ω d)
  have hδ_pos : 0 < ε * criVal star e₀ := mul_pos hε hcri_pos
  have hlim : Tendsto
      (fun m : ℕ ↦ ∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd (ω d) k else 0)
      atTop (𝓝 0) := by
    have hsplit : ∀ m : ℕ,
        (∑ k ∈ Finset.range m, periodicEigenvalue d hd (ω d) k) +
          (∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd (ω d) k else 0) =
          ∑' k : ℕ, periodicEigenvalue d hd (ω d) k := by
      intro m
      have hite : (∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd (ω d) k else 0) =
          ∑' k : ℕ, periodicEigenvalue d hd (ω d) (k + m) := by
        have hinj : ∑' k : ℕ, (if m ≤ k + m then periodicEigenvalue d hd (ω d) (k + m) else 0) =
            ∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd (ω d) k else 0 :=
          (add_left_injective m).tsum_eq
            (f := fun k ↦ if m ≤ k then periodicEigenvalue d hd (ω d) k else 0) fun k hk ↦ by
              rw [Function.mem_support] at hk
              have hmk : m ≤ k := by
                by_contra h
                exact hk (ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'))
              exact ⟨k - m, Nat.sub_add_cancel hmk⟩
        rw [← hinj]
        exact tsum_congr fun k ↦ ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (Nat.le_add_left m k))
      rw [hite]
      exact (summable_periodicEigenvalue d hd (ω d)).sum_add_tsum_nat_add m
    have hconv := (summable_periodicEigenvalue d hd (ω d)).hasSum.tendsto_sum_nat
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, periodicEigenvalue d hd (ω d) k)).sub hconv
    rw [sub_self] at hsub
    exact hsub.congr fun m ↦ by linarith [hsplit m]
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hlim (Iio_mem_nhds (sq_pos_of_pos hδ_pos)))
  refine ⟨m₀, ?_⟩
  rw [minWorstCaseErr_all_periodicEmbeddingInfty d hd (ω d) m₀, Real.sqrt_le_iff]
  exact ⟨hδ_pos.le, (hm₀ m₀ le_rfl).le⟩

/-- Normalized information complexity is at most absolute information complexity because
$e(0, \mathrm{APP}_{\infty, d}) \ge 1$. -/
theorem product_nor_le_abs (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (hw0 : ∀ j, w j 0 = 1)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    prodWorstAll ω ErrorCriterion.nor d ε ≤ prodWorstAll ω ErrorCriterion.abs d ε := by
  let err : ℕ → ℝ := fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d))
    (UnitAddTorus (Fin d)) (periodicEmbeddingInfty d (ω d)) n InfoClass.all
  let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (ω d))
  have hatt := exists_product_err_le ω hd ErrorCriterion.abs hε
  have hmem : err (prodWorstAll ω ErrorCriterion.abs d ε) ≤
      ε * criVal ErrorCriterion.abs e₀ :=
    err_infoComplexity_le (eErr := err) (star := ErrorCriterion.abs) (e₀ := e₀) (ε := ε) hatt
  have he₀ : 1 ≤ e₀ := product_initialErr_ge_one ω w hw0 hw_prod hd
  have hnor : err (prodWorstAll ω ErrorCriterion.abs d ε) ≤
      ε * criVal ErrorCriterion.nor e₀ := by
    rw [criVal_abs, mul_one] at hmem
    rw [criVal_nor]
    exact hmem.trans (le_mul_of_one_le_right hε.le he₀)
  exact infoComplexity_le_of_err_le (eErr := err) (star := ErrorCriterion.nor) hnor

/-- Positivity `1 ≤ prodWorstAll ω star d ε` for `1 ≤ d` and `0 < ε < 1`. -/
theorem one_le_prodWorstAll (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (hw0 : ∀ j, w j 0 = 1)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    (star : ErrorCriterion) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    1 ≤ prodWorstAll ω star d ε := by
  by_contra hlt
  push Not at hlt
  have hn0 : prodWorstAll ω star d ε = 0 := by omega
  let err : ℕ → ℝ := fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d))
    (UnitAddTorus (Fin d)) (periodicEmbeddingInfty d (ω d)) n InfoClass.all
  let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (ω d))
  have hatt := exists_product_err_le ω hd star hε
  have hmem : err 0 ≤ ε * criVal star e₀ := by
    rw [← hn0]
    exact err_infoComplexity_le (eErr := err) (star := star) (e₀ := e₀) (ε := ε) hatt
  have herr0 : err 0 = e₀ :=
    minWorstCaseErr_zero_eq_initialErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d (ω d)) InfoClass.all
  rw [herr0] at hmem
  have he₀ : 1 ≤ e₀ := product_initialErr_ge_one ω w hw0 hw_prod hd
  cases star with
  | abs => rw [criVal_abs, mul_one] at hmem; linarith
  | nor =>
    rw [criVal_nor] at hmem
    have hmul : ε * e₀ < 1 * e₀ := mul_lt_mul_of_pos_right hε1 (by linarith)
    linarith

/-- Trace-power upper bound on information complexity for product-weight periodic spaces. -/
theorem product_infoComplexity_le_of_rpow_trace (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [hω_pos : ∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [hω_sum : ∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (g : ℕ → ℝ) (τ₀ C₀ : ℝ)
    (hg_pos : ∀ j, 0 < g j) (hw_nn : ∀ j m, 0 ≤ w j m) (hw0 : ∀ j, w j 0 = 1)
    (hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j) (hτ0 : 0 < τ₀)
    (hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ_ge : τ₀ ≤ τ) (hτ_lt : τ < 1)
    (star : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    (prodWorstAll ω star d ε : ℝ) ≤
      ε ^ (-(2 * τ) / (1 - τ)) *
        criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ^ (-(2 * τ) / (1 - τ)) *
        (∏ j : Fin d, prodFactor w j.1 τ) ^ (1 / (1 - τ)) := by
  classical
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ0 hτ_ge
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ_lt
  obtain ⟨hSτ_sum, hSτ_eq⟩ := tsum_prod_rpow_eq hg_pos hw_nn hw0 hw_le hτ0 hw_tau hw_prod hτ_ge d
  let Sτ : ℝ := ∏ j : Fin d, prodFactor w j.1 τ
  let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d (ω d))
  have hSτ_pos : 0 < Sτ := by
    dsimp only [Sτ]
    rw [← hSτ_eq]
    have h0 : ((ω d 0 ^ 2)⁻¹) ^ τ = 1 := by
      rw [hw_prod d 0, Finset.prod_eq_one (fun j _ ↦ hw0 j.1), Real.one_rpow]
    exact lt_of_lt_of_le zero_lt_one (h0 ▸ hSτ_sum.le_tsum 0 fun h _ ↦
      Real.rpow_nonneg (inv_nonneg.mpr (sq_nonneg (ω d h))) τ)
  have hcri_pos : 0 < criVal star e₀ := by
    cases star with
    | abs => simp
    | nor => simp only [criVal_nor]; exact initialErr_periodicEmbeddingInfty_pos d hd (ω d)
  let Bbound : ℝ := ε ^ (-(2 * τ) / (1 - τ)) * criVal star e₀ ^ (-(2 * τ) / (1 - τ)) *
    Sτ ^ (1 / (1 - τ))
  have hB_pos : 0 < Bbound := by positivity
  let t : ℝ := (Sτ / Bbound) ^ (1 / τ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hSτ_pos hB_pos) _
  have hfin : {h : Fin d → ℤ | t < (ω d h ^ 2)⁻¹}.Finite := by
    have hev : ∀ᶠ h : Fin d → ℤ in cofinite, (ω d h ^ 2)⁻¹ < t :=
      (hω_sum d).out.tendsto_cofinite_zero (Iio_mem_nhds ht_pos)
    refine Set.Finite.subset (s := {h : Fin d → ℤ | ¬ (ω d h ^ 2)⁻¹ < t}) ?_ fun h hh ↦
      not_lt.mpr (le_of_lt hh)
    simpa [Filter.Eventually, Filter.mem_cofinite, Set.compl_ofPred] using hev
  let B : Finset (Fin d → ℤ) := hfin.toFinset
  have hB_card : (B.card : ℝ) ≤ Bbound := by
    have ht_pow : t ^ τ = Sτ / Bbound := by
      dsimp [t]
      rw [← Real.rpow_mul (div_nonneg hSτ_pos.le hB_pos.le),
        one_div_mul_cancel hτ_pos.ne', Real.rpow_one]
    have hsum_B : (B.card : ℝ) * (Sτ / Bbound) ≤ Sτ := by
      rw [← ht_pow, ← nsmul_eq_mul, ← Finset.sum_const]
      calc ∑ _h ∈ B, t ^ τ
          ≤ ∑ h ∈ B, ((ω d h ^ 2)⁻¹) ^ τ := by
            refine Finset.sum_le_sum fun h hh ↦ ?_
            have hmem : t < (ω d h ^ 2)⁻¹ := (Finite.mem_toFinset hfin).mp hh
            exact Real.rpow_le_rpow ht_pos.le hmem.le hτ_pos.le
        _ ≤ ∑' h : Fin d → ℤ, ((ω d h ^ 2)⁻¹) ^ τ :=
            hSτ_sum.sum_le_tsum B fun h _ ↦ Real.rpow_nonneg (inv_nonneg.mpr (sq_nonneg _)) τ
        _ = Sτ := hSτ_eq
    rw [mul_div_assoc', div_le_iff₀ hB_pos, mul_comm] at hsum_B
    exact ((le_div_iff₀' hSτ_pos).mpr hsum_B).trans_eq (mul_div_cancel_left₀ _ hSτ_pos.ne')
  have herr_le : minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d (ω d)) B.card InfoClass.all ≤ ε * criVal star e₀ := by
    refine (minWorstCaseErr_all_le_of_finset (ω d) B).trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have htail_sum : Summable fun h : Fin d → ℤ ↦ if h ∉ B then (ω d h ^ 2)⁻¹ else 0 :=
      (hω_sum d).out.of_nonneg_of_le
        (fun h ↦ by by_cases hh : h ∈ B <;> simp [hh, sq_nonneg])
        (fun h ↦ by by_cases hh : h ∈ B <;> simp [hh, sq_nonneg])
    have hdom_sum : Summable fun h : Fin d → ℤ ↦ t ^ (1 - τ) * ((ω d h ^ 2)⁻¹) ^ τ :=
      hSτ_sum.mul_left _
    have hterm_le : ∀ h : Fin d → ℤ,
        (if h ∉ B then (ω d h ^ 2)⁻¹ else 0) ≤ t ^ (1 - τ) * ((ω d h ^ 2)⁻¹) ^ τ := by
      intro h
      by_cases hh : h ∈ B
      · simp only [hh, not_true_eq_false, ↓reduceIte]
        exact mul_nonneg (Real.rpow_nonneg ht_pos.le _)
          (Real.rpow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _)
      · simp only [hh, not_false_eq_true, ↓reduceIte]
        have hle_t : (ω d h ^ 2)⁻¹ ≤ t := by
          have : h ∉ {x : Fin d → ℤ | t < (ω d x ^ 2)⁻¹} := fun hm ↦
            hh ((Finite.mem_toFinset hfin).mpr hm)
          exact not_lt.mp this
        have hw_pos : 0 < (ω d h ^ 2)⁻¹ := inv_pos.mpr ((hω_pos d).out h)
        calc (ω d h ^ 2)⁻¹
            = ((ω d h ^ 2)⁻¹) ^ (1 - τ) * ((ω d h ^ 2)⁻¹) ^ τ := by
              rw [← Real.rpow_add hw_pos, sub_add_cancel, Real.rpow_one]
          _ ≤ t ^ (1 - τ) * ((ω d h ^ 2)⁻¹) ^ τ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hw_pos.le hle_t h1τ.le)
                (Real.rpow_nonneg hw_pos.le τ)
    calc (∑' h : Fin d → ℤ, if h ∉ B then (ω d h ^ 2)⁻¹ else 0)
        ≤ ∑' h : Fin d → ℤ, t ^ (1 - τ) * ((ω d h ^ 2)⁻¹) ^ τ :=
          htail_sum.tsum_le_tsum hterm_le hdom_sum
      _ = t ^ (1 - τ) * Sτ := by rw [tsum_mul_left, hSτ_eq]
      _ = (ε * criVal star e₀) ^ 2 := by
          dsimp [t, Bbound]
          rw [← Real.rpow_mul (by positivity),
            Real.div_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hε.le, ← Real.rpow_mul hcri_pos.le, ← Real.rpow_mul hSτ_pos.le,
            show -(2 * τ) / (1 - τ) * (1 / τ * (1 - τ)) = -2 by field_simp [h1τ.ne', hτ_pos.ne'],
            show 1 / (1 - τ) * (1 / τ * (1 - τ)) = 1 / τ by field_simp [h1τ.ne', hτ_pos.ne'],
            div_eq_mul_inv, mul_inv, mul_inv, Real.rpow_neg hε.le, Real.rpow_neg hcri_pos.le,
            inv_inv, inv_inv]
          have hSτ_cancel : (Sτ ^ (1 / τ))⁻¹ * Sτ ^ (1 / τ) = 1 :=
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hSτ_pos _).ne'
          have hSτ_pow : Sτ ^ (1 / τ * (1 - τ)) * Sτ = Sτ ^ (1 / τ) := by
            rw [← Real.rpow_add_one hSτ_pos.ne']
            congr 1
            field_simp [hτ_pos.ne']
            ring
          calc Sτ ^ (1 / τ * (1 - τ)) *
                  (ε ^ (2 : ℝ) * criVal star e₀ ^ (2 : ℝ) * (Sτ ^ (1 / τ))⁻¹) * Sτ
              = (ε ^ (2 : ℝ) * criVal star e₀ ^ (2 : ℝ)) *
                  ((Sτ ^ (1 / τ))⁻¹ * (Sτ ^ (1 / τ * (1 - τ)) * Sτ)) := by ring
            _ = (ε * criVal star e₀) ^ 2 := by
                rw [hSτ_pow, hSτ_cancel, mul_one, ← Real.mul_rpow hε.le hcri_pos.le, Real.rpow_two]
  have hcomp_le : prodWorstAll ω star d ε ≤ B.card := infoComplexity_le_of_err_le herr_le
  exact (Nat.cast_le.mpr hcomp_le).trans hB_card

/-- Monotonicity from `abs` to `nor` for `ALG-(s, t)-WT` on product-weight spaces. -/
theorem algSTWT_nor_of_abs (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (w : ℕ → ℤ → ℝ) (hw0 : ∀ j, w j 0 = 1)
    (hw_prod : ∀ d (h : Fin d → ℤ), (ω d h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j))
    {s t : ℝ}
    (habs : IsAlgSTWT (prodWorstAll ω ErrorCriterion.abs) s t) :
    IsAlgSTWT (prodWorstAll ω ErrorCriterion.nor) s t := by
  intro δ hδ
  obtain ⟨M, hM⟩ := habs δ hδ
  refine ⟨M, fun d ε hd hε hε1 hlarge ↦ ?_⟩
  have h1_nor : (1 : ℝ) ≤ (prodWorstAll ω ErrorCriterion.nor d ε : ℝ) :=
    Nat.one_le_cast.mpr (one_le_prodWorstAll ω w hw0 hw_prod ErrorCriterion.nor hd hε hε1)
  have h_le : (prodWorstAll ω ErrorCriterion.nor d ε : ℝ) ≤
      (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) :=
    Nat.cast_le.mpr (product_nor_le_abs ω w hw0 hw_prod hd hε)
  have hlog_nn : 0 ≤ Real.log (prodWorstAll ω ErrorCriterion.nor d ε : ℝ) := Real.log_nonneg h1_nor
  have hlog_le : Real.log (prodWorstAll ω ErrorCriterion.nor d ε : ℝ) ≤
      Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) :=
    Real.log_le_log (by linarith) h_le
  have hden : 0 < ε⁻¹ ^ s + (d : ℝ) ^ t := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
    positivity
  have hdiv_nn : 0 ≤ Real.log (prodWorstAll ω ErrorCriterion.nor d ε : ℝ) /
      (ε⁻¹ ^ s + (d : ℝ) ^ t) := div_nonneg hlog_nn hden.le
  rw [abs_of_nonneg hdiv_nn]
  have habs_lt := hM d ε hd hε hε1 hlarge
  have hdiv_abs_nn : 0 ≤ Real.log (prodWorstAll ω ErrorCriterion.abs d ε : ℝ) /
      (ε⁻¹ ^ s + (d : ℝ) ^ t) :=
    div_nonneg (hlog_nn.trans hlog_le) hden.le
  rw [abs_of_nonneg hdiv_abs_nn] at habs_lt
  exact (div_le_div_of_nonneg_right hlog_le hden.le).trans_lt habs_lt

end ProductWeightCore

end Papers.arxiv_2304_14748
