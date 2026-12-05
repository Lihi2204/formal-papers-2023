module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2301_06806.IMAML

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Counterexamples for Source Discrepancies in `arXiv:2301.06806v1`

Self-contained Lean 4 counterexamples on canonical `Mathlib` and `TauCeti` carriers
(`TauCeti.moreauEnvelope`, `TauCeti.proximalMap`, `TauCeti.HasLipschitzGrad`, `StrongConvexOn`,
`HasGradientAt`, `ProbabilityTheory.uniformOn`, `Papers.arxiv_2301_06806.imamlMetaObj`) for
the compiled-source statement and proof discrepancies in Konstantin Mishchenko, Slavomír Hanzely,
and Peter Richtárik, *Convergence of First-Order Algorithms for Meta-Learning with Moreau Envelopes*
(`arXiv:2301.06806v1`, `arxiv.tex`).

## Main declarations

* `Papers.arxiv_2301_06806.quadTask`, `Papers.arxiv_2301_06806.quadTask_def`,
  `Papers.arxiv_2301_06806.quadTaskGrad`, `Papers.arxiv_2301_06806.quadTaskGrad_def`,
  `Papers.arxiv_2301_06806.taskMoreauEnv`, `Papers.arxiv_2301_06806.taskMoreauEnv_def`,
  `Papers.arxiv_2301_06806.taskProxGrad`, `Papers.arxiv_2301_06806.taskProxGrad_def`
* `Papers.arxiv_2301_06806.fomamlQuadStep`, `Papers.arxiv_2301_06806.fomamlQuadStep_def`,
  `Papers.arxiv_2301_06806.fomamlQuadIter`, `Papers.arxiv_2301_06806.fomamlQuadIter_def_zero`,
  `Papers.arxiv_2301_06806.fomamlQuadIter_def_succ`,
  `Papers.arxiv_2301_06806.fomamlQuadIter_zero`, `Papers.arxiv_2301_06806.fomamlQuadIter_succ`
* `Papers.arxiv_2301_06806.errata_thm5_stepsize_fomaml`,
  `Papers.arxiv_2301_06806.errata_thm5_stepsize_exact_prox`,
  `Papers.arxiv_2301_06806.errata_thm5_delta_unconstrained`
* `Papers.arxiv_2301_06806.errata_thm6_fomaml_variance_scale`,
  `Papers.arxiv_2301_06806.errata_thm6_delta_unconstrained`
* `Papers.arxiv_2301_06806.errata_lem4_missing_expectation`
* `Papers.arxiv_2301_06806.errata_remark_mismatched_stepsize`
* `Papers.arxiv_2301_06806.errata_lem2_nonconvex_large_alpha`,
  `Papers.arxiv_2301_06806.errata_lem3_nonconvex_large_alpha`
* `Papers.arxiv_2301_06806.errata_thm1_hessian_formula_discrepancy`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2301.06806v1`):

* `\label{th:convengence_of_mamlP_no_stepsize}` (lines 512–519; proof lines 1211–1304):
  `Papers.arxiv_2301_06806.errata_thm5_stepsize_fomaml`,
  `Papers.arxiv_2301_06806.errata_thm5_stepsize_exact_prox`,
  `Papers.arxiv_2301_06806.errata_thm5_delta_unconstrained`.
* `\label{th:nonconvex_fo_maml}` (lines 536–543; proof lines 1306–1391) and
  `\label{as:bounded_var}` (lines 528–534):
  `Papers.arxiv_2301_06806.errata_thm6_fomaml_variance_scale`,
  `Papers.arxiv_2301_06806.errata_thm6_delta_unconstrained`.
* `\label{lem:maml_approx_grad}` (lines 1076–1082):
  `Papers.arxiv_2301_06806.errata_lem4_missing_expectation`.
* `\label{lem:locstep_different}` (lines 856–862):
  `Papers.arxiv_2301_06806.errata_remark_mismatched_stepsize`.
* `\label{lem:approx_implicit}` (lines 391–400) and `\label{lem:explicit_grad_to_implicit}`
  (lines 493–498):
  `Papers.arxiv_2301_06806.errata_lem2_nonconvex_large_alpha`,
  `Papers.arxiv_2301_06806.errata_lem3_nonconvex_large_alpha`.
* `\label{th:imaml_nonconvex}` proof formula (lines 974–978):
  `Papers.arxiv_2301_06806.errata_thm1_hessian_formula_discrepancy`.

## Formalization Notes

1. **`\label{th:convengence_of_mamlP_no_stepsize}` outer stepsize factor `τ`**: Jensen's inequality
   at line 1238 introduces an extraneous factor `1 / τ`, weakening the outer stepsize bound from
   `β ≤ 1 / (4 * L)` to `β ≤ τ / (4 * L)`. For `τ = 12` and `1`-smooth `1`-strongly convex
   quadratics (`σ_*^2 = 0`), `β = 3 = τ / (4 * L)` causes divergence at step `k = 1` for both
   one-step FO-MAML (`errata_thm5_stepsize_fomaml`) and exact proximal steps (`δ = 0`,
   `errata_thm5_stepsize_exact_prox`).
2. **`\label{th:convengence_of_mamlP_no_stepsize}` and `\label{th:nonconvex_fo_maml}` missing
   `δ ≤ 1` assumption**: lines 1300 and 1371 invoke `0 ≤ δ ≤ 1` without assuming it in the
   theorem statements, allowing divergence on `f(x) = x ^ 2 / 2` for `δ = 10`
   (`errata_thm5_delta_unconstrained`) and `δ = 100` (`errata_thm6_delta_unconstrained`).
3. **`\label{th:nonconvex_fo_maml}` final variance scaling**: line 541 states
   `32 * β * (α * L) ^ 2 * (1 / |T_k| + (α * L) ^ 2 * δ ^ 2) * σ ^ 2` (and appendix line 1310
   prints `16 * β * (α * L) ^ 2 * ...` while omitting the `4 * (α * L) ^ 2 * δ ^ 2 * σ ^ 2`
   term), whereas line 1381 gives `16 * β * L * (1 / |T_k| + (α * L) ^ 2 * δ ^ 2) * σ ^ 2`;
   two-task FO-MAML with `α = 1 / 100`, `β = 1 / 16`, `τ = 1`, `k = 10000` refutes both printed
   formulas (`errata_thm6_fomaml_variance_scale`).
4. **`\label{lem:maml_approx_grad}` missing expectation (plus convexity and `δ ≤ 1`)**: the LHS
   omits `𝔼[...]` (`errata_lem4_missing_expectation`).
5. **`\label{lem:locstep_different}` missing geometric factor**: for `s ≥ 2`, `|α - γ| * L`
   is multiplied by `∑_{j=0}^{s-1} (γ * L) ^ j` (`errata_remark_mismatched_stepsize`).
6. **`\label{lem:approx_implicit}` and `\label{lem:explicit_grad_to_implicit}` missing
   proximal-regularity hypothesis (`ConvexOn` or `α * L < 1`)**: on coercive bounded-below
   `1`-smooth nonconvex losses with `α = 2 > 1 / L` and globally finite Moreau-Yosida infima,
   the Moreau envelope can fail to be differentiable (`errata_lem2_nonconvex_large_alpha`) and
   even at smooth points `y = z + α * f'(z)` need not imply `z = y - α * F'(y)` or `f'(z) = F'(y)`
   (`errata_lem3_nonconvex_large_alpha`).
7. **`\label{th:imaml_nonconvex}` intermediate formula**: line 976 drops the factor
   `f'(z(x₀)) = 14 / 375` in `z''(x₀) * f'(z(x₀))`, giving a negative expression at
   `z(x₀) = 2 / 5`, `α = 1 / 25` where the actual second derivative `φ''(x₀)` is positive
   (`errata_thm1_hessian_formula_discrepancy`). The nonconvexity statement of
   `\label{th:imaml_nonconvex}` itself remains valid for all `α > 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_06806

/-! ### Shared Quadratic Task Envelope and Smoothness Infrastructure -/

section QuadTask

/-- Shifted unit-curvature quadratic loss `f_c(x) = (x - c) ^ 2 / 2` on `ℝ`. -/
def quadTask (c x : ℝ) : ℝ := (x - c) ^ 2 / 2

/-- Definitional unfolding of `Papers.arxiv_2301_06806.quadTask`. -/
theorem quadTask_def (c x : ℝ) : quadTask c x = (x - c) ^ 2 / 2 := rfl

@[simp, grind =]
theorem quadTask_zero_center (x : ℝ) : quadTask 0 x = x ^ 2 / 2 := by
  simp [quadTask_def]

/-- Gradient field `g_c(x) = x - c` of `Papers.arxiv_2301_06806.quadTask`. -/
def quadTaskGrad (c x : ℝ) : ℝ := x - c

/-- Definitional unfolding of `Papers.arxiv_2301_06806.quadTaskGrad`. -/
theorem quadTaskGrad_def (c x : ℝ) : quadTaskGrad c x = x - c := rfl

@[simp, grind =]
theorem quadTaskGrad_zero_center (x : ℝ) : quadTaskGrad 0 x = x := by
  simp [quadTaskGrad_def]

/-- Real Moreau envelope `F(x) = e_α f(x)` of a scalar loss `f : ℝ → ℝ` at parameter `α : ℝ≥0`. -/
def taskMoreauEnv (f : ℝ → ℝ) (α : ℝ≥0) (x : ℝ) : ℝ :=
  TauCeti.moreauEnvelope (fun z : ℝ ↦ (f z : EReal)) α x

/-- Definitional unfolding of `Papers.arxiv_2301_06806.taskMoreauEnv`. -/
theorem taskMoreauEnv_def (f : ℝ → ℝ) (α : ℝ≥0) (x : ℝ) :
    taskMoreauEnv f α x = TauCeti.moreauEnvelope (fun z : ℝ ↦ (f z : EReal)) α x := rfl

/-- Yosida proximal-gradient expression `α⁻¹ * (x - prox_{α f}(x))` for a scalar loss `f`. -/
def taskProxGrad (f : ℝ → ℝ) (α : ℝ≥0) (x : ℝ) : ℝ :=
  (α : ℝ)⁻¹ * (x - TauCeti.proximalMap (fun z : ℝ ↦ (f z : EReal)) α x)

/-- Definitional unfolding of `Papers.arxiv_2301_06806.taskProxGrad`. -/
theorem taskProxGrad_def (f : ℝ → ℝ) (α : ℝ≥0) (x : ℝ) :
    taskProxGrad f α x =
      (α : ℝ)⁻¹ * (x - TauCeti.proximalMap (fun z : ℝ ↦ (f z : EReal)) α x) := rfl

private lemma hasDerivAt_quadTask (c x : ℝ) :
    HasDerivAt (quadTask c) (quadTaskGrad c x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2) (2 * (x - c) ^ (2 - 1) * 1) x :=
    HasDerivAt.pow ((hasDerivAt_id x).sub_const c) 2
  have h2 := h1.div_const 2
  rw [show (fun y : ℝ ↦ (y - c) ^ 2 / 2) = quadTask c from rfl] at h2
  refine h2.congr_deriv ?_
  rw [quadTaskGrad_def]
  ring

private lemma quadTask_hasLipschitzGrad (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 (quadTask c) (quadTaskGrad c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasDerivAt_quadTask c x).hasGradientAt'
  · simp [quadTaskGrad_def, Real.norm_eq_abs, sub_sub_sub_cancel_right]

private lemma quadTask_strongConvexOn (c : ℝ) :
    StrongConvexOn univ (1 : ℝ) (quadTask c) :=
  PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge convex_univ
    (g := quadTaskGrad c) (g' := fun _ ↦ 1)
    (fun x _ ↦ hasDerivAt_quadTask c x)
    (fun x _ ↦ by
      have hd := (hasDerivAt_id x).sub_const c
      rwa [show (fun y : ℝ ↦ id y - c) = quadTaskGrad c from rfl] at hd)
    (fun _ _ ↦ le_rfl)

private lemma quadTask_convexOn (c : ℝ) : ConvexOn ℝ univ (quadTask c) :=
  strongConvexOn_zero.mp ((quadTask_strongConvexOn c).mono zero_le_one)

private lemma convex_epigraph_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hcx := hf.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hcx
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma quadTask_ereal_regular (c : ℝ) :
    TauCeti.IsProper (fun z : ℝ ↦ (quadTask c z : EReal)) ∧
      Convex ℝ {p : ℝ × ℝ | (quadTask c p.1 : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun z : ℝ ↦ (quadTask c z : EReal)) :=
  ⟨TauCeti.isProper_coe (quadTask c), convex_epigraph_of_convexOn (quadTask_convexOn c),
    (continuous_coe_real_ereal.comp (quadTask_hasLipschitzGrad c).continuous).lowerSemicontinuous⟩

private lemma quadTask_penalized_eq (c : ℝ) {α : ℝ≥0} (hα : 0 < α) (x z : ℝ) :
    quadTask c z + ‖x - z‖ ^ 2 / (2 * (α : ℝ)) =
      (1 + (α : ℝ)) / (2 * (α : ℝ)) * (z - (x + (α : ℝ) * c) / (1 + (α : ℝ))) ^ 2 +
        (x - c) ^ 2 / (2 * (1 + (α : ℝ))) := by
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  have hα_ne : (α : ℝ) ≠ 0 := hα_pos.ne'
  have h1α_ne : (1 : ℝ) + α ≠ 0 := by positivity
  simp only [quadTask_def, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

private lemma quadTask_proximalMap_eq (c : ℝ) {α : ℝ≥0} (hα : 0 < α) (x : ℝ) :
    TauCeti.proximalMap (fun z : ℝ ↦ (quadTask c z : EReal)) α x =
      (x + (α : ℝ) * c) / (1 + (α : ℝ)) := by
  obtain ⟨hprop, hconv, hlsc⟩ := quadTask_ereal_regular c
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hα,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm, dist_eq_norm,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    quadTask_penalized_eq c hα x, quadTask_penalized_eq c hα x]
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, le_add_iff_nonneg_left]
  positivity

private lemma quadTask_moreauEnvelope_eq (c : ℝ) {α : ℝ≥0} (hα : 0 < α) (x : ℝ) :
    taskMoreauEnv (quadTask c) α x = (x - c) ^ 2 / (2 * (1 + (α : ℝ))) := by
  rw [taskMoreauEnv_def]
  obtain ⟨hprop, hconv, hlsc⟩ := quadTask_ereal_regular c
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hα x,
    EReal.toReal_coe, quadTask_proximalMap_eq c hα x]
  have hpen := quadTask_penalized_eq c hα x ((x + (α : ℝ) * c) / (1 + (α : ℝ)))
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hpen
  exact hpen

private lemma quadTask_proxGrad_eq (c : ℝ) {α : ℝ≥0} (hα : 0 < α) (x : ℝ) :
    taskProxGrad (quadTask c) α x = (1 + (α : ℝ))⁻¹ * (x - c) := by
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  have hα_ne : (α : ℝ) ≠ 0 := hα_pos.ne'
  have h1α_ne : (1 : ℝ) + α ≠ 0 := by positivity
  rw [taskProxGrad_def, quadTask_proximalMap_eq c hα x]
  field_simp
  ring

private lemma quadTask_hasGradientAt_moreauEnvelope (c : ℝ) {α : ℝ≥0} (hα : 0 < α) (x : ℝ) :
    HasGradientAt (taskMoreauEnv (quadTask c) α) (taskProxGrad (quadTask c) α x) x := by
  obtain ⟨hprop, hconv, hlsc⟩ := quadTask_ereal_regular c
  have hg := TauCeti.hasGradientAt_moreauEnvelope hprop hconv hlsc hα x
  rw [smul_eq_mul] at hg
  rwa [show taskMoreauEnv (quadTask c) α =
    TauCeti.moreauEnvelope (fun z : ℝ ↦ (quadTask c z : EReal)) α from rfl, taskProxGrad_def]

private lemma isMinOn_mul_sq_add {F : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hF : ∀ x, F x = a * x ^ 2 + b) : IsMinOn F univ 0 := by
  rw [isMinOn_univ_iff]
  intro x
  rw [hF x, hF 0, zero_pow two_ne_zero, mul_zero, zero_add]
  linarith [mul_nonneg ha (sq_nonneg x)]

private lemma nnreal_div_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hnn : 0 ≤ a / b) :
    0 < (⟨a / b, hnn⟩ : ℝ≥0) :=
  NNReal.coe_pos.mp (div_pos ha hb)

private lemma le_inv_sqrt6_of_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) :
    r ≤ 1 / (Real.sqrt 6 * 1) := by
  rw [le_div_iff₀ (by positivity)]
  have h6 : Real.sqrt 6 ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 6]

end QuadTask

/-! ### 1. Outer Stepsize and Missing `δ ≤ 1` Counterexamples for Strongly Convex Meta-Learning -/

section TheoremFiveErrata

/-- Counterexample showing that the outer stepsize condition `β ≤ τ / (4 * L)` with `τ = 12`
permits divergence at step `k = 1` under one-step FO-MAML on `1`-smooth `1`-strongly convex
quadratics with zero optimum gradient variance (`σ_*^2 = 0`) and `α ≤ 1 / (√6 * L)`. -/
theorem errata_thm5_stepsize_fomaml :
    ∃ (f g : Fin 12 → ℝ → ℝ) (L μ : ℝ) (α : ℝ≥0) (β δ : ℝ) (T : Finset (Fin 12))
      (xStar x0 x1 : ℝ) (z : Fin 12 → ℝ),
      0 < L ∧ 0 < μ ∧ 0 < α ∧ (α : ℝ) ≤ 1 / (Real.sqrt 6 * L) ∧
      T.card = 12 ∧ 0 < β ∧ β ≤ (T.card : ℝ) / (4 * L) ∧ δ = (α : ℝ) * L ∧
      (∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      (∀ i, StrongConvexOn univ μ (f i)) ∧
      (∀ i x, HasGradientAt (taskMoreauEnv (f i) α) (taskProxGrad (f i) α x) x) ∧
      IsMinOn (fun x ↦ (12 : ℝ)⁻¹ * ∑ i : Fin 12, taskMoreauEnv (f i) α x) univ xStar ∧
      ((12 : ℝ)⁻¹ * ∑ i : Fin 12, ‖taskProxGrad (f i) α xStar‖ ^ 2) = 0 ∧
      (∀ i, z i = x0 - (α : ℝ) * g i x0) ∧
      (∀ i, ‖(α : ℝ)⁻¹ * (x0 - z i) - taskProxGrad (f i) α x0‖ ≤ δ * ‖taskProxGrad (f i) α x0‖) ∧
      x1 = x0 - (β / (T.card : ℝ)) * ∑ i ∈ T, g i (z i) ∧
      (1 - β * μ / 12) ^ 1 * ‖x0 - xStar‖ ^ 2 +
        6 * (β / (T.card : ℝ) + 3 * δ ^ 2 * (α : ℝ) ^ 2 * L) *
          ((12 : ℝ)⁻¹ * ∑ i : Fin 12, ‖taskProxGrad (f i) α xStar‖ ^ 2) / μ <
        ‖x1 - xStar‖ ^ 2 := by
  let α : ℝ≥0 := ⟨1 / 10, by norm_num⟩
  have hα_pos : 0 < α := nnreal_div_pos (by norm_num) (by norm_num) (by norm_num)
  have hα_val : (α : ℝ) = 1 / 10 := rfl
  refine ⟨fun _ ↦ quadTask 0, fun _ ↦ quadTaskGrad 0, 1, 1, α, 3, 1 / 10, Finset.univ,
    0, 1, -(17 / 10), fun _ ↦ 9 / 10, zero_lt_one, zero_lt_one, hα_pos,
    by rw [hα_val]; exact le_inv_sqrt6_of_le_quarter (by norm_num),
    by simp, by norm_num, by norm_num, by rw [hα_val]; ring,
    fun _ ↦ quadTask_hasLipschitzGrad 0, fun _ ↦ quadTask_strongConvexOn 0,
    fun _ x ↦ quadTask_hasGradientAt_moreauEnvelope 0 hα_pos x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isMinOn_mul_sq_add (a := 5 / 11) (b := 0) (by norm_num) fun x ↦ ?_
    simp_rw [quadTask_moreauEnvelope_eq 0 hα_pos x, hα_val]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp_rw [quadTask_proxGrad_eq 0 hα_pos 0, sub_self, mul_zero, norm_zero]
    norm_num
  · intro _; dsimp only; rw [hα_val, quadTaskGrad_zero_center]; norm_num
  · intro _
    rw [quadTask_proxGrad_eq 0 hα_pos 1, hα_val, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
  · simp only [quadTaskGrad_zero_center, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp_rw [quadTask_proxGrad_eq 0 hα_pos 0, sub_self, mul_zero, norm_zero]
    norm_num

/-- Counterexample showing that the outer stepsize condition `β ≤ τ / (4 * L)` with `τ = 12`
also permits divergence at step `k = 1` under exact proximal steps (`δ = 0`) on `1`-smooth
`1`-strongly convex quadratics with `σ_*^2 = 0` and `α ≤ 1 / (√6 * L)`. -/
theorem errata_thm5_stepsize_exact_prox :
    ∃ (f g : Fin 12 → ℝ → ℝ) (L μ : ℝ) (α : ℝ≥0) (β δ : ℝ) (T : Finset (Fin 12))
      (xStar x0 x1 : ℝ) (z : Fin 12 → ℝ),
      0 < L ∧ 0 < μ ∧ 0 < α ∧ (α : ℝ) ≤ 1 / (Real.sqrt 6 * L) ∧
      T.card = 12 ∧ 0 < β ∧ β ≤ (T.card : ℝ) / (4 * L) ∧ δ = 0 ∧
      (∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      (∀ i, StrongConvexOn univ μ (f i)) ∧
      (∀ i x, HasGradientAt (taskMoreauEnv (f i) α) (taskProxGrad (f i) α x) x) ∧
      IsMinOn (fun x ↦ (12 : ℝ)⁻¹ * ∑ i : Fin 12, taskMoreauEnv (f i) α x) univ xStar ∧
      ((12 : ℝ)⁻¹ * ∑ i : Fin 12, ‖taskProxGrad (f i) α xStar‖ ^ 2) = 0 ∧
      (∀ i, z i = TauCeti.proximalMap (fun w ↦ (f i w : EReal)) α x0) ∧
      (∀ i, ‖(α : ℝ)⁻¹ * (x0 - z i) - taskProxGrad (f i) α x0‖ ≤ δ * ‖taskProxGrad (f i) α x0‖) ∧
      x1 = x0 - (β / (T.card : ℝ)) * ∑ i ∈ T, g i (z i) ∧
      (1 - β * μ / 12) ^ 1 * ‖x0 - xStar‖ ^ 2 +
        6 * (β / (T.card : ℝ) + 3 * δ ^ 2 * (α : ℝ) ^ 2 * L) *
          ((12 : ℝ)⁻¹ * ∑ i : Fin 12, ‖taskProxGrad (f i) α xStar‖ ^ 2) / μ <
        ‖x1 - xStar‖ ^ 2 := by
  let α : ℝ≥0 := ⟨1 / 10, by norm_num⟩
  have hα_pos : 0 < α := nnreal_div_pos (by norm_num) (by norm_num) (by norm_num)
  have hα_val : (α : ℝ) = 1 / 10 := rfl
  refine ⟨fun _ ↦ quadTask 0, fun _ ↦ quadTaskGrad 0, 1, 1, α, 3, 0, Finset.univ,
    0, 1, -(19 / 11), fun _ ↦ 10 / 11, zero_lt_one, zero_lt_one, hα_pos,
    by rw [hα_val]; exact le_inv_sqrt6_of_le_quarter (by norm_num),
    by simp, by norm_num, by norm_num, rfl,
    fun _ ↦ quadTask_hasLipschitzGrad 0, fun _ ↦ quadTask_strongConvexOn 0,
    fun _ x ↦ quadTask_hasGradientAt_moreauEnvelope 0 hα_pos x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isMinOn_mul_sq_add (a := 5 / 11) (b := 0) (by norm_num) fun x ↦ ?_
    simp_rw [quadTask_moreauEnvelope_eq 0 hα_pos x, hα_val]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp_rw [quadTask_proxGrad_eq 0 hα_pos 0, sub_self, mul_zero, norm_zero]
    norm_num
  · intro _; rw [quadTask_proximalMap_eq 0 hα_pos 1, hα_val]; norm_num
  · intro _
    rw [quadTask_proxGrad_eq 0 hα_pos 1, hα_val, Real.norm_eq_abs]
    norm_num
  · simp only [quadTaskGrad_zero_center, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp_rw [quadTask_proxGrad_eq 0 hα_pos 0, sub_self, mul_zero, norm_zero]
    norm_num

/-- Counterexample showing that without the implicit bound `δ ≤ 1` in the general proximal-oracle
analysis, `δ = 10` violates the strongly convex convergence bound at step `k = 1` even with
`n = 1`, `τ = 1`, `α = 1 / 4 ≤ 1 / (√6 * L)`, and `β = 1 / 4 ≤ τ / (4 * L)`. -/
theorem errata_thm5_delta_unconstrained :
    ∃ (f g : Fin 1 → ℝ → ℝ) (L μ : ℝ) (α : ℝ≥0) (β δ : ℝ) (T : Finset (Fin 1))
      (xStar x0 x1 : ℝ) (z : Fin 1 → ℝ),
      0 < L ∧ 0 < μ ∧ 0 < α ∧ (α : ℝ) ≤ 1 / (Real.sqrt 6 * L) ∧
      T.card = 1 ∧ 0 < β ∧ β ≤ (T.card : ℝ) / (4 * L) ∧ 0 ≤ δ ∧
      (∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      (∀ i, StrongConvexOn univ μ (f i)) ∧
      (∀ i x, HasGradientAt (taskMoreauEnv (f i) α) (taskProxGrad (f i) α x) x) ∧
      IsMinOn (fun x ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, taskMoreauEnv (f i) α x) univ xStar ∧
      ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖taskProxGrad (f i) α xStar‖ ^ 2) = 0 ∧
      (∀ i, ‖(α : ℝ)⁻¹ * (x0 - z i) - taskProxGrad (f i) α x0‖ ≤ δ * ‖taskProxGrad (f i) α x0‖) ∧
      x1 = x0 - (β / (T.card : ℝ)) * ∑ i ∈ T, g i (z i) ∧
      (1 - β * μ / 12) ^ 1 * ‖x0 - xStar‖ ^ 2 +
        6 * (β / (T.card : ℝ) + 3 * δ ^ 2 * (α : ℝ) ^ 2 * L) *
          ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖taskProxGrad (f i) α xStar‖ ^ 2) / μ <
        ‖x1 - xStar‖ ^ 2 := by
  let α : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hα_pos : 0 < α := nnreal_div_pos (by norm_num) (by norm_num) (by norm_num)
  have hα_val : (α : ℝ) = 1 / 4 := rfl
  refine ⟨fun _ ↦ quadTask 0, fun _ ↦ quadTaskGrad 0, 1, 1, α, 1 / 4, 10, Finset.univ,
    0, 1, 13 / 10, fun _ ↦ -(6 / 5), zero_lt_one, zero_lt_one, hα_pos,
    by rw [hα_val]; exact le_inv_sqrt6_of_le_quarter (by norm_num),
    by simp, by norm_num, by norm_num, by norm_num,
    fun _ ↦ quadTask_hasLipschitzGrad 0, fun _ ↦ quadTask_strongConvexOn 0,
    fun _ x ↦ quadTask_hasGradientAt_moreauEnvelope 0 hα_pos x, ?_, ?_, ?_, ?_, ?_⟩
  · refine isMinOn_mul_sq_add (a := 2 / 5) (b := 0) (by norm_num) fun x ↦ ?_
    simp_rw [quadTask_moreauEnvelope_eq 0 hα_pos x, hα_val]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp_rw [quadTask_proxGrad_eq 0 hα_pos 0, sub_self, mul_zero, norm_zero]
    norm_num
  · intro _
    rw [quadTask_proxGrad_eq 0 hα_pos 1, hα_val, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
  · simp only [quadTaskGrad_zero_center, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp_rw [quadTask_proxGrad_eq 0 hα_pos 0, sub_self, mul_zero, norm_zero]
    norm_num

end TheoremFiveErrata

/-! ### 2. Variance Scaling and Missing `δ ≤ 1` Counterexamples for Nonconvex Meta-Learning -/

section TheoremSixErrata

/-- Single one-step FO-MAML update on the symmetric quadratic pair
`f_0(x) = (x - 1) ^ 2 / 2`, `f_1(x) = (x + 1) ^ 2 / 2` with inner parameter `α` and outer
stepsize `β`. -/
def fomamlQuadStep (α β x : ℝ) (i : Fin 2) : ℝ :=
  x - β * ((1 - α) * (x - if i = 0 then 1 else -1))

/-- Definitional unfolding of `Papers.arxiv_2301_06806.fomamlQuadStep`. -/
theorem fomamlQuadStep_def (α β x : ℝ) (i : Fin 2) :
    fomamlQuadStep α β x i = x - β * ((1 - α) * (x - if i = 0 then 1 else -1)) := rfl

@[simp, grind =]
theorem fomamlQuadStep_zero (α β x : ℝ) :
    fomamlQuadStep α β x 0 = (1 - β * (1 - α)) * x + β * (1 - α) := by
  simp only [fomamlQuadStep_def, ↓reduceIte]
  ring

@[simp, grind =]
theorem fomamlQuadStep_one (α β x : ℝ) :
    fomamlQuadStep α β x 1 = (1 - β * (1 - α)) * x - β * (1 - α) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [fomamlQuadStep_def, ite_eq_right_iff.mpr fun h ↦ (h10 h).elim]
  ring

/-- Trajectory of the symmetric two-task one-step FO-MAML iteration driven by task choices
`ω : Fin t → Fin 2` starting from `x0 : ℝ`. -/
def fomamlQuadIter (α β x0 : ℝ) : (t : ℕ) → (Fin t → Fin 2) → ℝ
  | 0, _ => x0
  | t + 1, ω => fomamlQuadStep α β (fomamlQuadIter α β x0 t (Fin.init ω)) (ω (Fin.last t))

/-- Definitional unfolding of `Papers.arxiv_2301_06806.fomamlQuadIter` at `t = 0`. -/
theorem fomamlQuadIter_def_zero (α β x0 : ℝ) (ω : Fin 0 → Fin 2) :
    fomamlQuadIter α β x0 0 ω = x0 := rfl

/-- Definitional unfolding of `Papers.arxiv_2301_06806.fomamlQuadIter` at `t + 1`. -/
theorem fomamlQuadIter_def_succ (α β x0 : ℝ) (t : ℕ) (ω : Fin (t + 1) → Fin 2) :
    fomamlQuadIter α β x0 (t + 1) ω =
      fomamlQuadStep α β (fomamlQuadIter α β x0 t (Fin.init ω)) (ω (Fin.last t)) := rfl

@[simp, grind =]
theorem fomamlQuadIter_zero (α β x0 : ℝ) (ω : Fin 0 → Fin 2) :
    fomamlQuadIter α β x0 0 ω = x0 := rfl

@[simp, grind =]
theorem fomamlQuadIter_succ (α β x0 : ℝ) (t : ℕ) (ω : Fin (t + 1) → Fin 2) :
    fomamlQuadIter α β x0 (t + 1) ω =
      fomamlQuadStep α β (fomamlQuadIter α β x0 t (Fin.init ω)) (ω (Fin.last t)) := rfl

private lemma sum_fin_succ_init_last (t : ℕ) (h : (Fin t → Fin 2) → Fin 2 → ℝ) :
    (∑ ω : Fin (t + 1) → Fin 2, h (Fin.init ω) (ω (Fin.last t))) =
      ∑ η : Fin t → Fin 2, (h η 0 + h η 1) := by
  let e : (Fin (t + 1) → Fin 2) ≃ (Fin t → Fin 2) × Fin 2 :=
    { toFun := fun ω ↦ (Fin.init ω, ω (Fin.last t))
      invFun := fun p ↦ Fin.snoc (α := fun _ : Fin (t + 1) ↦ Fin 2) p.1 p.2
      left_inv := fun ω ↦ Fin.snoc_init_self ω
      right_inv := fun p ↦ Prod.ext
        (Fin.init_snoc (α := fun _ : Fin (t + 1) ↦ Fin 2) p.2 p.1)
        (Fin.snoc_last (α := fun _ : Fin (t + 1) ↦ Fin 2) p.2 p.1) }
  have hsum := Fintype.sum_equiv e (fun ω ↦ h (Fin.init ω) (ω (Fin.last t)))
    (fun p ↦ h p.1 p.2) (fun _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Fin.sum_univ_two]

private lemma sum_fomamlQuadIter_sq_ge (t : ℕ) :
    (99 : ℝ) / 3101 * (2 : ℝ) ^ t ≤
      ∑ η : Fin t → Fin 2, (fomamlQuadIter (1 / 100) (1 / 16) (1 / 4) t η) ^ 2 := by
  induction t with
  | zero =>
    simp only [pow_zero, mul_one, Finset.univ_unique, Finset.sum_singleton, fomamlQuadIter_zero]
    norm_num
  | succ t ih =>
    have hsplit := sum_fin_succ_init_last t fun η j ↦
      (fomamlQuadStep (1 / 100) (1 / 16) (fomamlQuadIter (1 / 100) (1 / 16) (1 / 4) t η) j) ^ 2
    have heq : (∑ ω : Fin (t + 1) → Fin 2,
          (fomamlQuadIter (1 / 100) (1 / 16) (1 / 4) (t + 1) ω) ^ 2) =
        2 * (1 - (99 : ℝ) / 1600) ^ 2 *
          (∑ η : Fin t → Fin 2, (fomamlQuadIter (1 / 100) (1 / 16) (1 / 4) t η) ^ 2) +
        2 * ((99 : ℝ) / 1600) ^ 2 * (2 : ℝ) ^ t := by
      simp only [fomamlQuadIter_succ]
      rw [hsplit]
      have hterm : ∀ x : ℝ, (fomamlQuadStep (1 / 100) (1 / 16) x 0) ^ 2 +
          (fomamlQuadStep (1 / 100) (1 / 16) x 1) ^ 2 =
          2 * (1 - (99 : ℝ) / 1600) ^ 2 * x ^ 2 + 2 * ((99 : ℝ) / 1600) ^ 2 := fun x ↦ by
        rw [fomamlQuadStep_zero, fomamlQuadStep_one]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      ring
    rw [heq, pow_succ]
    nlinarith

private lemma sum_prefix_castLE_sq {k t : ℕ} (htk : t ≤ k) (g : (Fin t → Fin 2) → ℝ) :
    (∑ ω : Fin k → Fin 2, g (fun i ↦ ω (Fin.castLE htk i))) =
      (2 : ℝ) ^ (k - t) * ∑ η : Fin t → Fin 2, g η := by
  let split : (Fin k → Fin 2) ≃ (Fin t → Fin 2) × (Fin (k - t) → Fin 2) :=
    { toFun := fun ω ↦
        (fun i ↦ ω (Fin.castLE htk i), fun j ↦ ω ⟨t + j.1, by omega⟩)
      invFun := fun p i ↦
        if hi : i.1 < t then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - t, by omega⟩
      left_inv := fun ω ↦ by
        ext i
        by_cases hi : i.1 < t
        · simp [hi, Fin.castLE]
        · have hadd : t + (i.1 - t) = i.1 := by omega
          simp [hi, hadd]
      right_inv := fun p ↦ by
        ext i
        · simp [Fin.castLE]
        · have hi : ¬ t + i.1 < t := by omega
          simp [hi] }
  have hsum := Fintype.sum_equiv split (fun ω ↦ g (fun i ↦ ω (Fin.castLE htk i)))
    (fun p ↦ g p.1) (fun _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Counterexample showing that the variance coefficient `(α * L) ^ 2` (in place of `L`) in the
nonconvex convergence bound fails for two-task one-step FO-MAML (`τ = 1`, `α = 1 / 100`,
`β = 1 / 16`, `δ = α * L`, `k = 10000`, `x^0 = 1 / 4`): every step `t ≤ k` has expected squared
gradient norm strictly above `3 / 100`, whereas both printed bounds are below `1 / 1000`. -/
theorem errata_thm6_fomaml_variance_scale :
    ∃ (f g : Fin 2 → ℝ → ℝ) (F gradF : ℝ → ℝ) (L : ℝ) (α : ℝ≥0) (β δ FStar σ x0 : ℝ)
      (τ k : ℕ) (P : Measure (Fin k → Fin 2)) (xIter : Fin (k + 1) → (Fin k → Fin 2) → ℝ),
      0 < L ∧ 0 < α ∧ (α : ℝ) ≤ 1 / (4 * L) ∧ 0 < β ∧ β ≤ 1 / (16 * L) ∧
      τ = 1 ∧ δ = (α : ℝ) * L ∧ k = 10000 ∧
      (∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      (∀ i x, HasGradientAt (taskMoreauEnv (f i) α) (taskProxGrad (f i) α x) x) ∧
      (∀ x, F x = (2 : ℝ)⁻¹ * (taskMoreauEnv (f 0) α x + taskMoreauEnv (f 1) α x)) ∧
      (∀ x, gradF x = (2 : ℝ)⁻¹ * (taskProxGrad (f 0) α x + taskProxGrad (f 1) α x)) ∧
      (∀ x, HasGradientAt F (gradF x) x) ∧
      (∀ x, FStar ≤ F x) ∧
      (∀ x, ∫ i : Fin 2, ‖taskProxGrad (f i) α x - gradF x‖ ^ 2 ∂(uniformOn Set.univ) ≤ σ ^ 2) ∧
      (∀ i x, ‖(α : ℝ)⁻¹ * (x - (x - (α : ℝ) * g i x)) - taskProxGrad (f i) α x‖ ≤
        δ * ‖taskProxGrad (f i) α x‖) ∧
      P = uniformOn Set.univ ∧ IsProbabilityMeasure P ∧
      (∀ ω, xIter 0 ω = x0) ∧
      (∀ (j : Fin k) (ω : Fin k → Fin 2),
        xIter j.succ ω = xIter j.castSucc ω -
          β * g (ω j) (xIter j.castSucc ω - (α : ℝ) * g (ω j) (xIter j.castSucc ω))) ∧
      4 / (β * (k : ℝ)) * (F x0 - FStar) + 4 * ((α : ℝ) * L) ^ 2 * δ ^ 2 * σ ^ 2 +
        32 * β * ((α : ℝ) * L) ^ 2 * (1 / (τ : ℝ) + ((α : ℝ) * L) ^ 2 * δ ^ 2) * σ ^ 2 < 1 / 1000 ∧
      4 / (β * (k : ℝ)) * (F x0 - FStar) +
        16 * β * ((α : ℝ) * L) ^ 2 * (1 / (τ : ℝ) + ((α : ℝ) * L) ^ 2 * δ ^ 2) * σ ^ 2 < 1 / 1000 ∧
      (∀ t : Fin (k + 1), 3 / 100 < ∫ ω, ‖gradF (xIter t ω)‖ ^ 2 ∂P) := by
  let α : ℝ≥0 := ⟨1 / 100, by norm_num⟩
  have hα_pos : 0 < α := nnreal_div_pos (by norm_num) (by norm_num) (by norm_num)
  have hα_val : (α : ℝ) = 1 / 100 := rfl
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let f : Fin 2 → ℝ → ℝ := fun i ↦ quadTask (c i)
  let g : Fin 2 → ℝ → ℝ := fun i ↦ quadTaskGrad (c i)
  let F : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ * (taskMoreauEnv (f 0) α x + taskMoreauEnv (f 1) α x)
  let gradF : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ * (taskProxGrad (f 0) α x + taskProxGrad (f 1) α x)
  let k : ℕ := 10000
  let P : Measure (Fin k → Fin 2) := uniformOn Set.univ
  let xIter : Fin (k + 1) → (Fin k → Fin 2) → ℝ := fun t ω ↦
    fomamlQuadIter (1 / 100) (1 / 16) (1 / 4) t.1
      (fun i ↦ ω (Fin.castLE (Nat.le_of_lt_succ t.isLt) i))
  have hc0 : c 0 = 1 := rfl
  have hc1 : c 1 = -1 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [c, ite_eq_right_iff]
    exact fun h ↦ (h10 h).elim
  have hF_eq : ∀ x, F x = (100 / 202 : ℝ) * (x ^ 2 + 1) := fun x ↦ by
    simp only [F, f, quadTask_moreauEnvelope_eq _ hα_pos x, hα_val, hc0, hc1]
    ring
  have hgradF_i_eq : ∀ i x, taskProxGrad (f i) α x = (100 / 101 : ℝ) * (x - c i) := fun i x ↦ by
    simp only [f, quadTask_proxGrad_eq (c i) hα_pos x, hα_val]
    ring
  have hgradF_eq : ∀ x, gradF x = (100 / 101 : ℝ) * x := fun x ↦ by
    simp only [gradF, hgradF_i_eq, hc0, hc1]
    ring
  have hF_grad : ∀ x, HasGradientAt F (gradF x) x := fun x ↦ by
    rw [funext hF_eq, hgradF_eq x]
    refine HasDerivAt.hasGradientAt' ?_
    have hsq := ((hasDerivAt_pow 2 x).add_const (1 : ℝ)).const_mul (100 / 202 : ℝ)
    exact hsq.congr_deriv (by ring)
  have hvar : ∀ x, ∫ i : Fin 2, ‖taskProxGrad (f i) α x - gradF x‖ ^ 2 ∂(uniformOn Set.univ) ≤
      (100 / 101 : ℝ) ^ 2 := fun x ↦ by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two,
      smul_eq_mul, hgradF_i_eq 0 x, hgradF_i_eq 1 x, hgradF_eq x, hc0, hc1,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith [show (2 : ℝ)⁻¹ * (((100 / 101 : ℝ) * (x - 1) - 100 / 101 * x) ^ 2 +
      ((100 / 101 : ℝ) * (x - -1) - 100 / 101 * x) ^ 2) = (100 / 101 : ℝ) ^ 2 by ring]
  have hδ_bound : ∀ i x,
      ‖(α : ℝ)⁻¹ * (x - (x - (α : ℝ) * g i x)) - taskProxGrad (f i) α x‖ ≤
        ((α : ℝ) * 1) * ‖taskProxGrad (f i) α x‖ := fun i x ↦ by
    rw [hgradF_i_eq i x, hα_val]
    simp only [g, quadTaskGrad_def, Real.norm_eq_abs]
    have hsub : (1 / 100 : ℝ)⁻¹ * (x - (x - 1 / 100 * (x - c i))) - 100 / 101 * (x - c i) =
        (1 / 100 : ℝ) * (100 / 101 * (x - c i)) := by ring
    rw [hsub, mul_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
  have hstep_rec : ∀ (j : Fin k) (ω : Fin k → Fin 2),
      xIter j.succ ω = xIter j.castSucc ω -
        (1 / 16 : ℝ) * g (ω j) (xIter j.castSucc ω - (α : ℝ) * g (ω j) (xIter j.castSucc ω)) :=
    fun j ω ↦ by
      simp only [xIter, Fin.val_succ, Fin.val_castSucc, fomamlQuadIter_succ, fomamlQuadStep_def,
        g, quadTaskGrad_def, hα_val, c]
      have hinit : Fin.init (fun i : Fin (j.1 + 1) ↦
          ω (Fin.castLE (Nat.le_of_lt_succ j.succ.isLt) i)) =
          fun i : Fin j.1 ↦ ω (Fin.castLE (Nat.le_of_lt_succ j.castSucc.isLt) i) := by
        ext i; rfl
      have hlast : ω (Fin.castLE (Nat.le_of_lt_succ j.succ.isLt) (Fin.last j.1)) = ω j := by
        congr 1
      rw [hinit, hlast]
      ring
  have hstep_lb : ∀ t : Fin (k + 1), 3 / 100 < ∫ ω, ‖gradF (xIter t ω)‖ ^ 2 ∂P := fun t ↦ by
    rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    simp_rw [hgradF_eq, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    have hsplit := sum_prefix_castLE_sq (Nat.le_of_lt_succ t.isLt)
      (fun η ↦ (fomamlQuadIter (1 / 100) (1 / 16) (1 / 4) t.1 η) ^ 2)
    have hcard_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - t.1) * (2 : ℝ) ^ t.1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ t.isLt)]
    have hsum_ge := sum_fomamlQuadIter_sq_ge t.1
    have havg : (99 : ℝ) / 3101 ≤
        (((2 ^ k : ℕ) : ℝ))⁻¹ * ∑ ω : Fin k → Fin 2, (xIter t ω) ^ 2 := by
      have hpos_kt : (0 : ℝ) < (2 : ℝ) ^ (k - t.1) := by positivity
      have hpos_t : (0 : ℝ) < (2 : ℝ) ^ t.1 := by positivity
      change _ ≤ _ * ∑ ω : Fin k → Fin 2,
        (fomamlQuadIter (1 / 100) (1 / 16) (1 / 4) t.1
          (fun i ↦ ω (Fin.castLE (Nat.le_of_lt_succ t.isLt) i))) ^ 2
      rw [hsplit, Nat.cast_pow, Nat.cast_ofNat, hcard_eq]
      have hcancel : ((2 : ℝ) ^ (k - t.1) * (2 : ℝ) ^ t.1)⁻¹ *
          ((2 : ℝ) ^ (k - t.1) *
            ∑ η : Fin t.1 → Fin 2, fomamlQuadIter (1 / 100) (1 / 16) (1 / 4) t.1 η ^ 2) =
          ((2 : ℝ) ^ t.1)⁻¹ *
            ∑ η : Fin t.1 → Fin 2, fomamlQuadIter (1 / 100) (1 / 16) (1 / 4) t.1 η ^ 2 := by
        field_simp [hpos_kt.ne', hpos_t.ne']
      rw [hcancel, le_inv_mul_iff₀ hpos_t]
      linarith
    have hconst : (3 : ℝ) / 100 < (100 / 101 : ℝ) ^ 2 * (99 / 3101) := by norm_num
    nlinarith [sq_nonneg (100 / 101 : ℝ)]
  refine ⟨f, g, F, gradF, 1, α, 1 / 16, 1 / 100, 100 / 202, 100 / 101, 1 / 4,
    1, k, P, xIter, zero_lt_one, hα_pos, by rw [hα_val]; norm_num, by norm_num, by norm_num,
    rfl, by rw [hα_val]; ring, rfl, fun i ↦ quadTask_hasLipschitzGrad (c i),
    fun i x ↦ quadTask_hasGradientAt_moreauEnvelope (c i) hα_pos x, fun _ ↦ rfl, fun _ ↦ rfl,
    hF_grad, fun x ↦ by rw [hF_eq x]; nlinarith [sq_nonneg x], hvar,
    fun i x ↦ by simpa [hα_val] using hδ_bound i x, rfl,
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty,
    fun _ ↦ rfl, hstep_rec, ?_, ?_, hstep_lb⟩
  · rw [hF_eq (1 / 4), hα_val]
    norm_num [k]
  · rw [hF_eq (1 / 4), hα_val]
    norm_num [k]

/-- Counterexample showing that without the implicit bound `δ ≤ 1` in the nonconvex
general proximal-oracle statement, `δ = 100` yields geometric divergence `x^t = (11 / 5) ^ t` on
`f(x) = x ^ 2 / 2` with `σ = 0`, `α = 1 / 4 ≤ 1 / (4 * L)`, and `β = 1 / 16 ≤ 1 / (16 * L)`. -/
theorem errata_thm6_delta_unconstrained :
    ∃ (f g : ℝ → ℝ) (L : ℝ) (α : ℝ≥0) (β δ FStar σ : ℝ) (τ k : ℕ) (xIter zIter : ℕ → ℝ),
      0 < L ∧ 0 < α ∧ (α : ℝ) ≤ 1 / (4 * L) ∧ 0 < β ∧ β ≤ 1 / (16 * L) ∧
      τ = 1 ∧ 0 ≤ δ ∧ k = 100 ∧
      TauCeti.HasLipschitzGrad L f g ∧
      (∀ x, HasGradientAt (taskMoreauEnv f α) (taskProxGrad f α x) x) ∧
      (∀ x, FStar ≤ taskMoreauEnv f α x) ∧
      (∀ x, ‖taskProxGrad f α x - taskProxGrad f α x‖ ^ 2 ≤ σ ^ 2) ∧
      xIter 0 = 1 ∧
      (∀ t, xIter (t + 1) = xIter t - β * g (zIter t)) ∧
      (∀ t, ‖(α : ℝ)⁻¹ * (xIter t - zIter t) - taskProxGrad f α (xIter t)‖ ≤
        δ * ‖taskProxGrad f α (xIter t)‖) ∧
      4 / (β * (k : ℝ)) * (taskMoreauEnv f α (xIter 0) - FStar) +
        4 * ((α : ℝ) * L) ^ 2 * δ ^ 2 * σ ^ 2 +
        32 * β * ((α : ℝ) * L) ^ 2 * (1 / (τ : ℝ) + ((α : ℝ) * L) ^ 2 * δ ^ 2) * σ ^ 2 =
        32 / 125 ∧
      4 / (β * (k : ℝ)) * (taskMoreauEnv f α (xIter 0) - FStar) +
        16 * β * ((α : ℝ) * L) ^ 2 * (1 / (τ : ℝ) + ((α : ℝ) * L) ^ 2 * δ ^ 2) * σ ^ 2 =
        32 / 125 ∧
      (∀ t, 16 / 25 ≤ ‖taskProxGrad f α (xIter t)‖ ^ 2) ∧
      (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty
        (fun t ↦ ‖taskProxGrad f α (xIter t.1)‖ ^ 2) > 32 / 125 := by
  let α : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hα_pos : 0 < α := nnreal_div_pos (by norm_num) (by norm_num) (by norm_num)
  have hα_val : (α : ℝ) = 1 / 4 := rfl
  let xIter : ℕ → ℝ := fun t ↦ (11 / 5 : ℝ) ^ t
  let zIter : ℕ → ℝ := fun t ↦ -((96 / 5 : ℝ) * xIter t)
  have hgrad_lb : ∀ t, 16 / 25 ≤ ‖taskProxGrad (quadTask 0) α (xIter t)‖ ^ 2 := fun t ↦ by
    rw [quadTask_proxGrad_eq 0 hα_pos (xIter t), hα_val, Real.norm_eq_abs, sq_abs]
    simp only [xIter]
    have hpow : (1 : ℝ) ≤ ((11 / 5 : ℝ) ^ t) ^ 2 :=
      one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 11 / 5))
    nlinarith
  refine ⟨quadTask 0, quadTaskGrad 0, 1, α, 1 / 16, 100, 0, 0, 1, 100, xIter, zIter,
    zero_lt_one, hα_pos, by rw [hα_val]; norm_num, by norm_num, by norm_num,
    rfl, by norm_num, rfl, quadTask_hasLipschitzGrad 0,
    fun x ↦ quadTask_hasGradientAt_moreauEnvelope 0 hα_pos x,
    fun x ↦ by rw [quadTask_moreauEnvelope_eq 0 hα_pos x, hα_val]; positivity,
    fun x ↦ by simp, rfl,
    fun t ↦ by simp only [xIter, zIter, quadTaskGrad_zero_center, pow_succ]; ring,
    fun t ↦ ?_, ?_, ?_, hgrad_lb, ?_⟩
  · rw [quadTask_proxGrad_eq 0 hα_pos (xIter t), hα_val, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [zIter]
    have hstep : (1 / 4 : ℝ)⁻¹ * (xIter t - -((96 / 5 : ℝ) * xIter t)) -
        (1 + (1 / 4 : ℝ))⁻¹ * (xIter t - 0) = 80 * xIter t := by ring
    have hrhs : (1 + (1 / 4 : ℝ))⁻¹ * (xIter t - 0) = (4 / 5 : ℝ) * xIter t := by ring
    rw [hstep, hrhs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 80),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    linarith
  · rw [quadTask_moreauEnvelope_eq 0 hα_pos (xIter 0), hα_val]
    simp only [xIter, pow_zero]
    norm_num
  · rw [quadTask_moreauEnvelope_eq 0 hα_pos (xIter 0), hα_val]
    simp only [xIter, pow_zero]
    norm_num
  · rw [gt_iff_lt, Finset.lt_inf'_iff]
    intro t _
    exact lt_of_lt_of_le (by norm_num) (hgrad_lb t.1)

end TheoremSixErrata

/-! ### 3. Missing Expectation in the Minibatch Gradient Norm Lemma -/

section LemmaFourErrata

/-- Counterexample showing that without an outer expectation `𝔼[...]` on the LHS, the pointwise
single-minibatch gradient norm bound fails on `n = 10` strongly convex `1`-smooth quadratics at
`x^k = x* = 0` with `T_k = {0}`, `δ = 0`, `α = 1`, `β = 1 ≤ 1 / L` (for every `s : ℕ`). -/
theorem errata_lem4_missing_expectation (s : ℕ) :
    ∃ (f g : Fin 10 → ℝ → ℝ) (L : ℝ) (α : ℝ≥0) (β δ xStar xk : ℝ)
      (T : Finset (Fin 10)) (z gk : Fin 10 → ℝ),
      0 < L ∧ 0 < α ∧ β ≤ 1 / L ∧ δ = 0 ∧ T.card = 1 ∧
      (∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      (∀ i, StrongConvexOn univ 1 (f i)) ∧
      (∀ i x, HasGradientAt (taskMoreauEnv (f i) α) (taskProxGrad (f i) α x) x) ∧
      IsMinOn (fun x ↦ (10 : ℝ)⁻¹ * ∑ i : Fin 10, taskMoreauEnv (f i) α x) univ xStar ∧
      ((10 : ℝ)⁻¹ * ∑ i : Fin 10, ‖taskProxGrad (f i) α xStar‖ ^ 2) = 9 / 4 ∧
      (∀ i, z i = TauCeti.proximalMap (fun w ↦ (f i w : EReal)) α xk) ∧
      (∀ i, gk i = g i (z i)) ∧
      (∀ i, ‖(α : ℝ)⁻¹ * (xk - z i) - taskProxGrad (f i) α xk‖ ≤ δ * ‖taskProxGrad (f i) α xk‖) ∧
      20 * L * (((10 : ℝ)⁻¹ * ∑ i : Fin 10, taskMoreauEnv (f i) α xk) -
        ((10 : ℝ)⁻¹ * ∑ i : Fin 10, taskMoreauEnv (f i) α xStar)) +
        4 * ((T.card : ℝ)⁻¹ + δ ^ 2) *
          ((10 : ℝ)⁻¹ * ∑ i : Fin 10, ‖taskProxGrad (f i) α xStar‖ ^ 2) <
        ‖(T.card : ℝ)⁻¹ * ∑ i ∈ T, gk i‖ ^ 2 ∧
      (1 + 2 * ((α : ℝ) * L) ^ (2 * s) + 2 / (T.card : ℝ)) * 4 * L *
        (((10 : ℝ)⁻¹ * ∑ i : Fin 10, taskMoreauEnv (f i) α xk) -
          ((10 : ℝ)⁻¹ * ∑ i : Fin 10, taskMoreauEnv (f i) α xStar)) +
        4 * ((T.card : ℝ)⁻¹ + ((α : ℝ) * L) ^ (2 * s)) *
          ((10 : ℝ)⁻¹ * ∑ i : Fin 10, ‖taskProxGrad (f i) α xStar‖ ^ 2) <
        ‖(T.card : ℝ)⁻¹ * ∑ i ∈ T, gk i‖ ^ 2 := by
  let c : Fin 10 → ℝ := fun i ↦ if i = 0 then 9 else -1
  let f : Fin 10 → ℝ → ℝ := fun i ↦ quadTask (c i)
  let g : Fin 10 → ℝ → ℝ := fun i ↦ quadTaskGrad (c i)
  let z : Fin 10 → ℝ := fun i ↦ TauCeti.proximalMap (fun w ↦ (f i w : EReal)) 1 0
  let gk : Fin 10 → ℝ := fun i ↦ g i (z i)
  have hc_sum : ∑ i : Fin 10, c i = 0 := by
    have hsplit : (∑ i : Fin 10, c i) = c 0 + ∑ i ∈ Finset.univ.erase 0, c i :=
      (Finset.add_sum_erase Finset.univ c (Finset.mem_univ 0)).symm
    have herase : ∀ i ∈ Finset.univ.erase (0 : Fin 10), c i = -1 := fun i hi ↦ by
      simp [c, Finset.ne_of_mem_erase hi]
    rw [hsplit, Finset.sum_congr rfl herase, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    norm_num [c]
  have hc_sq_sum : ∑ i : Fin 10, (c i) ^ 2 = 90 := by
    have hsplit : (∑ i : Fin 10, (c i) ^ 2) = (c 0) ^ 2 + ∑ i ∈ Finset.univ.erase 0, (c i) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ (c i) ^ 2) (Finset.mem_univ 0)).symm
    have herase : ∀ i ∈ Finset.univ.erase (0 : Fin 10), (c i) ^ 2 = 1 := fun i hi ↦ by
      simp [c, Finset.ne_of_mem_erase hi]
    rw [hsplit, Finset.sum_congr rfl herase, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    norm_num [c]
  have hF_eq : ∀ x, ((10 : ℝ)⁻¹ * ∑ i : Fin 10, taskMoreauEnv (f i) 1 x) =
      (1 / 4 : ℝ) * x ^ 2 + 9 / 4 := fun x ↦ by
    simp_rw [f, quadTask_moreauEnvelope_eq _ zero_lt_one x, NNReal.coe_one]
    have hexp : ∀ i : Fin 10, (x - c i) ^ 2 / (2 * (1 + 1)) =
        (1 / 4 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * x * c i + (1 / 4 : ℝ) * (c i) ^ 2 := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hc_sum, hc_sq_sum]
    ring
  have hσ : ((10 : ℝ)⁻¹ * ∑ i : Fin 10, ‖taskProxGrad (f i) 1 0‖ ^ 2) = 9 / 4 := by
    simp_rw [f, quadTask_proxGrad_eq _ zero_lt_one 0, NNReal.coe_one, Real.norm_eq_abs, sq_abs]
    have hexp : ∀ i : Fin 10, ((1 + (1 : ℝ))⁻¹ * (0 - c i)) ^ 2 = (1 / 4 : ℝ) * (c i) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hexp, ← Finset.mul_sum, hc_sq_sum]
    norm_num
  have hgk_0 : gk 0 = -(9 / 2) := by
    change quadTaskGrad (c 0)
      (TauCeti.proximalMap (fun w ↦ (quadTask (c 0) w : EReal)) 1 0) = -(9 / 2)
    rw [quadTask_proximalMap_eq (c 0) zero_lt_one 0, quadTaskGrad_def, NNReal.coe_one]
    simp only [c, ↓reduceIte]
    norm_num
  refine ⟨f, g, 1, 1, 1, 0, 0, 0, {0}, z, gk, zero_lt_one, zero_lt_one, by norm_num, rfl,
    by simp, fun i ↦ quadTask_hasLipschitzGrad (c i), fun i ↦ quadTask_strongConvexOn (c i),
    fun i x ↦ quadTask_hasGradientAt_moreauEnvelope (c i) zero_lt_one x,
    isMinOn_mul_sq_add (by norm_num) hF_eq, hσ, fun _ ↦ rfl, fun _ ↦ rfl,
    fun i ↦ by simp [taskProxGrad_def, z], ?_, ?_⟩
  · rw [hσ]
    simp only [sub_self, mul_zero, zero_add, Finset.card_singleton, Nat.cast_one, inv_one,
      one_mul, Finset.sum_singleton, hgk_0, Real.norm_eq_abs, sq_abs]
    norm_num
  · rw [hσ]
    simp only [sub_self, mul_zero, zero_add, Finset.card_singleton, Nat.cast_one, inv_one,
      one_mul, NNReal.coe_one, one_pow, Finset.sum_singleton, hgk_0, Real.norm_eq_abs, sq_abs]
    norm_num

end LemmaFourErrata

/-! ### 4. Missing Geometric Factor in Mismatched-Stepsize Inner-Loop Remark -/

section RemarkErrata

/-- Counterexample showing that for `s = 2` inner steps with stepsize `γ = 1 / 5 ≠ α = 4 / 5` on
the `1`-smooth nonconvex function `f(z) = -(z ^ 2 / 2)` (`α < 1 / L`), the residual exceeds
`((γ * L) ^ 2 + |α - γ| * L) * ‖∇ F(x)‖` (`19 / 5 > 16 / 5`) because `|α - γ| * L` omits the
factor `1 + γ * L`. -/
theorem errata_remark_mismatched_stepsize :
    ∃ (f g : ℝ → ℝ) (L : ℝ) (α : ℝ≥0) (γ x z0 z1 z2 : ℝ),
      0 < L ∧ 0 < α ∧ (α : ℝ) < 1 / L ∧ 0 < γ ∧ γ ≠ (α : ℝ) ∧
      TauCeti.HasLipschitzGrad L f g ∧
      (∀ u, TauCeti.proximalMap (fun z ↦ (f z : EReal)) α u = 5 * u) ∧
      (∀ u, HasGradientAt (taskMoreauEnv f α) (taskProxGrad f α u) u) ∧
      taskProxGrad f α x = -5 ∧
      z0 = x ∧ z1 = x - γ * g z0 ∧ z2 = x - γ * g z1 ∧
      ((γ * L) ^ 2 + |(α : ℝ) - γ| * L) * ‖taskProxGrad f α x‖ = 16 / 5 ∧
      γ⁻¹ * ‖z2 - (x - γ * taskProxGrad f α x)‖ = 19 / 5 ∧
      ((γ * L) ^ 2 + |(α : ℝ) - γ| * L) * ‖taskProxGrad f α x‖ <
        γ⁻¹ * ‖z2 - (x - γ * taskProxGrad f α x)‖ := by
  let f : ℝ → ℝ := fun z ↦ -(z ^ 2 / 2)
  let g : ℝ → ℝ := fun z ↦ -z
  let α : ℝ≥0 := ⟨4 / 5, by norm_num⟩
  have hα_pos : 0 < α := nnreal_div_pos (by norm_num) (by norm_num) (by norm_num)
  have hα_val : (α : ℝ) = 4 / 5 := rfl
  have hsmooth : TauCeti.HasLipschitzGrad 1 f g := by
    have hneg := (quadTask_hasLipschitzGrad 0).neg
    have hf : -quadTask 0 = f := by ext z; simp [quadTask_def, f]
    have hg : -quadTaskGrad 0 = g := by ext z; simp [quadTaskGrad_def, g]
    rwa [hf, hg] at hneg
  have hpen_eq : ∀ u z : ℝ,
      f z + ‖u - z‖ ^ 2 / (2 * (α : ℝ)) = (z - 5 * u) ^ 2 / 8 - 5 * u ^ 2 / 2 := fun u z ↦ by
    simp only [f, Real.norm_eq_abs, sq_abs, hα_val]
    ring
  have hres_eq : ∀ u : ℝ,
      TauCeti.moreauYosidaResolvent (fun z : ℝ ↦ (f z : EReal)) α u = {5 * u} := fun u ↦ by
    ext y
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, mem_singleton_iff]
    constructor
    · intro hy
      have h5 := hy (5 * u)
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα_pos,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα_pos, dist_eq_norm, dist_eq_norm,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        hpen_eq u y, hpen_eq u (5 * u)] at h5
      have hsq : (y - 5 * u) ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
    · intro hy z
      subst hy
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα_pos,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα_pos, dist_eq_norm, dist_eq_norm,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        hpen_eq u (5 * u), hpen_eq u z]
      linarith [sq_nonneg (z - 5 * u)]
  have hprox_eq : ∀ u : ℝ,
      TauCeti.proximalMap (fun z : ℝ ↦ (f z : EReal)) α u = 5 * u := fun u ↦ by
    have hne : (TauCeti.moreauYosidaResolvent (fun z : ℝ ↦ (f z : EReal)) α u).Nonempty := by
      rw [hres_eq u]; exact singleton_nonempty _
    have hmem := TauCeti.proximalMap_mem_of_nonempty hne
    rwa [hres_eq u, mem_singleton_iff] at hmem
  have hF_eq : ∀ u : ℝ, taskMoreauEnv f α u = -(5 * u ^ 2 / 2) := fun u ↦ by
    have hp := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
      (by rw [hres_eq u]; exact mem_singleton (5 * u))).2
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα_pos, dist_eq_norm, ← EReal.coe_add,
      hpen_eq u (5 * u)] at hp
    rw [taskMoreauEnv_def, TauCeti.moreauEnvelope_def, ← hp, EReal.toReal_coe]
    ring
  have hgradF_eq : ∀ u : ℝ, taskProxGrad f α u = -5 * u := fun u ↦ by
    rw [taskProxGrad_def, hprox_eq u, hα_val]
    ring
  have hF_grad : ∀ u : ℝ, HasGradientAt (taskMoreauEnv f α) (taskProxGrad f α u) u := fun u ↦ by
    rw [funext hF_eq, hgradF_eq u]
    refine HasDerivAt.hasGradientAt' ?_
    have h1 := (((hasDerivAt_pow 2 u).const_mul 5).div_const 2).neg
    exact h1.congr_deriv (by ring)
  refine ⟨f, g, 1, α, 1 / 5, 1, 1, 6 / 5, 31 / 25,
    zero_lt_one, hα_pos, by rw [hα_val]; norm_num, by norm_num, by rw [hα_val]; norm_num,
    hsmooth, hprox_eq, hF_grad, by rw [hgradF_eq 1]; ring,
    rfl, by simp only [g]; norm_num, by simp only [g]; norm_num,
    by rw [hgradF_eq 1, hα_val, Real.norm_eq_abs]; norm_num,
    by rw [hgradF_eq 1, Real.norm_eq_abs]; norm_num,
    by rw [hgradF_eq 1, hα_val, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num⟩

end RemarkErrata

/-! ### 5. Proximal-Regularity Counterexamples for Implicit-Gradient Identities -/

section ProxRegErrata

private def proxRegFun (z : ℝ) : ℝ := -(z ^ 2 / 2) + max 0 (|z| - 1) ^ 2
private def proxRegDeriv (z : ℝ) : ℝ := z - 2 * max (-1) (min 1 z)

private lemma proxRegFun_bddBelow (z : ℝ) : -1 ≤ proxRegFun z := by
  dsimp only [proxRegFun]
  rcases le_or_gt (|z|) 1 with hz | hz
  · have hb := abs_le.1 hz; rw [max_eq_left (sub_nonpos.2 hz)]; nlinarith [hb.1, hb.2]
  · rw [max_eq_right (sub_pos.2 hz).le]
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0]; nlinarith [sq_nonneg (z - 2)]
    · rw [abs_of_neg hz0]; nlinarith [sq_nonneg (z + 2)]

private lemma hasDerivAt_proxRegFun_of_gt {z : ℝ} (hz : -1 < z) :
    HasDerivAt proxRegFun (proxRegDeriv z) z := by
  have hp1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-t) t := fun t ↦
    (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
  have hp2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - 2 * s + 1) (t - 2) t := fun t ↦
    ((((hasDerivAt_pow 2 t).div_const 2).sub
      ((hasDerivAt_id t).const_mul 2)).add_const 1).congr_deriv (by ring)
  rcases lt_trichotomy z 1 with hz1 | rfl | hz1
  · have hev : proxRegFun =ᶠ[𝓝 z] fun s ↦ -(s ^ 2 / 2) := by
      filter_upwards [Ioo_mem_nhds hz hz1] with s hs
      dsimp only [proxRegFun]
      rw [max_eq_left (sub_nonpos.2 (abs_le.2 ⟨hs.1.le, hs.2.le⟩))]; ring
    refine ((hp1 z).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [proxRegDeriv]; rw [min_eq_right hz1.le, max_eq_right hz.le]; ring
  · have h_iic : HasDerivWithinAt proxRegFun (-1) (Iic 1) 1 := by
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Iic (1 : ℝ)] 1 := Icc_mem_nhdsLE zero_lt_one
      refine (((hp1 1).hasDerivWithinAt (s := Iic 1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun s hs ↦ ?_) ?_).congr_deriv (by ring)
      · dsimp only [proxRegFun]
        rw [max_eq_left (sub_nonpos.2 (abs_le.2 ⟨by linarith [hs.1], hs.2⟩))]; ring
      · dsimp only [proxRegFun]; rw [abs_of_pos zero_lt_one, sub_self, max_self]; ring
    have h_ici : HasDerivWithinAt proxRegFun (-1) (Ici 1) 1 := by
      refine (((hp2 1).hasDerivWithinAt (s := Ici 1)).congr (fun s hs ↦ ?_) ?_).congr_deriv
        (by ring)
      · dsimp only [proxRegFun]
        rw [abs_of_nonneg (zero_le_one.trans hs), max_eq_right (sub_nonneg.2 hs)]; ring
      · dsimp only [proxRegFun]; rw [abs_of_pos zero_lt_one, sub_self, max_self]; ring
    have hunion := h_ici.union h_iic
    rw [Ici_union_Iic, hasDerivWithinAt_univ] at hunion
    refine hunion.congr_deriv ?_
    dsimp only [proxRegDeriv]; rw [min_self, max_eq_right (by linarith : (-1 : ℝ) ≤ 1)]; ring
  · have hev : proxRegFun =ᶠ[𝓝 z] fun s ↦ s ^ 2 / 2 - 2 * s + 1 := by
      filter_upwards [lt_mem_nhds hz1] with s hs
      dsimp only [proxRegFun]; rw [abs_of_pos (zero_lt_one.trans hs), max_eq_right (by linarith)]
      ring
    refine ((hp2 z).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [proxRegDeriv]; rw [min_eq_left hz1.le, max_eq_right (by linarith : (-1 : ℝ) ≤ 1)]
    ring

private lemma hasDerivAt_proxRegFun (z : ℝ) : HasDerivAt proxRegFun (proxRegDeriv z) z := by
  rcases lt_or_ge (-1) z with hz | hz
  · exact hasDerivAt_proxRegFun_of_gt hz
  · have hc := (hasDerivAt_proxRegFun_of_gt (by linarith : -1 < -z)).comp z (hasDerivAt_neg z)
    have hfeq : proxRegFun ∘ Neg.neg = proxRegFun := by ext t; simp [proxRegFun]
    rw [hfeq] at hc
    refine hc.congr_deriv ?_
    dsimp only [proxRegDeriv]
    rw [min_eq_left (by linarith : 1 ≤ -z), max_eq_right (by linarith : (-1 : ℝ) ≤ 1),
      max_eq_left (le_trans (min_le_right 1 z) hz)]; ring

private lemma proxRegFun_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 1 proxRegFun proxRegDeriv := by
  refine ⟨zero_le_one, fun z ↦ (hasDerivAt_proxRegFun z).hasGradientAt'.hasFDerivAt, fun x y ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  let c : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hc_mono : Monotone c := fun a b hab ↦ max_le_max le_rfl (min_le_min le_rfl hab)
  have hc_lip : ∀ a b, a ≤ b → c b - c a ≤ b - a := fun a b hab ↦ by dsimp only [c]; grind
  rcases le_total x y with hxy | hyx
  · have h0 := sub_nonneg.2 (hc_mono hxy); have h1 := hc_lip x y hxy
    rw [proxRegDeriv, proxRegDeriv, show x - y = -(y - x) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.2 hxy), abs_le]
    exact ⟨by linarith, by linarith⟩
  · have h0 := sub_nonneg.2 (hc_mono hyx); have h1 := hc_lip y x hyx
    rw [proxRegDeriv, proxRegDeriv, abs_of_nonneg (sub_nonneg.2 hyx), abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma proxRegFun_pen_ge (u z : ℝ) :
    (u ^ 2 - 4 * |u| - 2) / 6 ≤ proxRegFun z + (u - z) ^ 2 / 4 := by
  dsimp only [proxRegFun]
  rcases le_or_gt (|z|) 1 with hz | hz
  · rw [max_eq_left (sub_nonpos.2 hz)]
    have hb := abs_le.1 hz; have hz2 : z ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
    have huz : u * z ≤ |u| := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg u) hz)
    have hsq : 0 ≤ (|u| + 1) ^ 2 := sq_nonneg (|u| + 1)
    linarith [show (|u| + 1) ^ 2 = |u| ^ 2 + 2 * |u| + 1 by ring, sq_abs u]
  · rw [max_eq_right (sub_pos.2 hz).le]
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0]; nlinarith [sq_nonneg (z - (u + 4) / 3), le_abs_self u]
    · rw [abs_of_neg hz0]; nlinarith [sq_nonneg (z - (u - 4) / 3), neg_le_abs u]

private lemma moreauYosida_proxRegFun_two (u : ℝ) :
    TauCeti.moreauYosida (fun z : ℝ ↦ (proxRegFun z : EReal)) ⟨2, by norm_num⟩ u =
      (((u ^ 2 - 4 * |u| - 2) / 6 : ℝ) : EReal) := by
  let α : ℝ≥0 := ⟨2, by norm_num⟩
  have hα_val : (α : ℝ) = 2 := rfl
  have hα : 0 < α := NNReal.coe_pos.1 (by rw [hα_val]; norm_num)
  let z0 : ℝ := if 0 ≤ u then (u + 4) / 3 else (u - 4) / 3
  have hz0_val : proxRegFun z0 + (u - z0) ^ 2 / 4 = (u ^ 2 - 4 * |u| - 2) / 6 := by
    dsimp only [z0, proxRegFun]; split_ifs with hu
    · rw [abs_of_nonneg hu, abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_neg (not_le.1 hu), abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  have hmem : z0 ∈ TauCeti.moreauYosidaResolvent (fun z : ℝ ↦ (proxRegFun z : EReal)) α u := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [Real.norm_eq_abs, sq_abs, hα_val]
    linarith [hz0_val, proxRegFun_pen_ge u z,
      show (u - z0) ^ 2 / (2 * 2) = (u - z0) ^ 2 / 4 by ring,
      show (u - z) ^ 2 / (2 * 2) = (u - z) ^ 2 / 4 by ring]
  have hp := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hmem).2
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm, ← EReal.coe_add,
    Real.norm_eq_abs, sq_abs, hα_val] at hp
  rw [← hp, EReal.coe_eq_coe_iff]
  linarith [hz0_val, show (u - z0) ^ 2 / (2 * 2) = (u - z0) ^ 2 / 4 by ring]

/-- Counterexample showing that without convexity of `f` or `α * L < 1`, the backward-step
equivalence `y = z + α * g z ↔ z = y - α * ∇ F(y)` and gradient identity `g z = ∇ F(y)` fail even
on a bounded-below `1`-smooth loss whose Moreau-Yosida infimum is finite everywhere and smooth at
`y = -(1 / 2)` (`gF = 1 / 2`, `z = 1 / 2`, `g z = -(1 / 2)`). -/
theorem errata_lem3_nonconvex_large_alpha :
    ∃ (f g : ℝ → ℝ) (L : ℝ) (α : ℝ≥0) (y z gF : ℝ),
      0 < L ∧ 0 < α ∧ 1 / L < (α : ℝ) ∧
      (∀ w, -1 ≤ f w) ∧ TauCeti.HasLipschitzGrad L f g ∧
      (∀ u, TauCeti.moreauYosida (fun w : ℝ ↦ (f w : EReal)) α u =
        (taskMoreauEnv f α u : EReal)) ∧
      HasGradientAt (taskMoreauEnv f α) gF y ∧
      y = z + (α : ℝ) * g z ∧
      z ≠ y - (α : ℝ) * gF ∧ g z ≠ gF := by
  let α : ℝ≥0 := ⟨2, by norm_num⟩
  have hα_val : (α : ℝ) = 2 := rfl
  have hα : 0 < α := NNReal.coe_pos.1 (by rw [hα_val]; norm_num)
  have hF_real : ∀ u, taskMoreauEnv proxRegFun α u = (u ^ 2 - 4 * |u| - 2) / 6 := fun u ↦ by
    rw [taskMoreauEnv_def, TauCeti.moreauEnvelope_def, moreauYosida_proxRegFun_two u,
      EReal.toReal_coe]
  have hgrad : HasGradientAt (taskMoreauEnv proxRegFun α) (1 / 2) (-(1 / 2)) := by
    refine HasDerivAt.hasGradientAt' ?_
    have hev : taskMoreauEnv proxRegFun α =ᶠ[𝓝 (-(1 / 2))] fun u ↦ (u ^ 2 + 4 * u - 2) / 6 := by
      filter_upwards [gt_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)] with u hu
      rw [hF_real u, abs_of_neg hu]; ring
    have hd := (((hasDerivAt_pow 2 (-(1 / 2 : ℝ))).add
      ((hasDerivAt_id (-(1 / 2 : ℝ))).const_mul 4)).sub_const 2).div_const 6
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by norm_num)
  have hy_eq : -(1 / 2 : ℝ) = 1 / 2 + (α : ℝ) * proxRegDeriv (1 / 2) := by
    rw [hα_val, proxRegDeriv, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1 / 2)]; norm_num
  have hgz_ne : proxRegDeriv (1 / 2) ≠ 1 / 2 := by
    rw [proxRegDeriv, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1 / 2)]; norm_num
  refine ⟨proxRegFun, proxRegDeriv, 1, α, -(1 / 2), 1 / 2, 1 / 2, zero_lt_one, hα,
    by rw [hα_val]; norm_num, proxRegFun_bddBelow, proxRegFun_hasLipschitzGrad,
    fun u ↦ by rw [hF_real u, moreauYosida_proxRegFun_two u], hgrad, hy_eq,
    by rw [hα_val]; norm_num, hgz_ne⟩

/-- Counterexample showing that without convexity of `f` or `α * L < 1`, a bounded-below `1`-smooth
loss `f` with `α = 2 > 1 / L` and globally finite Moreau-Yosida infimum can fail to have a
differentiable Moreau envelope at `x = 2` (with left derivative `5 / 3` and right derivative
`1 / 3`). -/
theorem errata_lem2_nonconvex_large_alpha :
    ∃ (f g : ℝ → ℝ) (L : ℝ) (α : ℝ≥0) (x : ℝ),
      0 < L ∧ 0 < α ∧ 1 / L < (α : ℝ) ∧
      (∀ w, -(7 / 2) ≤ f w) ∧ TauCeti.HasLipschitzGrad L f g ∧
      (∀ u, TauCeti.moreauYosida (fun w : ℝ ↦ (f w : EReal)) α u =
        (taskMoreauEnv f α u : EReal)) ∧
      g x = 1 ∧ g (x - (α : ℝ) * g x) = 1 ∧
      HasDerivWithinAt (taskMoreauEnv f α) (5 / 3) (Iic x) x ∧
      HasDerivWithinAt (taskMoreauEnv f α) (1 / 3) (Ici x) x ∧
      ¬ DifferentiableAt ℝ (taskMoreauEnv f α) x ∧
      ¬ ∃ gF, HasGradientAt (taskMoreauEnv f α) gF x := by
  let f : ℝ → ℝ := fun w ↦ proxRegFun w + w
  let g : ℝ → ℝ := fun w ↦ proxRegDeriv w + 1
  let α : ℝ≥0 := ⟨2, by norm_num⟩
  have hα_val : (α : ℝ) = 2 := rfl
  have hα : 0 < α := NNReal.coe_pos.1 (by rw [hα_val]; norm_num)
  have hbdd : ∀ w, -(7 / 2) ≤ f w := fun w ↦ by
    dsimp only [f, proxRegFun]
    rcases le_or_gt (|w|) 1 with hw | hw
    · have hb := abs_le.1 hw; rw [max_eq_left (sub_nonpos.2 hw)]; nlinarith [hb.1, hb.2]
    · rw [max_eq_right (sub_pos.2 hw).le]
      rcases le_or_gt 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0]; nlinarith [sq_nonneg (w - 1)]
      · rw [abs_of_neg hw0]; nlinarith [sq_nonneg (w + 3)]
  have hsm : TauCeti.HasLipschitzGrad 1 f g := by
    refine ⟨zero_le_one, fun w ↦
      ((hasDerivAt_proxRegFun w).add (hasDerivAt_id w)).hasGradientAt'.hasFDerivAt, fun u v ↦ ?_⟩
    simpa [g, add_sub_add_comm] using proxRegFun_hasLipschitzGrad.lipschitz u v
  have hF_yosida : ∀ u, TauCeti.moreauYosida (fun w : ℝ ↦ (f w : EReal)) α u =
      ((((u - 2) ^ 2 - 4 * |u - 2| - 2) / 6 + u - 1 : ℝ) : EReal) := fun u ↦ by
    let z0 : ℝ := if 0 ≤ u - 2 then (u + 2) / 3 else (u - 6) / 3
    have hz0_val : f z0 + (u - z0) ^ 2 / 4 = ((u - 2) ^ 2 - 4 * |u - 2| - 2) / 6 + u - 1 := by
      dsimp only [z0, f, proxRegFun]; split_ifs with hu
      · rw [abs_of_nonneg hu, abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_neg (not_le.1 hu), abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
    have hmem : z0 ∈ TauCeti.moreauYosidaResolvent (fun w : ℝ ↦ (f w : EReal)) α u := by
      rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm, dist_eq_norm,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [Real.norm_eq_abs, sq_abs, hα_val]
      linarith [hz0_val, proxRegFun_pen_ge (u - 2) z,
        show f z0 + (u - z0) ^ 2 / (2 * 2) = f z0 + (u - z0) ^ 2 / 4 by ring,
        show f z + (u - z) ^ 2 / (2 * 2) = (proxRegFun z + (u - 2 - z) ^ 2 / 4) + (u - 1) by
          dsimp only [f]; ring]
    have hp := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hmem).2
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm, ← EReal.coe_add,
      Real.norm_eq_abs, sq_abs, hα_val] at hp
    rw [← hp, EReal.coe_eq_coe_iff]
    linarith [hz0_val, show (u - z0) ^ 2 / (2 * 2) = (u - z0) ^ 2 / 4 by ring]
  have hF_real : ∀ u, taskMoreauEnv f α u = ((u - 2) ^ 2 - 4 * |u - 2| - 2) / 6 + u - 1 :=
    fun u ↦ by rw [taskMoreauEnv_def, TauCeti.moreauEnvelope_def, hF_yosida u, EReal.toReal_coe]
  have hleft : HasDerivWithinAt (taskMoreauEnv f α) (5 / 3) (Iic 2) 2 := by
    have hd : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + 6 * u - 12) / 6) (5 / 3) 2 :=
      ((((hasDerivAt_pow 2 (2 : ℝ)).add ((hasDerivAt_id (2 : ℝ)).const_mul 6)).sub_const
        12).div_const 6).congr_deriv (by norm_num)
    refine (hd.hasDerivWithinAt (s := Iic 2)).congr (fun u hu ↦ ?_) (by rw [hF_real 2]; norm_num)
    rw [hF_real u, abs_of_nonpos (sub_nonpos.2 hu)]; ring
  have hright : HasDerivWithinAt (taskMoreauEnv f α) (1 / 3) (Ici 2) 2 := by
    have hd : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - 2 * u + 4) / 6) (1 / 3) 2 :=
      ((((hasDerivAt_pow 2 (2 : ℝ)).sub ((hasDerivAt_id (2 : ℝ)).const_mul 2)).add_const
        4).div_const 6).congr_deriv (by norm_num)
    refine (hd.hasDerivWithinAt (s := Ici 2)).congr (fun u hu ↦ ?_) (by rw [hF_real 2]; norm_num)
    rw [hF_real u, abs_of_nonneg (sub_nonneg.2 hu)]; ring
  have hndiff : ¬ DifferentiableAt ℝ (taskMoreauEnv f α) 2 := fun hd ↦ by
    have h1 := hleft.derivWithin (uniqueDiffWithinAt_Iic (2 : ℝ))
    have h2 := (hd.hasDerivAt.hasDerivWithinAt (s := Iic 2)).derivWithin
      (uniqueDiffWithinAt_Iic (2 : ℝ))
    have h3 := hright.derivWithin (uniqueDiffWithinAt_Ici (2 : ℝ))
    have h4 := (hd.hasDerivAt.hasDerivWithinAt (s := Ici 2)).derivWithin
      (uniqueDiffWithinAt_Ici (2 : ℝ))
    linarith
  have hg2 : g 2 = 1 := by
    dsimp only [g, proxRegDeriv]
    rw [min_eq_left (by norm_num : (1 : ℝ) ≤ 2), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have hg0 : g (2 - (α : ℝ) * g 2) = 1 := by
    rw [hg2, hα_val]; dsimp only [g, proxRegDeriv]
    rw [min_eq_right (by norm_num : (2 - 2 * 1 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 2 - 2 * 1)]; norm_num
  refine ⟨f, g, 1, α, 2, zero_lt_one, hα, by rw [hα_val]; norm_num, hbdd, hsm,
    fun u ↦ by rw [hF_real u, hF_yosida u], hg2, hg0, hleft, hright, hndiff,
    fun ⟨gF, hgF⟩ ↦ hndiff hgF.differentiableAt⟩

end ProxRegErrata

/-! ### 6. Intermediate Second-Derivative Formula in the iMAML Nonconvexity Example -/

section TheoremOneErrata

/-- Discrepancy in the intermediate second-derivative formula of the iMAML nonconvexity
construction: at `z(x₀) = 2 / 5` and `α = 1 / 25` (`x₀ = 3764 / 9375`), the formula written
without the factor `f'(z(x₀)) = 14 / 375` evaluates to `-8765625 / 3301174688 < 0`, whereas the
actual second derivative of
`φ(x) = Papers.arxiv_2301_06806.imamlMetaObj Papers.arxiv_2301_06806.imamlNonconvexBase α x`
at `x₀` equals `187500 / 14737387 > 0`. (The nonconvexity property itself still holds for every
`α > 0` at other points.) -/
theorem errata_thm1_hessian_formula_discrepancy :
    ∃ (α : ℝ≥0) (z φ : ℝ → ℝ) (x0 paperExpr : ℝ),
      (α : ℝ) = 1 / 25 ∧
      z = TauCeti.proximalMap (fun y : ℝ ↦ (imamlNonconvexBase y : EReal)) α ∧
      φ = imamlMetaObj imamlNonconvexBase (α : ℝ) ∧
      x0 = 2 / 5 + (α : ℝ) * imamlNonconvexDeriv (2 / 5) ∧
      paperExpr =
        -(2 * (α : ℝ)) / (5 * (1 + (α : ℝ) / 75) ^ 3) + 1 / (75 * (1 + (α : ℝ) / 75) ^ 2) ∧
      ConvexOn ℝ univ imamlNonconvexBase ∧
      TauCeti.HasLipschitzGrad (4 / 3) imamlNonconvexBase imamlNonconvexDeriv ∧
      TauCeti.HasLipschitzHessian 4 imamlNonconvexBase ∧
      (∀ x, HasDerivAt imamlNonconvexBase (imamlNonconvexDeriv x) x) ∧
      (∀ x, HasDerivAt imamlNonconvexDeriv (imamlNonconvexHess x) x) ∧
      x0 = 3764 / 9375 ∧
      z x0 = 2 / 5 ∧
      imamlNonconvexDeriv (2 / 5) = 14 / 375 ∧
      imamlNonconvexHess (2 / 5) = 1 / 75 ∧
      paperExpr = -(8765625 / 3301174688) ∧ paperExpr < 0 ∧
      HasDerivAt (deriv φ) (187500 / 14737387) x0 ∧
      0 < deriv (deriv φ) x0 := by
  let f := imamlNonconvexBase
  let f' := imamlNonconvexDeriv
  let f'' := imamlNonconvexHess
  let α : ℝ≥0 := ⟨1 / 25, by norm_num⟩
  have hα_pos : 0 < α := nnreal_div_pos (by norm_num) (by norm_num) (by norm_num)
  have hα_val : (α : ℝ) = 1 / 25 := rfl
  have hα_rpos : (0 : ℝ) < α := by rw [hα_val]; norm_num
  have hα_nn : (α : ℝ).toNNReal = α := Real.toNNReal_coe
  let z : ℝ → ℝ := TauCeti.proximalMap (fun y : ℝ ↦ (f y : EReal)) α
  let φ : ℝ → ℝ := imamlMetaObj f (α : ℝ)
  let x0 : ℝ := 2 / 5 + (α : ℝ) * f' (2 / 5)
  let paperExpr : ℝ :=
    -(2 * (α : ℝ)) / (5 * (1 + (α : ℝ) / 75) ^ 3) + 1 / (75 * (1 + (α : ℝ) / 75) ^ 2)
  have hd1_val : f' (2 / 5) = 14 / 375 := by
    dsimp only [f']; rw [imamlNonconvexDeriv_def]; norm_num
  have hd2_val : f'' (2 / 5) = 1 / 75 := by
    dsimp only [f'']; rw [imamlNonconvexHess_def]; norm_num
  have hx0_val : x0 = 3764 / 9375 := by simp only [x0, hd1_val, hα_val]; norm_num
  have hfp : ∀ x w : ℝ, w = z x ↔ w = x - (α : ℝ) * f' w := fun x w ↦ by
    have h := imamlProx_fixedPoint convexOn_imamlNonconvexBase
      hasLipschitzGrad_imamlNonconvexBase.continuous hα_rpos
      hasLipschitzGrad_imamlNonconvexBase.hasFDerivAt x w
    simpa only [z, f, f', hα_nn, smul_eq_mul] using h
  have hz_x0 : z x0 = 2 / 5 := ((hfp x0 (2 / 5)).2 (by simp only [x0]; ring)).symm
  have hpaper : paperExpr = -(8765625 / 3301174688) := by simp only [paperExpr, hα_val]; norm_num
  have hz_lip : LipschitzWith 1 z := by
    have hprop : TauCeti.IsProper (fun y : ℝ ↦ (f y : EReal)) := TauCeti.isProper_coe f
    have hconv : Convex ℝ {q : ℝ × ℝ | (f q.1 : EReal) ≤ q.2} :=
      convex_epigraph_of_convexOn convexOn_imamlNonconvexBase
    have hlsc : LowerSemicontinuous (fun y : ℝ ↦ (f y : EReal)) :=
      (continuous_coe_real_ereal.comp
        hasLipschitzGrad_imamlNonconvexBase.continuous).lowerSemicontinuous
    exact TauCeti.lipschitzWith_proximalMap hprop hconv hlsc hα_pos
  have hz_char : ∀ x : ℝ, z x + (α : ℝ) * f' (z x) = x := fun x ↦ by
    have h := (hfp x (z x)).1 rfl; linarith
  let h : ℝ → ℝ := fun t ↦ t + (α : ℝ) * f' t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (1 + (α : ℝ) * f'' t) t := fun t ↦
    (hasDerivAt_id t).fun_add ((hasDerivAt_imamlNonconvexDeriv t).const_mul (α : ℝ))
  have hh_pos : ∀ t : ℝ, 1 + (α : ℝ) * f'' t ≠ 0 := fun t ↦ by
    have hb : 0 ≤ f'' t := by
      dsimp only [f'']; rw [imamlNonconvexHess_def]; split_ifs with ht
      · nlinarith [sq_nonneg (3 * |t| - 1), sq_abs t]
      · norm_num
    linarith [mul_nonneg hα_rpos.le hb]
  have hz_deriv : ∀ x : ℝ, HasDerivAt z (1 + (α : ℝ) * f'' (z x))⁻¹ x := fun x ↦
    (hh_deriv (z x)).of_local_left_inverse hz_lip.continuous.continuousAt (hh_pos (z x))
      (Filter.Eventually.of_forall hz_char)
  let φ' : ℝ → ℝ := fun x ↦ f' (z x) * (1 + (α : ℝ) * f'' (z x))⁻¹
  have hφ_eq : ∀ x, φ x = f (z x) := fun x ↦ by
    dsimp only [φ, z]; rw [imamlMetaObj_apply, hα_nn]
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x ↦ by
    rw [funext hφ_eq]
    simpa [φ', Function.comp_def] using
      (hasDerivAt_imamlNonconvexBase (z x)).comp x (hz_deriv x)
  have hderiv_φ_eq : deriv φ = φ' := funext fun x ↦ (hφ_deriv x).deriv
  have hz_in_Ioo : ∀ x ∈ Metric.ball x0 (1 / 5), z x ∈ Ioo (0 : ℝ) 1 := fun x hx ↦ by
    have hdist := hz_lip.dist_le_mul x x0
    rw [NNReal.coe_one, one_mul, hz_x0, Real.dist_eq, Real.dist_eq] at hdist
    have hx_dist : |x - x0| < 1 / 5 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have habs := abs_lt.1 (hdist.trans_lt hx_dist)
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hz_deriv2 : HasDerivAt (fun x ↦ f'' (z x))
      ((6 * (2 / 5) - 2) * (1 + (α : ℝ) * f'' (z x0))⁻¹) x0 := by
    let p2 : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - 2 * t + 1 / 3
    have hp2 : HasDerivAt p2 (6 * (2 / 5 : ℝ) - 2) (z x0) := by
      rw [hz_x0]
      exact ((((hasDerivAt_pow 2 (2 / 5 : ℝ)).const_mul 3).fun_sub
        ((hasDerivAt_id (2 / 5 : ℝ)).const_mul 2)).add_const (1 / 3 : ℝ)).congr_deriv (by ring)
    have hev : (fun x ↦ f'' (z x)) =ᶠ[𝓝 x0] fun x ↦ p2 (z x) := by
      filter_upwards [Metric.ball_mem_nhds x0 (by norm_num : (0 : ℝ) < 1 / 5)] with x hx
      have hzx := hz_in_Ioo x hx
      dsimp only [f'', p2]
      rw [imamlNonconvexHess_def, abs_of_pos hzx.1, ite_eq_left hzx.2.le]
    exact (hp2.comp x0 (hz_deriv x0)).congr_of_eventuallyEq hev
  have hφ'_deriv : HasDerivAt φ' (187500 / 14737387) x0 := by
    have hd_z : HasDerivAt (fun x ↦ f' (z x)) (f'' (z x0) * (1 + (α : ℝ) * f'' (z x0))⁻¹) x0 :=
      (hasDerivAt_imamlNonconvexDeriv (z x0)).comp x0 (hz_deriv x0)
    have hden : HasDerivAt (fun x ↦ 1 + (α : ℝ) * f'' (z x))
        ((α : ℝ) * ((6 * (2 / 5) - 2) * (1 + (α : ℝ) * f'' (z x0))⁻¹)) x0 := by
      simpa using (hz_deriv2.const_mul (α : ℝ)).const_add 1
    have hprod : HasDerivAt φ' _ x0 := hd_z.fun_mul (hden.inv (hh_pos (z x0)))
    refine hprod.congr_deriv ?_
    rw [hz_x0, hd1_val, hd2_val, hα_val]; norm_num
  have hderiv2 : HasDerivAt (deriv φ) (187500 / 14737387) x0 := by
    rw [hderiv_φ_eq]; exact hφ'_deriv
  refine ⟨α, z, φ, x0, paperExpr, hα_val, rfl, rfl, rfl, rfl,
    convexOn_imamlNonconvexBase, hasLipschitzGrad_imamlNonconvexBase,
    hasLipschitzHessian_imamlNonconvexBase,
    hasDerivAt_imamlNonconvexBase, hasDerivAt_imamlNonconvexDeriv,
    hx0_val, hz_x0, hd1_val, hd2_val, hpaper, by linarith, hderiv2, ?_⟩
  rw [hderiv2.deriv]; norm_num

end TheoremOneErrata

end Papers.arxiv_2301_06806

end
