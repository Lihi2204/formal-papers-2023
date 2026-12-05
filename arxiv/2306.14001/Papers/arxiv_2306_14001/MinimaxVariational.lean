module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Kamburova, R. Marinov, N. Zlateva,
   "Saddle points in completely regular topological spaces", arXiv:2306.14001,
   https://arxiv.org/abs/2306.14001, DOI: https://doi.org/10.1007/s10013-024-00689-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14001.Characterization
public import Papers.arxiv_2306_14001.SaddleDefs

import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Variational Principles for Supinf, Infsup, and Saddle-Point Problems

Formalization under standard Lean axioms of the variational principles in Section 3 ("Variational
principle for saddle points", lines 249–328) of Detelina Kamburova, Rumen Marinov, and Nadia
Zlateva, *Saddle points in completely regular topological spaces* (`arXiv:2306.14001v1`).

Building on `SaddleDefs` and `Characterization`, we establish:
- The Kenderov–Revalski supinf variational principle (`supInf_variational_principle`) and its dual
  infsup variational principle (`infSup_variational_principle`) on completely regular spaces,
  together with counterexamples (`supInf_variational_principle_counterexample_without_lsc`,
  `infSup_variational_principle_counterexample_without_usc`) demonstrating that lower
  semicontinuity of $f(x_0, \cdot)$ (respectively upper semicontinuity of $f(\cdot, y_0)$) cannot
  be omitted from `(A1)`–`(A2)` (respectively `(A3)`–`(A4)`).
- The minimax variational principle for saddle points (`saddle_point_variational_principle`) under
  `(A1)`–`(A4)` and existence of approximate saddle points
  (`exists_approx_saddle_of_boundedProper`).
- The zero-gap variational principle for $\varepsilon$-saddle points
  (`epsSaddlePoint_variational_principle`).
- Zero-gap preservation (`dualityGap_add_perturb_eq_zero_of_additivelySeparable`) and the dense
  variational principle in $C_b(X) \times C_b(Y)$ (`dense_hasSaddlePoint_of_additivelySeparable`)
  for extended-real additively separable functionals $f(x, y) = f_1(x) + f_2(y)$.
- Concrete instantiation (`subExample_saddle_point_variational`) of both the $\varepsilon$-saddle
  and dense variational principles on $(0, 1) \times (0, 1]$ for $f(x, y) = x - y$.

## Main declarations

- `Papers.arxiv_2306_14001.supInf_variational_principle`,
  `Papers.arxiv_2306_14001.supInf_variational_principle_counterexample_without_lsc`.
- `Papers.arxiv_2306_14001.infSup_variational_principle`,
  `Papers.arxiv_2306_14001.infSup_variational_principle_counterexample_without_usc`.
- `Papers.arxiv_2306_14001.saddle_point_variational_principle`,
  `Papers.arxiv_2306_14001.exists_approx_saddle_of_boundedProper`,
  `Papers.arxiv_2306_14001.epsSaddlePoint_variational_principle`.
- `Papers.arxiv_2306_14001.dualityGap_add_perturb_eq_zero_of_additivelySeparable`,
  `Papers.arxiv_2306_14001.dense_hasSaddlePoint_of_additivelySeparable`.
- `Papers.arxiv_2306_14001.subExample_saddle_point_variational`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.14001v1`, Section 3,
lines 249–328):

- `\label{supinf}`, `\label{N1}` (line 250, Kenderov–Revalski supinf variational principle):
  `Papers.arxiv_2306_14001.supInf_variational_principle`,
  `Papers.arxiv_2306_14001.supInf_variational_principle_counterexample_without_lsc`.
- `\label{infsup}`, `\label{N2}` (line 258, infsup variational principle):
  `Papers.arxiv_2306_14001.infSup_variational_principle`,
  `Papers.arxiv_2306_14001.infSup_variational_principle_counterexample_without_usc`.
- `\label{saddle_point}` (line 271, minimax variational principle for saddle points):
  `Papers.arxiv_2306_14001.saddle_point_variational_principle`,
  `Papers.arxiv_2306_14001.subExample_saddle_point_variational`.
- Line 311 (existence of $(x_0, y_0)$ under `(A1)`–`(A4)`):
  `Papers.arxiv_2306_14001.exists_approx_saddle_of_boundedProper`.
- `\label{saddle_point2}` (line 320, variational principle for $\varepsilon$-saddle points when
  $\Delta_f = 0$): `Papers.arxiv_2306_14001.epsSaddlePoint_variational_principle`.
- Lines 324–327 (additively separable zero-gap preservation and dense variational principle):
  `Papers.arxiv_2306_14001.dualityGap_add_perturb_eq_zero_of_additivelySeparable`,
  `Papers.arxiv_2306_14001.dense_hasSaddlePoint_of_additivelySeparable`.

## Formalization Notes

See `README.md#formalization-notes` for two statement notes on `arXiv:2306.14001v1` Section 3:
1. Line 250: lower semicontinuity of $y \mapsto f(x_0, y)$ is required in
   addition to `(A1)`–`(A2)` (disproved without it in
   `supInf_variational_principle_counterexample_without_lsc`).
2. Line 258: upper semicontinuity of $x \mapsto f(x, y_0)$ is required in
   addition to `(A3)`–`(A4)` (disproved without it in
   `infSup_variational_principle_counterexample_without_usc`).
-/

public section

namespace Papers.arxiv_2306_14001

open Filter Set Topology TopologicalSpace VariationalAnalysis
open scoped BoundedContinuousFunction

/-! ### Private `EReal` helpers -/

private lemma ereal_iSup_neg' {ι : Sort*} (g : ι → EReal) :
    (⨆ i, -g i) = -⨅ i, g i := by
  refine le_antisymm (iSup_le fun i ↦ EReal.neg_le_neg_iff.mpr (iInf_le g i)) ?_
  rw [EReal.neg_le]
  exact le_iInf fun i ↦ EReal.neg_le.mp (le_iSup (fun j ↦ -g j) i)

private lemma ereal_iInf_neg' {ι : Sort*} (g : ι → EReal) :
    (⨅ i, -g i) = -⨆ i, g i := by
  have h := ereal_iSup_neg' (fun i ↦ -g i)
  simp only [neg_neg] at h
  exact neg_injective (by rw [neg_neg, h])

private lemma ereal_add_coe_assoc' (a : EReal) (b c : ℝ) :
    a + ((b + c : ℝ) : EReal) = a + (b : EReal) + (c : EReal) := by
  cases a <;> simp [← EReal.coe_add, add_assoc]

private lemma ereal_sub_coe' (a : EReal) (b : ℝ) :
    a - (b : EReal) = a + ((-b : ℝ) : EReal) := by
  rw [EReal.coe_neg]; rfl

private lemma ereal_neg_add_coe' (a : EReal) (b : ℝ) :
    -(a + (b : EReal)) = -a - (b : EReal) := by
  cases a <;> simp [← EReal.coe_add, ← EReal.coe_neg, sub_eq_add_neg, add_comm]

private lemma ereal_neg_sub_coe' (a : EReal) (b : ℝ) :
    -(a - (b : EReal)) = -a + (b : EReal) := by
  cases a <;> simp [ereal_sub_coe', ← EReal.coe_add, ← EReal.coe_neg, add_comm]

private lemma ereal_bot_add_of_ne_top' {a : EReal} (ha : a ≠ ⊤) : (⊥ : EReal) + a = ⊥ := by
  cases a with
  | bot => rfl
  | coe _ => rfl
  | top => exact absurd rfl ha

private lemma ereal_iInf_add_coe' {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    (⨅ i, (g i + (c : EReal))) = (⨅ i, g i) + (c : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ add_le_add (iInf_le g i) le_rfl)
  have h : (⨅ i, (g i + (c : EReal))) - (c : EReal) ≤ ⨅ i, g i := by
    refine le_iInf fun i ↦ ?_
    rw [ereal_sub_coe']
    calc
      (⨅ j, (g j + (c : EReal))) + ((-c : ℝ) : EReal)
          ≤ (g i + (c : EReal)) + ((-c : ℝ) : EReal) := add_le_add (iInf_le _ i) le_rfl
      _ = g i + (((c + (-c) : ℝ) : EReal)) := (ereal_add_coe_assoc' (g i) c (-c)).symm
      _ = g i := by simp
  calc
    (⨅ i, (g i + (c : EReal)))
        = (⨅ i, (g i + (c : EReal))) + (((-c + c : ℝ) : EReal)) := by simp
    _ = ((⨅ i, (g i + (c : EReal))) - (c : EReal)) + (c : EReal) := by
        rw [ereal_add_coe_assoc', ← ereal_sub_coe']
    _ ≤ (⨅ i, g i) + (c : EReal) := add_le_add h le_rfl

private lemma ereal_iSup_add_coe' {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    (⨆ i, (g i + (c : EReal))) = (⨆ i, g i) + (c : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [ereal_bot_add_of_ne_top' (EReal.coe_ne_top c)]
  · have h := ereal_iInf_add_coe' (fun i ↦ -g i) (-c)
    have h1 : (fun i ↦ -g i + ((-c : ℝ) : EReal)) = fun i ↦ -(g i + (c : EReal)) := by
      funext i
      rw [ereal_neg_add_coe', ereal_sub_coe']
    rw [h1, ereal_iInf_neg', ereal_iInf_neg'] at h
    have h2 : -⨆ i, (g i + (c : EReal)) = -((⨆ i, g i) + (c : EReal)) := by
      rw [h, ereal_neg_add_coe', ereal_sub_coe']
    exact neg_injective h2

private lemma ereal_iInf_sub_coe' {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    (⨅ i, (g i - (c : EReal))) = (⨅ i, g i) - (c : EReal) := by
  simp_rw [ereal_sub_coe']
  exact ereal_iInf_add_coe' g (-c)

private lemma ereal_sub_eq_coe_sub' {a b : EReal} (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤)
    (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) :
    a - b = ((a.toReal - b.toReal : ℝ) : EReal) := by
  lift a to ℝ using ⟨ha_top, ha_bot⟩
  lift b to ℝ using ⟨hb_top, hb_bot⟩
  simp [EReal.coe_sub]

private lemma upperSemicontinuous_iff_lowerSemicontinuous_neg' {X : Type*} [TopologicalSpace X]
    {g : X → EReal} :
    UpperSemicontinuous g ↔ LowerSemicontinuous (-g) := by
  constructor
  · intro hg x y hy
    have hy' : g x < -y := by
      have := EReal.neg_lt_neg_iff.mpr hy
      simpa using this
    filter_upwards [hg x (-y) hy'] with z hz
    have := EReal.neg_lt_neg_iff.mpr hz
    simpa using this
  · intro hg x y hy
    have hy' : -y < (-g) x := by
      simpa using EReal.neg_lt_neg_iff.mpr hy
    filter_upwards [hg x (-y) hy'] with z hz
    have := EReal.neg_lt_neg_iff.mpr hz
    simpa using this

private lemma ereal_add_coe_comm_assoc (a b : EReal) (c d : ℝ) :
    (a + b) + (c : EReal) + (d : EReal) = (a + (c : EReal)) + (b + (d : EReal)) := by
  cases a with
  | bot =>
    cases b <;> rfl
  | top =>
    cases b with
    | bot => rfl
    | top =>
      rw [EReal.top_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_top]
    | coe rb =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        ← EReal.coe_add, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe ra =>
    cases b with
    | bot =>
      rw [EReal.add_bot, ereal_bot_add_of_ne_top' (EReal.coe_ne_top _),
        ereal_bot_add_of_ne_top' (EReal.coe_ne_top _),
        EReal.add_bot]
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    | coe rb =>
      simp only [← EReal.coe_add]
      congr 1
      ring

/-! ### Supinf, infsup, and saddle-point variational principles -/

/-- Kenderov–Revalski supinf variational principle on completely regular spaces: under `(A1)`–`(A2)`
together with lower semicontinuity of the slice $y \mapsto f(x_0, y)$, if
$v_f(x_0) > V_f - \varepsilon$ ($\varepsilon > 0$) and $f(x_0, y_0) < v_f(x_0) + \delta$
($\delta > 0$), then there exist nonnegative bounded continuous functions $q : X \to \mathbb{R}_+$
and $p : Y \to \mathbb{R}_+$ with $q(x_0) = p(y_0) = 0$, $\|q\|_\infty < \varepsilon$,
$\|p\|_\infty < \delta$, such that $(x_0, y_0)$ solves the supinf problem for
$f(x, y) - q(x) + p(y)$. -/
theorem supInf_variational_principle
    {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} (h1 : IsSliceUpperSemicontinuous f) (h2 : IsSupInfMarginalBoundedProper f)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {x₀ : X} {y₀ : Y}
    (hf_lsc_x₀ : LowerSemicontinuous (fun y : Y ↦ f (x₀, y)))
    (hx₀ : supInfVal f - (ε : EReal) < supInfMarginal f x₀)
    (hy₀ : f (x₀, y₀) < supInfMarginal f x₀ + (δ : EReal)) :
    ∃ (q : X →ᵇ ℝ) (p : Y →ᵇ ℝ),
      (∀ x : X, 0 ≤ q x) ∧ (∀ y : Y, 0 ≤ p y) ∧
      q x₀ = 0 ∧ p y₀ = 0 ∧ ‖q‖ < ε ∧ ‖p‖ < δ ∧
      IsSupInfSol (fun z : X × Y ↦ f z - (q z.1 : EReal) + (p z.2 : EReal)) (x₀, y₀) := by
  have : Nonempty Y := ⟨y₀⟩
  have h2_pair := isSupInfMarginalBoundedProper_iff.mp h2
  have hv₀_ne_bot : supInfMarginal f x₀ ≠ ⊥ := (lt_of_le_of_lt bot_le hx₀).ne'
  have hv₀_ne_top : supInfMarginal f x₀ ≠ ⊤ := h2_pair.1.ne_top x₀
  have hv₀_dom : x₀ ∈ finiteDom (supInfMarginal f) := ⟨hv₀_ne_bot, hv₀_ne_top⟩
  have hf₀_ne_bot : f (x₀, y₀) ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot hv₀_ne_bot ?_
    rw [supInfMarginal_def]
    exact iInf_le (fun y ↦ f (x₀, y)) y₀
  have hf₀_ne_top : f (x₀, y₀) ≠ ⊤ := (lt_of_lt_of_le hy₀ le_top).ne
  have hf₀_dom : y₀ ∈ finiteDom (fun y ↦ f (x₀, y)) := ⟨hf₀_ne_bot, hf₀_ne_top⟩
  have hf_x₀_bdd : IsRealBoundedBelow (fun y : Y ↦ f (x₀, y)) :=
    ⟨(supInfMarginal f x₀).toReal, fun y ↦ by
      rw [coe_toReal_of_mem_finiteDom hv₀_dom, supInfMarginal_def]
      exact iInf_le (fun y' ↦ f (x₀, y')) y⟩
  have hnegv_lsc : LowerSemicontinuous (-supInfMarginal f) :=
    upperSemicontinuous_iff_lowerSemicontinuous_neg'.mp h1.upperSemicontinuous_supInfMarginal
  have hnegv_bdd : IsRealBoundedBelow (-supInfMarginal f) :=
    isRealBoundedBelow_neg_iff.mpr h2_pair.1
  have hnegv_dom : x₀ ∈ finiteDom (-supInfMarginal f) := by simpa using hv₀_dom
  have hnegv_lt : (-supInfMarginal f) x₀ < (⨅ x, (-supInfMarginal f) x) + (ε : EReal) := by
    have hiInf : (⨅ x, (-supInfMarginal f) x) = -supInfVal f :=
      (ereal_iInf_neg' (supInfMarginal f)).trans (by rw [supInfVal_def])
    rw [hiInf, Pi.neg_apply, ← coe_toReal_of_mem_finiteDom hv₀_dom, ← h2.coe_toReal_supInfVal]
    rw [← coe_toReal_of_mem_finiteDom hv₀_dom, ← h2.coe_toReal_supInfVal, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff] at hx₀
    rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨q, hq_nonneg, hq_x₀, hq_lt, _, hq_min⟩ :=
    kenderov_revalski_variational_principle hnegv_lsc hnegv_bdd hnegv_dom hε hnegv_lt
  have hq_max : ∀ x : X, supInfMarginal f x - (q x : EReal) ≤ supInfMarginal f x₀ := by
    intro x
    have hmx : (-supInfMarginal f) x₀ + (q x₀ : EReal) ≤ (-supInfMarginal f) x + (q x : EReal) :=
      hq_min (mem_univ x)
    rw [hq_x₀, EReal.coe_zero, add_zero, Pi.neg_apply, Pi.neg_apply] at hmx
    have hvx_ne_top : supInfMarginal f x ≠ ⊤ := h2_pair.1.ne_top x
    cases hvx : supInfMarginal f x with
    | bot =>
      simp [ereal_sub_coe']
    | top => exact absurd hvx hvx_ne_top
    | coe rx =>
      rw [hvx, ← coe_toReal_of_mem_finiteDom hv₀_dom, ← EReal.coe_neg, ← EReal.coe_neg,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hmx
      rw [← coe_toReal_of_mem_finiteDom hv₀_dom, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hy₀' : f (x₀, y₀) < (⨅ y, f (x₀, y)) + (δ : EReal) := by
    rwa [← supInfMarginal_def]
  obtain ⟨p, hp_nonneg, hp_y₀, hp_lt, hp_norm_eq, hp_min⟩ :=
    kenderov_revalski_variational_principle hf_lsc_x₀ hf_x₀_bdd hf₀_dom hδ hy₀'
  refine ⟨q, p, hq_nonneg, hp_nonneg, hq_x₀, hp_y₀, hq_lt, hp_lt, ?_⟩
  let g : X × Y → EReal := fun z ↦ f z - (q z.1 : EReal) + (p z.2 : EReal)
  have hg_at : g (x₀, y₀) = f (x₀, y₀) := by simp [g, hq_x₀, hp_y₀]
  have hg_x₀_min : supInfMarginal g x₀ = f (x₀, y₀) := by
    rw [supInfMarginal_def]
    refine le_antisymm ((iInf_le (fun y ↦ g (x₀, y)) y₀).trans_eq hg_at) (le_iInf fun y ↦ ?_)
    have hmy : f (x₀, y₀) + (p y₀ : EReal) ≤ f (x₀, y) + (p y : EReal) := hp_min (mem_univ y)
    simpa [g, hq_x₀, hp_y₀] using hmy
  have hp_norm_coe : (‖p‖ : EReal) = f (x₀, y₀) - supInfMarginal f x₀ := by
    rw [hp_norm_eq, ← supInfMarginal_def]
    have hdiff : f (x₀, y₀) - supInfMarginal f x₀ =
        (((f (x₀, y₀)).toReal - (supInfMarginal f x₀).toReal : ℝ) : EReal) :=
      ereal_sub_eq_coe_sub' hf₀_ne_bot hf₀_ne_top hv₀_ne_bot hv₀_ne_top
    rw [hdiff, EReal.toReal_coe]
  have hg_le : ∀ x : X, supInfMarginal g x ≤ f (x₀, y₀) := by
    intro x
    have h1' : supInfMarginal g x ≤ supInfMarginal f x - (q x : EReal) + (‖p‖ : EReal) := by
      rw [supInfMarginal_def, supInfMarginal_def,
        ← ereal_iInf_sub_coe' (fun y ↦ f (x, y)) (q x),
        ← ereal_iInf_add_coe' (fun y ↦ f (x, y) - (q x : EReal)) ‖p‖]
      refine le_iInf fun y ↦ (iInf_le (fun y' ↦ g (x, y')) y).trans ?_
      exact add_le_add le_rfl
        (EReal.coe_le_coe_iff.mpr (BoundedContinuousFunction.apply_le_norm p y))
    calc
      supInfMarginal g x
          ≤ supInfMarginal f x - (q x : EReal) + (‖p‖ : EReal) := h1'
      _ ≤ supInfMarginal f x₀ + (‖p‖ : EReal) := add_le_add (hq_max x) le_rfl
      _ = supInfMarginal f x₀ + (f (x₀, y₀) - supInfMarginal f x₀) := by rw [hp_norm_coe]
      _ = f (x₀, y₀) := by
        rw [← coe_toReal_of_mem_finiteDom hv₀_dom, ← coe_toReal_of_mem_finiteDom hf₀_dom,
          ← EReal.coe_sub, ← EReal.coe_add]
        congr 1
        ring
  have hg_V : supInfVal g = f (x₀, y₀) := by
    rw [supInfVal_def]
    exact le_antisymm (iSup_le hg_le) (hg_x₀_min.symm.le.trans (le_iSup (supInfMarginal g) x₀))
  exact isSupInfSol_iff.mpr ⟨hg_at.trans hg_x₀_min.symm, hg_x₀_min.trans hg_V.symm⟩

/-- Counterexample showing that the supinf variational principle fails under `(A1)`–`(A2)` alone
without lower semicontinuity of $y \mapsto f(x_0, y)$: on $X = \mathrm{Unit}$ and $Y = \mathbb{R}$,
the function $f((), y) = 1$ at $y = 0$ and $0$ for $y \ne 0$ satisfies `(A1)`–`(A2)` and the
approximate optimality inequalities at $((), 0)$ with $\varepsilon = 1$, $\delta = 2$, yet admits
no bounded continuous perturbation $p : \mathbb{R} \to_b \mathbb{R}$ vanishing at $0$ for which
$((), 0)$ solves the perturbed supinf problem. -/
theorem supInf_variational_principle_counterexample_without_lsc :
    let f : Unit × ℝ → EReal := fun z ↦ if z.2 = 0 then 1 else 0
    IsSliceUpperSemicontinuous f ∧ IsSupInfMarginalBoundedProper f ∧
      supInfVal f - ((1 : ℝ) : EReal) < supInfMarginal f () ∧
      f ((), 0) < supInfMarginal f () + ((2 : ℝ) : EReal) ∧
      ¬ ∃ (q : Unit →ᵇ ℝ) (p : ℝ →ᵇ ℝ),
        (∀ x : Unit, 0 ≤ q x) ∧ (∀ y : ℝ, 0 ≤ p y) ∧
        q () = 0 ∧ p 0 = 0 ∧ ‖q‖ < 1 ∧ ‖p‖ < 2 ∧
        IsSupInfSol (fun z : Unit × ℝ ↦ f z - (q z.1 : EReal) + (p z.2 : EReal)) ((), 0) := by
  dsimp only
  set f : Unit × ℝ → EReal := fun z ↦ if z.2 = 0 then 1 else 0
  have hv : supInfMarginal f () = 0 := by
    rw [supInfMarginal_def]
    refine le_antisymm ((iInf_le (fun y : ℝ ↦ f ((), y)) 1).trans_eq (by simp [f]))
      (le_iInf fun y ↦ ?_)
    by_cases hy : y = 0 <;> simp [f, hy]
  have hV : supInfVal f = 0 := by
    rw [supInfVal_def]
    refine le_antisymm (iSup_le fun x ↦ by cases x; exact hv.le) (hv.symm.le.trans (le_iSup _ ()))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine isSliceUpperSemicontinuous_iff.mpr fun y ↦ ?_
    have hconst : (fun x : Unit ↦ f (x, y)) = fun _ ↦ if y = 0 then (1 : EReal) else 0 :=
      funext fun _ ↦ rfl
    rw [hconst]
    exact continuous_const.upperSemicontinuous
  · refine isSupInfMarginalBoundedProper_iff.mpr ⟨isRealBoundedAbove_iff.mpr ⟨0, fun x ↦ by
      cases x; rw [hv, EReal.coe_zero]⟩, isFiniteProper_iff.mpr ⟨(), ?_⟩⟩
    rw [mem_finiteDom, hv]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
  · rw [hV, hv, ← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    norm_num
  · rw [hv, zero_add]
    change (if (0 : ℝ) = 0 then (1 : EReal) else 0) < ((2 : ℝ) : EReal)
    simp only [↓reduceIte, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    norm_num
  · rintro ⟨q, p, _, _, hq0, hp0, _, _, hsol⟩
    rw [isSupInfSol_iff, supInfMarginal_def] at hsol
    have hle : ∀ y : ℝ, y ≠ 0 → (1 : ℝ) ≤ p y := by
      intro y hy
      have h1 : f ((), 0) - (q () : EReal) + (p 0 : EReal) ≤
          f ((), y) - (q () : EReal) + (p y : EReal) :=
        hsol.1.le.trans (iInf_le (fun y' : ℝ ↦ f ((), y') - (q () : EReal) + (p y' : EReal)) y)
      simp only [f, ↓reduceIte, hy, hq0, hp0, EReal.coe_zero, sub_zero, add_zero, zero_add] at h1
      rwa [← EReal.coe_one, EReal.coe_le_coe_iff] at h1
    have hcont : Tendsto (fun n : ℕ ↦ p (1 / ((n : ℝ) + 1))) atTop (𝓝 (p 0)) :=
      p.continuous.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hp0] at hcont
    have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto' hcont fun n ↦ hle _ (by positivity)
    linarith

/-- Dual infsup variational principle on completely regular spaces: under `(A3)`–`(A4)` together
with upper semicontinuity of the slice $x \mapsto f(x, y_0)$, if $w_f(y_0) < W_f + \varepsilon$
($\varepsilon > 0$) and $f(x_0, y_0) > w_f(y_0) - \delta$ ($\delta > 0$), then there exist
nonnegative bounded continuous functions $h : X \to \mathbb{R}_+$ and $g : Y \to \mathbb{R}_+$ with
$h(x_0) = g(y_0) = 0$, $\|h\|_\infty < \delta$, $\|g\|_\infty < \varepsilon$, such that $(x_0, y_0)$
solves the infsup problem for $f(x, y) - h(x) + g(y)$. -/
theorem infSup_variational_principle
    {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} (h3 : IsSliceLowerSemicontinuous f) (h4 : IsInfSupMarginalBoundedProper f)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {x₀ : X} {y₀ : Y}
    (hf_usc_y₀ : UpperSemicontinuous (fun x : X ↦ f (x, y₀)))
    (hy₀ : infSupMarginal f y₀ < infSupVal f + (ε : EReal))
    (hx₀ : infSupMarginal f y₀ - (δ : EReal) < f (x₀, y₀)) :
    ∃ (h : X →ᵇ ℝ) (g : Y →ᵇ ℝ),
      (∀ x : X, 0 ≤ h x) ∧ (∀ y : Y, 0 ≤ g y) ∧
      h x₀ = 0 ∧ g y₀ = 0 ∧ ‖h‖ < δ ∧ ‖g‖ < ε ∧
      IsInfSupSol (fun z : X × Y ↦ f z - (h z.1 : EReal) + (g z.2 : EReal)) (x₀, y₀) := by
  let F : Y × X → EReal := fun q ↦ -f (q.2, q.1)
  have hF1 : IsSliceUpperSemicontinuous F := h3.neg_swap
  have hF2 : IsSupInfMarginalBoundedProper F := h4.neg_swap
  have hF_lsc : LowerSemicontinuous (fun x : X ↦ F (y₀, x)) :=
    upperSemicontinuous_iff_lowerSemicontinuous_neg'.mp hf_usc_y₀
  have hFy₀ : supInfVal F - (ε : EReal) < supInfMarginal F y₀ := by
    rw [supInfVal_neg_swap, supInfMarginal_neg_swap, ← ereal_neg_add_coe']
    exact EReal.neg_lt_neg_iff.mpr hy₀
  have hFx₀ : F (y₀, x₀) < supInfMarginal F y₀ + (δ : EReal) := by
    rw [supInfMarginal_neg_swap, ← ereal_neg_sub_coe']
    exact EReal.neg_lt_neg_iff.mpr hx₀
  obtain ⟨g, h, hg_nonneg, hh_nonneg, hg_y₀, hh_x₀, hg_lt, hh_lt, hsol⟩ :=
    supInf_variational_principle hF1 hF2 hε hδ hF_lsc hFy₀ hFx₀
  refine ⟨h, g, hh_nonneg, hg_nonneg, hh_x₀, hg_y₀, hh_lt, hg_lt, ?_⟩
  rw [← isSupInfSol_neg_swap_iff]
  have hEq : (fun q : Y × X ↦ -(f (q.2, q.1) - (h q.2 : EReal) + (g q.1 : EReal))) =
      fun q : Y × X ↦ F q - (g q.1 : EReal) + (h q.2 : EReal) := by
    funext ⟨y, x⟩
    dsimp [F]
    cases f (x, y) <;>
      simp [ereal_sub_coe', ← EReal.coe_add, ← EReal.coe_neg, add_assoc, add_comm, add_left_comm]
  rw [hEq]
  exact hsol

/-- Counterexample showing that the infsup variational principle fails under `(A3)`–`(A4)` alone
without upper semicontinuity of $x \mapsto f(x, y_0)$. -/
theorem infSup_variational_principle_counterexample_without_usc :
    let f : ℝ × Unit → EReal := fun z ↦ if z.1 = 0 then -1 else 0
    IsSliceLowerSemicontinuous f ∧ IsInfSupMarginalBoundedProper f ∧
      infSupMarginal f () < infSupVal f + ((1 : ℝ) : EReal) ∧
      infSupMarginal f () - ((2 : ℝ) : EReal) < f (0, ()) ∧
      ¬ ∃ (h : ℝ →ᵇ ℝ) (g : Unit →ᵇ ℝ),
        (∀ x : ℝ, 0 ≤ h x) ∧ (∀ y : Unit, 0 ≤ g y) ∧
        h 0 = 0 ∧ g () = 0 ∧ ‖h‖ < 2 ∧ ‖g‖ < 1 ∧
        IsInfSupSol (fun z : ℝ × Unit ↦ f z - (h z.1 : EReal) + (g z.2 : EReal)) (0, ()) := by
  dsimp only
  set f : ℝ × Unit → EReal := fun z ↦ if z.1 = 0 then -1 else 0
  have hw : infSupMarginal f () = 0 := by
    rw [infSupMarginal_def]
    refine le_antisymm (iSup_le fun x ↦ ?_)
      ((show (0 : EReal) = f (1, ()) by simp [f]).le.trans (le_iSup (fun x : ℝ ↦ f (x, ())) 1))
    by_cases hx : x = 0 <;> simp [f, hx]
  have hW : infSupVal f = 0 := by
    rw [infSupVal_def]
    refine le_antisymm ((iInf_le _ ()).trans_eq hw) (le_iInf fun y ↦ by cases y; exact hw.symm.le)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine isSliceLowerSemicontinuous_iff.mpr fun x ↦ ?_
    have hconst : (fun y : Unit ↦ f (x, y)) = fun _ ↦ if x = 0 then (-1 : EReal) else 0 :=
      funext fun _ ↦ rfl
    rw [hconst]
    exact continuous_const.lowerSemicontinuous
  · refine isInfSupMarginalBoundedProper_iff.mpr ⟨isRealBoundedBelow_iff.mpr ⟨0, fun y ↦ by
      cases y; rw [hw, EReal.coe_zero]⟩, isFiniteProper_iff.mpr ⟨(), ?_⟩⟩
    rw [mem_finiteDom, hw]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
  · rw [hW, hw, zero_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  · rw [hw, ← EReal.coe_zero, ← EReal.coe_sub]
    change (((0 - 2 : ℝ) : EReal)) < if (0 : ℝ) = 0 then (-1 : EReal) else 0
    simp only [↓reduceIte, ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
    norm_num
  · rintro ⟨h, g, _, _, hh0, hg0, _, _, hsol⟩
    rw [isInfSupSol_iff, infSupMarginal_def] at hsol
    have hle : ∀ x : ℝ, x ≠ 0 → (1 : ℝ) ≤ h x := by
      intro x hx
      have h1 : f (x, ()) - (h x : EReal) + (g () : EReal) ≤
          f (0, ()) - (h 0 : EReal) + (g () : EReal) :=
        (le_iSup (fun x' : ℝ ↦ f (x', ()) - (h x' : EReal) + (g () : EReal)) x).trans hsol.1.symm.le
      simp only [f, ↓reduceIte, hx, hh0, hg0, EReal.coe_zero, sub_zero, add_zero, zero_sub] at h1
      rw [← EReal.coe_neg, ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h1
      linarith
    have hcont : Tendsto (fun n : ℕ ↦ h (1 / ((n : ℝ) + 1))) atTop (𝓝 (h 0)) :=
      h.continuous.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hh0] at hcont
    have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto' hcont fun n ↦ hle _ (by positivity)
    linarith

/-- Minimax variational principle for saddle points on completely regular spaces: under
`(A1)`–`(A4)`, if $\varepsilon' > 0$, $\varepsilon'' > 0$, $v_f(x_0) > V_f - \varepsilon'$, and
$w_f(y_0) < W_f + \varepsilon''$, then there exist nonnegative bounded continuous functions
$k : X \to \mathbb{R}_+$ and $r : Y \to \mathbb{R}_+$ such that $k(x_0) = r(y_0) = 0$,
$\|k\|_\infty < 2\varepsilon' + \varepsilon'' + \Delta_f$,
$\|r\|_\infty < \varepsilon' + 2\varepsilon'' + \Delta_f$, and
$(x, y) \mapsto f(x, y) - k(x) + r(y)$ has a saddle point at $(x_0, y_0)$. -/
theorem saddle_point_variational_principle
    {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal}
    (h1 : IsSliceUpperSemicontinuous f) (h2 : IsSupInfMarginalBoundedProper f)
    (h3 : IsSliceLowerSemicontinuous f) (h4 : IsInfSupMarginalBoundedProper f)
    {ε' ε'' : ℝ} (hε' : 0 < ε') (hε'' : 0 < ε'') {x₀ : X} {y₀ : Y}
    (hx₀ : supInfVal f - (ε' : EReal) < supInfMarginal f x₀)
    (hy₀ : infSupMarginal f y₀ < infSupVal f + (ε'' : EReal)) :
    ∃ (k : X →ᵇ ℝ) (r : Y →ᵇ ℝ),
      (∀ x : X, 0 ≤ k x) ∧ (∀ y : Y, 0 ≤ r y) ∧
      k x₀ = 0 ∧ r y₀ = 0 ∧
      ‖k‖ < 2 * ε' + ε'' + (dualityGap f).toReal ∧
      ‖r‖ < ε' + 2 * ε'' + (dualityGap f).toReal ∧
      IsSaddlePoint (fun z : X × Y ↦ f z - (k z.1 : EReal) + (r z.2 : EReal)) (x₀, y₀) := by
  have h2_pair := isSupInfMarginalBoundedProper_iff.mp h2
  have h4_pair := isInfSupMarginalBoundedProper_iff.mp h4
  have hΔ_nonneg : 0 ≤ (dualityGap f).toReal := toReal_dualityGap_nonneg_of_boundedProper h2 h4
  have hV_coe : ((supInfVal f).toReal : EReal) = supInfVal f := h2.coe_toReal_supInfVal
  have hW_coe : ((infSupVal f).toReal : EReal) = infSupVal f := h4.coe_toReal_infSupVal
  have hΔ_eq : (dualityGap f).toReal = (infSupVal f).toReal - (supInfVal f).toReal := by
    have hEq := (dualityGap_finite_of_boundedProper h2 h4).2.2
    rw [hEq, EReal.toReal_coe]
  have hv₀_dom : x₀ ∈ finiteDom (supInfMarginal f) :=
    mem_finiteDom.mpr ⟨(lt_of_le_of_lt bot_le hx₀).ne', h2_pair.1.ne_top x₀⟩
  have hw₀_dom : y₀ ∈ finiteDom (infSupMarginal f) :=
    mem_finiteDom.mpr ⟨h4_pair.1.ne_bot y₀, (lt_of_lt_of_le hy₀ le_top).ne⟩
  have hf₀_dom : (x₀, y₀) ∈ finiteDom f := by
    have hlo : supInfMarginal f x₀ ≤ f (x₀, y₀) := by
      rw [supInfMarginal_def]; exact iInf_le (fun y ↦ f (x₀, y)) y₀
    have hhi : f (x₀, y₀) ≤ infSupMarginal f y₀ := by
      rw [infSupMarginal_def]; exact le_iSup (fun x ↦ f (x, y₀)) x₀
    exact mem_finiteDom.mpr
      ⟨ne_bot_of_le_ne_bot (mem_finiteDom.mp hv₀_dom).1 hlo,
        ne_top_of_le_ne_top (mem_finiteDom.mp hw₀_dom).2 hhi⟩
  have hv₀_gt : (supInfVal f).toReal - ε' < (supInfMarginal f x₀).toReal := by
    rw [← coe_toReal_of_mem_finiteDom hv₀_dom, ← hV_coe, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff] at hx₀
    exact hx₀
  have hw₀_lt : (infSupMarginal f y₀).toReal < (infSupVal f).toReal + ε'' := by
    rw [← coe_toReal_of_mem_finiteDom hw₀_dom, ← hW_coe, ← EReal.coe_add,
      EReal.coe_lt_coe_iff] at hy₀
    exact hy₀
  have hv₀_le_f₀ : (supInfMarginal f x₀).toReal ≤ (f (x₀, y₀)).toReal := by
    rw [← EReal.coe_le_coe_iff, coe_toReal_of_mem_finiteDom hv₀_dom,
      coe_toReal_of_mem_finiteDom hf₀_dom, supInfMarginal_def]
    exact iInf_le (fun y ↦ f (x₀, y)) y₀
  have hf₀_le_w₀ : (f (x₀, y₀)).toReal ≤ (infSupMarginal f y₀).toReal := by
    rw [← EReal.coe_le_coe_iff, coe_toReal_of_mem_finiteDom hf₀_dom,
      coe_toReal_of_mem_finiteDom hw₀_dom, infSupMarginal_def]
    exact le_iSup (fun x ↦ f (x, y₀)) x₀
  let δ : ℝ := ε' + ε'' + (dualityGap f).toReal
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hsupinf_δ : f (x₀, y₀) < supInfMarginal f x₀ + (δ : EReal) := by
    rw [← coe_toReal_of_mem_finiteDom hf₀_dom, ← coe_toReal_of_mem_finiteDom hv₀_dom,
      ← EReal.coe_add, EReal.coe_lt_coe_iff]
    dsimp [δ]; linarith
  have hinfsup_δ : infSupMarginal f y₀ - (δ : EReal) < f (x₀, y₀) := by
    rw [← coe_toReal_of_mem_finiteDom hw₀_dom, ← coe_toReal_of_mem_finiteDom hf₀_dom,
      ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    dsimp [δ]; linarith
  obtain ⟨q, p, hq_nonneg, hp_nonneg, hq_x₀, hp_y₀, hq_lt, hp_lt, hsupinf_sol⟩ :=
    supInf_variational_principle h1 h2 hε' hδ_pos
      (isSliceLowerSemicontinuous_iff.mp h3 x₀) hx₀ hsupinf_δ
  obtain ⟨h, g, hh_nonneg, hg_nonneg, hh_x₀, hg_y₀, hh_lt, hg_lt, hinfsup_sol⟩ :=
    infSup_variational_principle h3 h4 hε'' hδ_pos
      (isSliceUpperSemicontinuous_iff.mp h1 y₀) hy₀ hinfsup_δ
  let k : X →ᵇ ℝ := h + q
  let r : Y →ᵇ ℝ := p + g
  have hk_nonneg : ∀ x : X, 0 ≤ k x := fun x ↦ add_nonneg (hh_nonneg x) (hq_nonneg x)
  have hr_nonneg : ∀ y : Y, 0 ≤ r y := fun y ↦ add_nonneg (hp_nonneg y) (hg_nonneg y)
  have hk_x₀ : k x₀ = 0 := by simp [k, hh_x₀, hq_x₀]
  have hr_y₀ : r y₀ = 0 := by simp [r, hp_y₀, hg_y₀]
  have hk_norm : ‖k‖ < 2 * ε' + ε'' + (dualityGap f).toReal :=
    (norm_add_le h q).trans_lt (by dsimp [δ] at hh_lt; linarith)
  have hr_norm : ‖r‖ < ε' + 2 * ε'' + (dualityGap f).toReal :=
    (norm_add_le p g).trans_lt (by dsimp [δ] at hp_lt; linarith)
  refine ⟨k, r, hk_nonneg, hr_nonneg, hk_x₀, hr_y₀, hk_norm, hr_norm, ?_⟩
  rw [isSaddlePoint_iff]
  constructor
  · intro x
    have h1x : f (x, y₀) - (h x : EReal) + (g y₀ : EReal) ≤ f (x₀, y₀) := by
      have hsup := le_iSup (fun x' : X ↦ f (x', y₀) - (h x' : EReal) + (g y₀ : EReal)) x
      have heq := (isInfSupSol_iff.mp hinfsup_sol).1.symm
      rw [infSupMarginal_def] at heq
      exact hsup.trans_eq (by simpa [hh_x₀, hg_y₀] using heq)
    have hkx : f (x, y₀) - (k x : EReal) + (r y₀ : EReal) ≤
        f (x, y₀) - (h x : EReal) + (g y₀ : EReal) := by
      rw [hr_y₀, hg_y₀, EReal.coe_zero, add_zero, add_zero, ereal_sub_coe', ereal_sub_coe']
      exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by
        change -(h x + q x) ≤ -h x
        linarith [hq_nonneg x]))
    exact hkx.trans (h1x.trans_eq (by simp [hk_x₀, hr_y₀]))
  · intro y
    have h1y : f (x₀, y₀) ≤ f (x₀, y) - (q x₀ : EReal) + (p y : EReal) := by
      have hinf := iInf_le (fun y' : Y ↦ f (x₀, y') - (q x₀ : EReal) + (p y' : EReal)) y
      have heq := (isSupInfSol_iff.mp hsupinf_sol).1
      rw [supInfMarginal_def] at heq
      exact (by simpa [hq_x₀, hp_y₀] using heq : f (x₀, y₀) = _).le.trans hinf
    have hry : f (x₀, y) - (q x₀ : EReal) + (p y : EReal) ≤
        f (x₀, y) - (k x₀ : EReal) + (r y : EReal) := by
      simp only [hq_x₀, hk_x₀, EReal.coe_zero, sub_zero]
      exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by
        change p y ≤ p y + g y
        linarith [hg_nonneg y]))
    have h0 : f (x₀, y₀) - (k x₀ : EReal) + (r y₀ : EReal) = f (x₀, y₀) := by
      simp [hk_x₀, hr_y₀]
    exact h0.le.trans (h1y.trans hry)

/-- Under `(A2)` and `(A4)`, for any $\varepsilon' > 0$ and $\varepsilon'' > 0$ there always exist
$x_0 \in X$ and $y_0 \in Y$ satisfying $v_f(x_0) > V_f - \varepsilon'$ and
$w_f(y_0) < W_f + \varepsilon''$. -/
theorem exists_approx_saddle_of_boundedProper {X Y : Type*} {f : X × Y → EReal}
    (h2 : IsSupInfMarginalBoundedProper f) (h4 : IsInfSupMarginalBoundedProper f)
    {ε' ε'' : ℝ} (hε' : 0 < ε') (hε'' : 0 < ε'') :
    ∃ (x₀ : X) (y₀ : Y),
      supInfVal f - (ε' : EReal) < supInfMarginal f x₀ ∧
      infSupMarginal f y₀ < infSupVal f + (ε'' : EReal) := by
  have hx : ∃ x₀ : X, supInfVal f - (ε' : EReal) < supInfMarginal f x₀ := by
    have hlt : supInfVal f - (ε' : EReal) < supInfVal f := by
      rw [← h2.coe_toReal_supInfVal, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      linarith
    exact lt_iSup_iff.mp (hlt.trans_eq (supInfVal_def f))
  have hy : ∃ y₀ : Y, infSupMarginal f y₀ < infSupVal f + (ε'' : EReal) := by
    have hlt : infSupVal f < infSupVal f + (ε'' : EReal) := by
      rw [← h4.coe_toReal_infSupVal, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    exact iInf_lt_iff.mp ((infSupVal_def f).symm.trans_lt hlt)
  obtain ⟨x₀, hx₀⟩ := hx
  obtain ⟨y₀, hy₀⟩ := hy
  exact ⟨x₀, y₀, hx₀, hy₀⟩

/-- Zero-gap variational principle for $\varepsilon$-saddle points: under `(A1)`–`(A4)` and
$\Delta_f = 0$, for any $\varepsilon > 0$ and any $\varepsilon$-saddle point $(x_0, y_0)$ of $f$,
there exist nonnegative bounded continuous functions $k : X \to \mathbb{R}_+$ and
$r : Y \to \mathbb{R}_+$ with $k(x_0) = r(y_0) = 0$, $\|k\|_\infty < \varepsilon$, and
$\|r\|_\infty < \varepsilon$, such that $f(x, y) - k(x) + r(y)$ has a saddle point at
$(x_0, y_0)$. -/
theorem epsSaddlePoint_variational_principle
    {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal}
    (h1 : IsSliceUpperSemicontinuous f) (h2 : IsSupInfMarginalBoundedProper f)
    (h3 : IsSliceLowerSemicontinuous f) (h4 : IsInfSupMarginalBoundedProper f)
    {ε : ℝ} {x₀ : X} {y₀ : Y}
    (hsp : IsEpsSaddlePoint f ε (x₀, y₀)) :
    ∃ (k : X →ᵇ ℝ) (r : Y →ᵇ ℝ),
      (∀ x : X, 0 ≤ k x) ∧ (∀ y : Y, 0 ≤ r y) ∧
      k x₀ = 0 ∧ r y₀ = 0 ∧ ‖k‖ < ε ∧ ‖r‖ < ε ∧
      IsSaddlePoint (fun z : X × Y ↦ f z - (k z.1 : EReal) + (r z.2 : EReal)) (x₀, y₀) := by
  obtain ⟨hgap, hε, hx₀, hy₀⟩ := isEpsSaddlePoint_iff.mp hsp
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨k, r, hk_nn, hr_nn, hk0, hr0, hk_lt, hr_lt, hsp'⟩ :=
    saddle_point_variational_principle h1 h2 h3 h4 hε3 hε3 hx₀ hy₀
  rw [hgap, EReal.toReal_zero] at hk_lt hr_lt
  refine ⟨k, r, hk_nn, hr_nn, hk0, hr0, ?_, ?_, hsp'⟩ <;> linarith

/-- For an additively separable extended-real function $f(x, y) = f_1(x) + f_2(y)$ satisfying
`(A2)` and `(A4)`, the perturbed function $f(x, y) + k(x) + r(y)$ has zero duality gap for every
$k \in C_b(X)$ and $r \in C_b(Y)$. -/
theorem dualityGap_add_perturb_eq_zero_of_additivelySeparable
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} {f₁ : X → EReal} {f₂ : Y → EReal}
    (hf : ∀ p : X × Y, f p = f₁ p.1 + f₂ p.2)
    (h2 : IsSupInfMarginalBoundedProper f) (h4 : IsInfSupMarginalBoundedProper f)
    (k : X →ᵇ ℝ) (r : Y →ᵇ ℝ) :
    dualityGap (fun p : X × Y ↦ f p + (k p.1 : EReal) + (r p.2 : EReal)) = 0 := by
  let g : X × Y → EReal := fun p ↦ f p + (k p.1 : EReal) + (r p.2 : EReal)
  let g₁ : X → EReal := fun x ↦ f₁ x + (k x : EReal)
  let g₂ : Y → EReal := fun y ↦ f₂ y + (r y : EReal)
  have hg_eq : ∀ p : X × Y, g p = g₁ p.1 + g₂ p.2 := fun p ↦ by
    dsimp [g, g₁, g₂]
    rw [hf p]
    exact ereal_add_coe_comm_assoc (f₁ p.1) (f₂ p.2) (k p.1) (r p.2)
  have h2' : IsSupInfMarginalBoundedProper g := isSupInfMarginalBoundedProper_add_separable h2 k r
  have h4' : IsInfSupMarginalBoundedProper g := isInfSupMarginalBoundedProper_add_separable h4 k r
  obtain ⟨x₀, hx₀⟩ := (isSupInfMarginalBoundedProper_iff.mp h2').2.nonempty
  obtain ⟨y₀, hy₀⟩ := (isInfSupMarginalBoundedProper_iff.mp h4').2.nonempty
  rw [mem_finiteDom] at hx₀ hy₀
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  have hg₂_ne_bot : ∀ y : Y, g₂ y ≠ ⊥ := by
    intro y hy_bot
    have hle : supInfMarginal g x₀ ≤ g (x₀, y) := by
      rw [supInfMarginal_def]; exact iInf_le (fun y' ↦ g (x₀, y')) y
    rw [hg_eq (x₀, y), hy_bot, EReal.add_bot] at hle
    exact hx₀.1 (le_bot_iff.mp hle)
  have hg₁_x₀_ne_bot : g₁ x₀ ≠ ⊥ := by
    intro hx_bot
    have hall_bot : ∀ y' : Y, g (x₀, y') = ⊥ := by
      intro y'
      rw [hg_eq (x₀, y'), hx_bot]
      cases g₂ y' <;> rfl
    have hbot : supInfMarginal g x₀ = ⊥ := by
      rw [supInfMarginal_def]; simp_rw [hall_bot]; simp
    exact hx₀.1 hbot
  have hg₁_ne_top : ∀ x : X, g₁ x ≠ ⊤ := by
    intro x hx_top
    have hge : g (x, y₀) ≤ infSupMarginal g y₀ := by
      rw [infSupMarginal_def]; exact le_iSup (fun x' ↦ g (x', y₀)) x
    rw [hg_eq (x, y₀), hx_top, EReal.top_add_of_ne_bot (hg₂_ne_bot y₀)] at hge
    exact hy₀.2 (top_le_iff.mp hge)
  set r₁₀ : ℝ := (g₁ x₀).toReal
  have hr₁₀ : (r₁₀ : EReal) = g₁ x₀ := EReal.coe_toReal (hg₁_ne_top x₀) hg₁_x₀_ne_bot
  have hv_x₀ : supInfMarginal g x₀ = (⨅ y : Y, g₂ y) + (r₁₀ : EReal) := by
    rw [supInfMarginal_def]
    have h1 : (fun y : Y ↦ g (x₀, y)) = fun y : Y ↦ g₂ y + (r₁₀ : EReal) := by
      funext y; rw [hg_eq (x₀, y), ← hr₁₀, add_comm]
    rw [h1]
    exact ereal_iInf_add_coe' g₂ r₁₀
  have hinf₂_fin : (⨅ y : Y, g₂ y) ≠ ⊥ ∧ (⨅ y : Y, g₂ y) ≠ ⊤ := by
    refine ⟨?_, ?_⟩
    · intro hbot
      rw [hbot, ereal_bot_add_of_ne_top' (EReal.coe_ne_top _)] at hv_x₀
      exact hx₀.1 hv_x₀
    · intro htop
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hv_x₀
      exact hx₀.2 hv_x₀
  set b : ℝ := (⨅ y : Y, g₂ y).toReal
  have hb : (b : EReal) = ⨅ y : Y, g₂ y := EReal.coe_toReal hinf₂_fin.2 hinf₂_fin.1
  have hv_all : ∀ x : X, supInfMarginal g x = g₁ x + (b : EReal) := by
    intro x
    cases hgx : g₁ x with
    | bot =>
      rw [ereal_bot_add_of_ne_top' (EReal.coe_ne_top b), supInfMarginal_def]
      obtain ⟨y₁, hy₁_lt⟩ := iInf_lt_iff.mp (lt_top_iff_ne_top.mpr hinf₂_fin.2)
      refine le_bot_iff.mp ((iInf_le (fun y ↦ g (x, y)) y₁).trans_eq ?_)
      rw [hg_eq (x, y₁), hgx, ereal_bot_add_of_ne_top' hy₁_lt.ne]
    | top => exact absurd hgx (hg₁_ne_top x)
    | coe rx =>
      rw [supInfMarginal_def]
      have h1 : (fun y : Y ↦ g (x, y)) = fun y : Y ↦ g₂ y + (rx : EReal) := by
        funext y; rw [hg_eq (x, y), hgx, add_comm]
      rw [h1, ereal_iInf_add_coe' g₂ rx, ← hb, add_comm]
  have hV : supInfVal g = (⨆ x : X, g₁ x) + (b : EReal) := by
    rw [supInfVal_def]; simp_rw [hv_all]; exact ereal_iSup_add_coe' g₁ b
  have hsup₁_fin : (⨆ x : X, g₁ x) ≠ ⊥ ∧ (⨆ x : X, g₁ x) ≠ ⊤ := by
    refine ⟨?_, ?_⟩
    · intro hbot
      rw [hbot, ereal_bot_add_of_ne_top' (EReal.coe_ne_top _)] at hV
      exact h2'.supInfVal_finite.1 hV
    · intro htop
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hV
      exact h2'.supInfVal_finite.2 hV
  set a : ℝ := (⨆ x : X, g₁ x).toReal
  have ha : (a : EReal) = ⨆ x : X, g₁ x := EReal.coe_toReal hsup₁_fin.2 hsup₁_fin.1
  have hw_all : ∀ y : Y, infSupMarginal g y = (a : EReal) + g₂ y := by
    intro y
    cases hgy : g₂ y with
    | bot => exact absurd hgy (hg₂_ne_bot y)
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot a), infSupMarginal_def]
      obtain ⟨x₁, hx₁_gt⟩ := lt_iSup_iff.mp (bot_lt_iff_ne_bot.mpr hsup₁_fin.1)
      refine top_le_iff.mp (le_trans ?_ (le_iSup (fun x ↦ g (x, y)) x₁))
      rw [hg_eq (x₁, y), hgy, EReal.add_top_of_ne_bot hx₁_gt.ne']
    | coe ry =>
      rw [infSupMarginal_def]
      have h1 : (fun x : X ↦ g (x, y)) = fun x : X ↦ g₁ x + (ry : EReal) := by
        funext x; rw [hg_eq (x, y), hgy]
      rw [h1, ereal_iSup_add_coe' g₁ ry, ← ha]
  have hW : infSupVal g = (a : EReal) + (b : EReal) := by
    rw [infSupVal_def]
    simp_rw [hw_all, add_comm (a : EReal)]
    rw [ereal_iInf_add_coe' g₂ a, ← hb, add_comm]
  rw [dualityGap_def, hW, hV, ← ha, ← EReal.coe_add,
    EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]

/-- Dense variational principle for saddle points of additively separable functions: if $X$ and $Y$
are completely regular spaces and $f : X \times Y \to [-\infty, +\infty]$ satisfies `(A1)`–`(A4)`
and $f(x, y) = f_1(x) + f_2(y)$ for all $(x, y) \in X \times Y$, then the set of perturbations
$(k, r) \in C_b(X) \times C_b(Y)$ for which $(x, y) \mapsto f(x, y) + k(x) + r(y)$ has a saddle
point is dense in $C_b(X) \times C_b(Y)$. -/
theorem dense_hasSaddlePoint_of_additivelySeparable
    {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} {f₁ : X → EReal} {f₂ : Y → EReal}
    (h1 : IsSliceUpperSemicontinuous f) (h2 : IsSupInfMarginalBoundedProper f)
    (h3 : IsSliceLowerSemicontinuous f) (h4 : IsInfSupMarginalBoundedProper f)
    (hf : ∀ p : X × Y, f p = f₁ p.1 + f₂ p.2) :
    Dense {p : (X →ᵇ ℝ) × (Y →ᵇ ℝ) |
      ∃ z : X × Y, IsSaddlePoint
        (fun q : X × Y ↦ f q + (p.1 q.1 : EReal) + (p.2 q.2 : EReal)) z} := by
  rw [Metric.dense_iff]
  rintro ⟨k, r⟩ ε hε
  let g : X × Y → EReal := fun q ↦ f q + (k q.1 : EReal) + (r q.2 : EReal)
  have hg1 : IsSliceUpperSemicontinuous g := isSliceUpperSemicontinuous_add_separable h1 k r
  have hg2 : IsSupInfMarginalBoundedProper g := isSupInfMarginalBoundedProper_add_separable h2 k r
  have hg3 : IsSliceLowerSemicontinuous g := isSliceLowerSemicontinuous_add_separable h3 k r
  have hg4 : IsInfSupMarginalBoundedProper g := isInfSupMarginalBoundedProper_add_separable h4 k r
  have hgap : dualityGap g = 0 := dualityGap_add_perturb_eq_zero_of_additivelySeparable hf h2 h4 k r
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := exists_approx_saddle_of_boundedProper hg2 hg4 hε3 hε3
  have hsp : IsEpsSaddlePoint g ε (x₀, y₀) := isEpsSaddlePoint_iff.mpr ⟨hgap, hε, hx₀, hy₀⟩
  obtain ⟨dk, dr, _, _, _, _, hdk_lt, hdr_lt, hsp'⟩ :=
    epsSaddlePoint_variational_principle hg1 hg2 hg3 hg4 hsp
  refine ⟨(k - dk, r + dr), ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hdk_lt
    · rw [dist_eq_norm, add_sub_cancel_left]
      exact hdr_lt
  · refine ⟨(x₀, y₀), ?_⟩
    have hEq : (fun q : X × Y ↦ f q + ((k - dk) q.1 : EReal) + ((r + dr) q.2 : EReal)) =
        fun q : X × Y ↦ g q - (dk q.1 : EReal) + (dr q.2 : EReal) := by
      funext ⟨x, y⟩
      dsimp [g]
      rw [FunLike.coe_sub, Pi.sub_apply,
        FunLike.coe_add, Pi.add_apply, ereal_sub_coe',
        ← ereal_add_coe_assoc', ← ereal_add_coe_assoc', ← ereal_add_coe_assoc',
        ← ereal_add_coe_assoc']
      congr 1
      congr 1
      ring
    rwa [hEq]

/-- Concrete instantiation of `saddle_point_variational_principle` and
`dense_hasSaddlePoint_of_additivelySeparable` on $(0, 1) \times (0, 1]$ for $f(x, y) = x - y$
at $x_0 = 3/4$, $y_0 = 3/4$: although $f$ itself has no saddle point, for $\varepsilon = 1$ there
exist nonnegative bounded continuous perturbations $k, r$ of norm $< 1$ creating a saddle point at
$(3/4, 3/4)$, and the set of saddle-point-inducing perturbations is dense in
$C_b((0, 1)) \times C_b((0, 1])$. -/
theorem subExample_saddle_point_variational :
    let x₀ : Set.Ioo (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
    let y₀ : Set.Ioc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
    (∃ (k : Set.Ioo (0 : ℝ) 1 →ᵇ ℝ) (r : Set.Ioc (0 : ℝ) 1 →ᵇ ℝ),
      (∀ x, 0 ≤ k x) ∧ (∀ y, 0 ≤ r y) ∧ k x₀ = 0 ∧ r y₀ = 0 ∧ ‖k‖ < 1 ∧ ‖r‖ < 1 ∧
      IsSaddlePoint (fun z ↦ subExampleFn z - (k z.1 : EReal) + (r z.2 : EReal)) (x₀, y₀)) ∧
    Dense {p : (Set.Ioo (0 : ℝ) 1 →ᵇ ℝ) × (Set.Ioc (0 : ℝ) 1 →ᵇ ℝ) |
      ∃ z, IsSaddlePoint
        (fun q ↦ subExampleFn q + (p.1 q.1 : EReal) + (p.2 q.2 : EReal)) z} := by
  intro x₀ y₀
  obtain ⟨hV, hW, hgap, h1, h2, h3, h4, _⟩ := subExample_dualityGap_eq_zero_and_no_saddlePoint
  refine ⟨?_, ?_⟩
  · have hsp : IsEpsSaddlePoint subExampleFn 1 (x₀, y₀) := by
      refine isEpsSaddlePoint_iff.mpr ⟨hgap, zero_lt_one, ?_, ?_⟩
      · rw [hV, supInfMarginal_subExampleFn, ← EReal.coe_zero, ← EReal.coe_sub,
          EReal.coe_lt_coe_iff]
        change (0 : ℝ) - 1 / 3 < (3 / 4 : ℝ) - 1
        norm_num
      · rw [hW, infSupMarginal_subExampleFn, zero_add, EReal.coe_lt_coe_iff]
        change 1 - (3 / 4 : ℝ) < 1 / 3
        norm_num
    exact epsSaddlePoint_variational_principle h1 h2 h3 h4 hsp
  · refine dense_hasSaddlePoint_of_additivelySeparable
      (f₁ := fun x : Set.Ioo (0 : ℝ) 1 ↦ ((x : ℝ) : EReal))
      (f₂ := fun y : Set.Ioc (0 : ℝ) 1 ↦ ((-(y : ℝ) : ℝ) : EReal))
      h1 h2 h3 h4 fun p ↦ ?_
    rw [subExampleFn_def, ← EReal.coe_add, sub_eq_add_neg]

end Papers.arxiv_2306_14001
