module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Assunção, O. P. Ferreira, L. F.
   Prudente, "A generalized conditional gradient method for multiobjective composite
   optimization problems", arXiv:2302.12912 (v1), https://arxiv.org/abs/2302.12912. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import Papers.arxiv_2302_12912.CompositeProblem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive and Diminishing Step Sizes, Trajectories, and Adaptive Descent

This module formalizes the adaptive and diminishing step-size rules from Section 4 together with
the sufficient-descent lemma (**Lemma 14**) from Subsection 4.2 of
P. B. Assunção, O. P. Ferreira, and L. F. Prudente, *A generalized conditional gradient method for
multiobjective composite optimization problems* (`arXiv:2302.12912v1`):

- Adaptive step size `adaptiveStep`, together with quadratic-model
  optimality and uniqueness over `(0, 1]` (`isMinOn_adaptiveStep`, `isMinOn_Ioc_adaptiveStep`).
- Diminishing step size `diminishingStep`, bridged to
  `TauCeti.frankWolfeStepSize` (`diminishingStep_eq_frankWolfeStepSize`).
- Conditional-gradient run predicates `IsAdaptiveRun` and `IsDiminishingRun` and unconditional
  existence witnesses `exists_adaptiveRun` and `exists_diminishingRun`.
- **Lemma 14** (`compositeObjVec_adaptive_descent`, `erealCompositeObjVec_adaptive_descent`,
  `antitone_compositeObjVec_of_isAdaptiveRun`).

## Main declarations

- `Papers.arxiv_2302_12912.adaptiveStep`, `Papers.arxiv_2302_12912.isMinOn_adaptiveStep`,
  `Papers.arxiv_2302_12912.isMinOn_Ioc_adaptiveStep`,
  `Papers.arxiv_2302_12912.diminishingStep`.
- `Papers.arxiv_2302_12912.IsAdaptiveRun`, `Papers.arxiv_2302_12912.exists_adaptiveRun`,
  `Papers.arxiv_2302_12912.IsDiminishingRun`, `Papers.arxiv_2302_12912.exists_diminishingRun`.
- `Papers.arxiv_2302_12912.compositeObjVec_adaptive_descent`,
  `Papers.arxiv_2302_12912.erealCompositeObjVec_adaptive_descent`,
  `Papers.arxiv_2302_12912.antitone_compositeObjVec_of_isAdaptiveRun`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`Section 4`, `Subsection 4.2`, lines 424–436 and 694–721):

- `\label{eq:fixed.step}`: `adaptiveStep`, `isMinOn_adaptiveStep`, `isMinOn_Ioc_adaptiveStep`,
  `adaptiveStep_quad_le`.
- `\label{eq:dimstep}`: `diminishingStep`, `diminishingStep_eq_frankWolfeStepSize`.
- `\label{Alg:CondG}`: `IsAdaptiveRun`, `exists_adaptiveRun`, `IsDiminishingRun`,
  `exists_diminishingRun`.
- `\label{lemma descente}`, `\label{des.mon.3}`: `compositeObjVec_adaptive_descent`,
  `erealCompositeObjVec_adaptive_descent`, `compositeObjVec_adaptive_step_le`,
  `antitone_compositeObjVec_of_isAdaptiveRun`, `antitone_erealCompositeObjVec_of_isAdaptiveRun`.

## Formalization Notes

- None in the statements formalized here; in `\label{eq:fixed.step}`, the equivalence with
  `\argmin_{\lambda \in (0, 1]}` requires `θ(x^k) < 0` and `0 < L` (non-stationary iterates),
  handled explicitly in `isMinOn_Ioc_adaptiveStep`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

/-! ### Adaptive and diminishing step sizes -/

section AdaptiveStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

/-- Adaptive step size `min {1, |θ(x)| / (L ‖d(x)‖^2)}` (guarded as `0` when `d(x) = 0`,
`θ(x) = 0`, or `L ≤ 0`). -/
def adaptiveStep (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (L : ℝ) (x : E) : ℝ :=
  if ‖gapDir H hG hDom x‖ = 0 ∨ gapFun H G x = 0 ∨ L ≤ 0 then 0
  else min 1 (|gapFun H G x| / (L * ‖gapDir H hG hDom x‖ ^ 2))

/-- Definitional formula for `adaptiveStep`. -/
theorem adaptiveStep_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (L : ℝ) (x : E) :
    adaptiveStep H G hG hDom L x =
      if ‖gapDir H hG hDom x‖ = 0 ∨ gapFun H G x = 0 ∨ L ≤ 0 then 0
      else min 1 (|gapFun H G x| / (L * ‖gapDir H hG hDom x‖ ^ 2)) := rfl

/-- When `0 < L` and `gapFun H G x < 0`, `adaptiveStep` equals
`min 1 (|gapFun H G x| / (L * ‖gapDir H hG hDom x‖ ^ 2))`. -/
theorem adaptiveStep_eq_min {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {L : ℝ} (hL : 0 < L)
    {x : E} (hθ : gapFun H G x < 0) :
    adaptiveStep H G hG hDom L x =
      min 1 (|gapFun H G x| / (L * ‖gapDir H hG hDom x‖ ^ 2)) := by
  have hd := gapDir_ne_zero_of_gapFun_lt_zero hG hDom hθ
  rw [adaptiveStep_def, ite_eq_right_iff.2]
  rintro (h1 | h2 | h3)
  · exact absurd (norm_eq_zero.1 h1) hd
  · exact absurd h2 hθ.ne
  · exact absurd h3 (not_le.2 hL)

/-- Nonnegativity of `adaptiveStep`. -/
theorem adaptiveStep_nonneg (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (L : ℝ) (x : E) :
    0 ≤ adaptiveStep H G hG hDom L x := by
  rw [adaptiveStep_def]; split_ifs with h
  · exact le_rfl
  · push Not at h; exact le_min zero_le_one (div_nonneg (abs_nonneg _) (by positivity [h.2.2]))

/-- Upper bound `adaptiveStep ≤ 1`. -/
theorem adaptiveStep_le_one (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (L : ℝ) (x : E) :
    adaptiveStep H G hG hDom L x ≤ 1 := by
  rw [adaptiveStep_def]; split_ifs <;> [exact zero_le_one; exact min_le_left _ _]

/-- Membership of `adaptiveStep` in `[0, 1]`. -/
theorem adaptiveStep_mem_Icc (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (L : ℝ) (x : E) :
    adaptiveStep H G hG hDom L x ∈ Icc 0 1 :=
  ⟨adaptiveStep_nonneg H G hG hDom L x, adaptiveStep_le_one H G hG hDom L x⟩

/-- Strict positivity of `adaptiveStep` when `0 < L` and `gapFun H G x < 0`. -/
theorem adaptiveStep_pos {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {L : ℝ} (hL : 0 < L)
    {x : E} (hθ : gapFun H G x < 0) :
    0 < adaptiveStep H G hG hDom L x := by
  rw [adaptiveStep_eq_min hG hDom hL hθ]
  have hdn : 0 < ‖gapDir H hG hDom x‖ :=
    norm_pos_iff.2 (gapDir_ne_zero_of_gapFun_lt_zero hG hDom hθ)
  exact lt_min zero_lt_one (div_pos (abs_pos.2 hθ.ne) (by positivity))

/-- Membership of `adaptiveStep` in `(0, 1]` when `0 < L` and `gapFun H G x < 0`. -/
theorem adaptiveStep_mem_Ioc {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {L : ℝ} (hL : 0 < L)
    {x : E} (hθ : gapFun H G x < 0) :
    adaptiveStep H G hG hDom L x ∈ Ioc 0 1 :=
  ⟨adaptiveStep_pos hG hDom hL hθ, adaptiveStep_le_one H G hG hDom L x⟩

/-- Quadratic-model optimality of `adaptiveStep`: for `0 < L` and `x ∈ dom(G)`, `adaptiveStep`
minimizes `lam ↦ lam * θ(x) + (L / 2) * ‖d(x)‖^2 * lam^2` over `Set.Icc 0 1`. -/
theorem isMinOn_adaptiveStep {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {L : ℝ} (hL : 0 < L)
    {x : E} (hx : x ∈ vecEffDom G) :
    IsMinOn (fun lam ↦ lam * gapFun H G x + (L / 2) * ‖gapDir H hG hDom x‖ ^ 2 * lam ^ 2)
      (Icc 0 1) (adaptiveStep H G hG hDom L x) := by
  intro lam hlam
  change adaptiveStep H G hG hDom L x * gapFun H G x +
      (L / 2) * ‖gapDir H hG hDom x‖ ^ 2 * adaptiveStep H G hG hDom L x ^ 2 ≤
    lam * gapFun H G x + (L / 2) * ‖gapDir H hG hDom x‖ ^ 2 * lam ^ 2
  rcases (gapFun_nonpos hG hDom hx).eq_or_lt with hθ0 | hθ_lt
  · rw [adaptiveStep_def, ite_eq_left (Or.inr (Or.inl hθ0)), hθ0]
    linarith [show 0 ≤ (L / 2) * ‖gapDir H hG hDom x‖ ^ 2 * lam ^ 2 by positivity]
  · set θ := gapFun H G x; set d := gapDir H hG hDom x
    set c := L * ‖d‖ ^ 2; set lam0 := adaptiveStep H G hG hDom L x
    have hdn : 0 < ‖d‖ := norm_pos_iff.2 (gapDir_ne_zero_of_gapFun_lt_zero hG hDom hθ_lt)
    have hc : 0 < c := by positivity
    have hlam0_eq : lam0 = min 1 (-θ / c) := by
      dsimp only [lam0, θ, c, d]; rw [adaptiveStep_eq_min hG hDom hL hθ_lt, abs_of_neg hθ_lt]
    have hdiff_id : lam * θ + (L / 2) * ‖d‖ ^ 2 * lam ^ 2 -
        (lam0 * θ + (L / 2) * ‖d‖ ^ 2 * lam0 ^ 2) =
        (lam - lam0) * (θ + (c / 2) * (lam + lam0)) := by dsimp only [c]; ring
    have hdiff_nn : 0 ≤ (lam - lam0) * (θ + (c / 2) * (lam + lam0)) := by
      by_cases hle : -θ / c ≤ 1
      · have hlam0_val : lam0 = -θ / c := hlam0_eq.trans (min_eq_right hle)
        have hθ_eq : θ = -c * lam0 := by rw [hlam0_val]; field_simp [hc.ne']
        rw [show (lam - lam0) * (θ + (c / 2) * (lam + lam0)) = (c / 2) * (lam - lam0) ^ 2 by
          rw [hθ_eq]; ring]
        positivity
      · have hgt : 1 < -θ / c := not_le.1 hle
        have hθc : θ + c < 0 := by linarith [show c < -θ by simpa using (lt_div_iff₀ hc).1 hgt]
        rw [hlam0_eq.trans (min_eq_left hgt.le)]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hlam.2) (by nlinarith [hc, hlam.2])
    linarith

/-- Variational characterization `\label{eq:fixed.step}` over `(0, 1]`: when `0 < L` and
`θ(x) < 0`, `adaptiveStep` is the unique minimizer of
`lam ↦ -|θ(x)| * lam + (L / 2) * ‖d(x)‖^2 * lam^2` on `Set.Ioc 0 1`. -/
theorem isMinOn_Ioc_adaptiveStep {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {L : ℝ} (hL : 0 < L)
    {x : E} (hx : x ∈ vecEffDom G) (hθ : gapFun H G x < 0) :
    let q : ℝ → ℝ := fun lam ↦ -|gapFun H G x| * lam + (L / 2) * ‖gapDir H hG hDom x‖ ^ 2 * lam ^ 2
    adaptiveStep H G hG hDom L x ∈ Ioc 0 1 ∧
      IsMinOn q (Ioc 0 1) (adaptiveStep H G hG hDom L x) ∧
      ∀ lam ∈ Ioc 0 1, IsMinOn q (Ioc 0 1) lam → lam = adaptiveStep H G hG hDom L x := by
  intro q
  have hmem := adaptiveStep_mem_Ioc hG hDom hL hθ
  have hq_eq : ∀ lam : ℝ, q lam =
      lam * gapFun H G x + (L / 2) * ‖gapDir H hG hDom x‖ ^ 2 * lam ^ 2 := fun lam ↦ by
    dsimp only [q]; rw [abs_of_neg hθ]; ring
  have hmin : IsMinOn q (Ioc 0 1) (adaptiveStep H G hG hDom L x) := fun lam hlam ↦ by
    change q (adaptiveStep H G hG hDom L x) ≤ q lam
    rw [hq_eq, hq_eq]
    exact isMinOn_adaptiveStep hG hDom hL hx ⟨hlam.1.le, hlam.2⟩
  refine ⟨hmem, hmin, fun lam hlam hlam_min ↦ ?_⟩
  set θ := gapFun H G x; set d := gapDir H hG hDom x
  set c := L * ‖d‖ ^ 2; set lam0 := adaptiveStep H G hG hDom L x
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 (gapDir_ne_zero_of_gapFun_lt_zero hG hDom hθ)
  have hc : 0 < c := by positivity
  have hq_le : q lam ≤ q lam0 := hlam_min hmem
  have hq_ge : q lam0 ≤ q lam := hmin hlam
  have hdiff_zero : (lam - lam0) * (θ + (c / 2) * (lam + lam0)) = 0 := by
    have heq : q lam - q lam0 = (lam - lam0) * (θ + (c / 2) * (lam + lam0)) := by
      rw [hq_eq, hq_eq]; dsimp only [c, θ, d]; ring
    linarith
  have hlam0_eq : lam0 = min 1 (-θ / c) := by
    dsimp only [lam0, θ, c, d]; rw [adaptiveStep_eq_min hG hDom hL hθ, abs_of_neg hθ]
  rcases mul_eq_zero.1 hdiff_zero with hsub | hlin
  · exact sub_eq_zero.1 hsub
  · by_cases hle : -θ / c ≤ 1
    · have hlam0_val : lam0 = -θ / c := hlam0_eq.trans (min_eq_right hle)
      have hθ_eq : θ = -c * lam0 := by rw [hlam0_val]; field_simp [hc.ne']
      rw [hθ_eq] at hlin
      have hsum : (c / 2) * (lam - lam0) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left (by positivity))
    · have hgt : 1 < -θ / c := not_le.1 hle
      have hθc : θ + c < 0 := by linarith [show c < -θ by simpa using (lt_div_iff₀ hc).1 hgt]
      have hlam0_one : lam0 = 1 := hlam0_eq.trans (min_eq_left hgt.le)
      nlinarith [hlam.2, hlam0_one]

/-- Comparison of the quadratic model at `adaptiveStep` against any `β ∈ [0, 1]`. -/
theorem adaptiveStep_quad_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {L : ℝ} (hL : 0 < L)
    {x : E} (hx : x ∈ vecEffDom G) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    adaptiveStep H G hG hDom L x * gapFun H G x +
        (L / 2) * ‖gapDir H hG hDom x‖ ^ 2 * adaptiveStep H G hG hDom L x ^ 2 ≤
      β * gapFun H G x + (L / 2) * ‖gapDir H hG hDom x‖ ^ 2 * β ^ 2 :=
  isMinOn_adaptiveStep hG hDom hL hx ⟨hβ0, hβ1⟩

end AdaptiveStep

section DiminishingStep

/-- Diminishing step size `λ_k = 2 / (k + 2)`, coinciding with `TauCeti.frankWolfeStepSize`. -/
def diminishingStep (k : ℕ) : ℝ := TauCeti.frankWolfeStepSize k

/-- Bridge identity equating `diminishingStep` with `TauCeti.frankWolfeStepSize`. -/
theorem diminishingStep_eq_frankWolfeStepSize (k : ℕ) :
    diminishingStep k = TauCeti.frankWolfeStepSize k := rfl

/-- Definitional formula `diminishingStep k = 2 / (k + 2)`. -/
theorem diminishingStep_def (k : ℕ) : diminishingStep k = 2 / ((k : ℝ) + 2) :=
  TauCeti.frankWolfeStepSize_def k

/-- Initial value `diminishingStep 0 = 1`. -/
@[simp, grind =]
theorem diminishingStep_zero : diminishingStep 0 = 1 := TauCeti.frankWolfeStepSize_zero

/-- Strict positivity of `diminishingStep`. -/
theorem diminishingStep_pos (k : ℕ) : 0 < diminishingStep k := TauCeti.frankWolfeStepSize_pos k

/-- Nonnegativity of `diminishingStep`. -/
theorem diminishingStep_nonneg (k : ℕ) : 0 ≤ diminishingStep k :=
  TauCeti.frankWolfeStepSize_nonneg k

/-- Upper bound `diminishingStep k ≤ 1`. -/
theorem diminishingStep_le_one (k : ℕ) : diminishingStep k ≤ 1 :=
  TauCeti.frankWolfeStepSize_le_one k

/-- Membership of `diminishingStep k` in `(0, 1]`. -/
theorem diminishingStep_mem_Ioc (k : ℕ) : diminishingStep k ∈ Ioc 0 1 :=
  TauCeti.frankWolfeStepSize_mem_Ioc k

/-- Membership of `diminishingStep k` in `[0, 1]`. -/
theorem diminishingStep_mem_Icc (k : ℕ) : diminishingStep k ∈ Icc 0 1 :=
  TauCeti.frankWolfeStepSize_mem_Icc k

end DiminishingStep

/-! ### Conditional-gradient trajectories with adaptive and diminishing step sizes -/

section Trajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

/-- A sequence `x : ℕ → E` is an adaptive conditional-gradient run if `x 0 ∈ dom(G)` and at each
step `k`, if `θ(x^k) = 0` the iteration terminates (`x^{k+1} = x^k`), while otherwise
`x^{k+1} = x^k + λ_k d(x^k)` with the adaptive step size `λ_k` for `L = max_j L_j`. -/
def IsAdaptiveRun (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) (x : ℕ → E) : Prop :=
  x 0 ∈ vecEffDom G ∧ ∀ k : ℕ,
    x (k + 1) =
      if gapFun H G (x k) = 0 then x k
      else x k + adaptiveStep H G hG hDom (maxLipGrad hLip) (x k) • gapDir H hG hDom (x k)

/-- Definitional formula for `IsAdaptiveRun`. -/
theorem isAdaptiveRun_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) (x : ℕ → E) :
    IsAdaptiveRun H G hG hDom hLip x =
      (x 0 ∈ vecEffDom G ∧ ∀ k : ℕ,
        x (k + 1) =
          if gapFun H G (x k) = 0 then x k
          else x k + adaptiveStep H G hG hDom (maxLipGrad hLip) (x k) • gapDir H hG hDom (x k)) :=
  rfl

/-- Logical characterization of `IsAdaptiveRun`. -/
@[simp, grind =]
theorem isAdaptiveRun_iff {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E} :
    IsAdaptiveRun H G hG hDom hLip x ↔
      x 0 ∈ vecEffDom G ∧ ∀ k : ℕ,
        x (k + 1) =
          if gapFun H G (x k) = 0 then x k
          else x k + adaptiveStep H G hG hDom (maxLipGrad hLip) (x k) • gapDir H hG hDom (x k) :=
  Iff.rfl

private theorem convex_comb_mem_vecEffDom {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {x : E} (hx : x ∈ vecEffDom G) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    x + lam • gapDir H hG hDom x ∈ vecEffDom G := by
  have hpt : x + lam • gapDir H hG hDom x = (1 - lam) • x + lam • gapMinimizer H hG hDom x := by
    rw [gapDir_def, smul_sub, sub_smul, one_smul]; abel
  rw [hpt]
  exact hDom.convex hx (gapMinimizer_mem hG hDom x) (sub_nonneg.2 hlam1) hlam0
    (sub_add_cancel 1 lam)

/-- Every iterate of an adaptive run remains in `vecEffDom G`. -/
theorem IsAdaptiveRun.mem_vecEffDom {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x)
    (k : ℕ) : x k ∈ vecEffDom G := by
  induction k with
  | zero => exact hx.1
  | succ k ih =>
    rw [hx.2 k]; split_ifs
    · exact ih
    · exact convex_comb_mem_vecEffDom hG hDom ih
        (adaptiveStep_nonneg H G hG hDom (maxLipGrad hLip) (x k))
        (adaptiveStep_le_one H G hG hDom (maxLipGrad hLip) (x k))

/-- Along an adaptive run, `gapFun H G (x k) ≤ 0` for all `k`. -/
theorem IsAdaptiveRun.gapFun_nonpos {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x)
    (k : ℕ) : gapFun H G (x k) ≤ 0 :=
  Papers.arxiv_2302_12912.gapFun_nonpos hG hDom (hx.mem_vecEffDom k)

/-- Once an adaptive run hits `gapFun H G (x k) = 0`, all subsequent iterates remain equal to
`x k`. -/
theorem IsAdaptiveRun.eq_of_gapFun_eq_zero {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x)
    {k : ℕ} (hk : gapFun H G (x k) = 0) : ∀ n : ℕ, k ≤ n → x n = x k := fun n hkn ↦ by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [hx.2 m, ih, ite_eq_left hk]

/-- Dichotomy for an adaptive run: either it terminates at a step `k` with `gapFun H G (x k) = 0`
(remaining constant thereafter), or `gapFun H G (x k) < 0` for all `k`. -/
theorem IsAdaptiveRun.dichotomy {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x) :
    (∃ k : ℕ, gapFun H G (x k) = 0 ∧ ∀ n : ℕ, k ≤ n → x n = x k) ∨
      (∀ k : ℕ, gapFun H G (x k) < 0) := by
  by_cases h : ∃ k : ℕ, gapFun H G (x k) = 0
  · obtain ⟨k, hk⟩ := h; exact Or.inl ⟨k, hk, hx.eq_of_gapFun_eq_zero hk⟩
  · push Not at h; exact Or.inr fun k ↦ lt_of_le_of_ne (hx.gapFun_nonpos k) (h k)

/-- Concrete recursive construction of the adaptive conditional-gradient sequence from `x₀`. -/
def adaptiveSeq (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
    let xk := adaptiveSeq H G hG hDom hLip x0 k
    if gapFun H G xk = 0 then xk
    else xk + adaptiveStep H G hG hDom (maxLipGrad hLip) xk • gapDir H hG hDom xk

/-- Initial term of `adaptiveSeq` is `x0`. -/
@[simp, grind =]
theorem adaptiveSeq_zero (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) (x0 : E) :
    adaptiveSeq H G hG hDom hLip x0 0 = x0 := rfl

/-- `adaptiveSeq` satisfies `IsAdaptiveRun` whenever `x0 ∈ vecEffDom G`. -/
theorem isAdaptiveRun_adaptiveSeq (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) {x0 : E} (hx0 : x0 ∈ vecEffDom G) :
    IsAdaptiveRun H G hG hDom hLip (adaptiveSeq H G hG hDom hLip x0) := ⟨hx0, fun _ ↦ rfl⟩

/-- Unconditional existence of an adaptive conditional-gradient trajectory starting from any
`x₀ ∈ dom(G)`, either terminating at a Pareto critical point or having `θ(x^k) < 0` for all `k`. -/
theorem exists_adaptiveRun (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    (hLip : HasLipschitzGradPart H) {x0 : E} (hx0 : x0 ∈ vecEffDom G) :
    ∃ x : ℕ → E, x 0 = x0 ∧ IsAdaptiveRun H G hG hDom hLip x ∧
      ((∃ k : ℕ, IsParetoCritical (erealCompositeObjVec H G) (x k) ∧
          ∀ n : ℕ, k ≤ n → x n = x k) ∨
        (∀ k : ℕ, gapFun H G (x k) < 0)) := by
  have hrun := isAdaptiveRun_adaptiveSeq H G hG hDom hLip hx0
  refine ⟨adaptiveSeq H G hG hDom hLip x0, rfl, hrun, ?_⟩
  rcases hrun.dichotomy with ⟨k, hk, hconst⟩ | hneg
  · exact Or.inl ⟨k, (gapFun_eq_zero_iff_isParetoCritical hH hG hDom
      (hrun.mem_vecEffDom k)).1 hk, hconst⟩
  · exact Or.inr hneg

/-- A sequence `x : ℕ → E` is a diminishing conditional-gradient run if `x 0 ∈ dom(G)` and at each
step `k`, if `θ(x^k) = 0` the iteration terminates (`x^{k+1} = x^k`), while otherwise
`x^{k+1} = x^k + (2 / (k + 2)) d(x^k)`. -/
def IsDiminishingRun (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : ℕ → E) : Prop :=
  x 0 ∈ vecEffDom G ∧ ∀ k : ℕ,
    x (k + 1) =
      if gapFun H G (x k) = 0 then x k
      else x k + diminishingStep k • gapDir H hG hDom (x k)

/-- Definitional formula for `IsDiminishingRun`. -/
theorem isDiminishingRun_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x : ℕ → E) :
    IsDiminishingRun H G hG hDom x =
      (x 0 ∈ vecEffDom G ∧ ∀ k : ℕ,
        x (k + 1) =
          if gapFun H G (x k) = 0 then x k
          else x k + diminishingStep k • gapDir H hG hDom (x k)) := rfl

/-- Logical characterization of `IsDiminishingRun`. -/
@[simp, grind =]
theorem isDiminishingRun_iff {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {x : ℕ → E} :
    IsDiminishingRun H G hG hDom x ↔
      x 0 ∈ vecEffDom G ∧ ∀ k : ℕ,
        x (k + 1) =
          if gapFun H G (x k) = 0 then x k
          else x k + diminishingStep k • gapDir H hG hDom (x k) := Iff.rfl

/-- Every iterate of a diminishing run remains in `vecEffDom G`. -/
theorem IsDiminishingRun.mem_vecEffDom {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {x : ℕ → E}
    (hx : IsDiminishingRun H G hG hDom x) (k : ℕ) : x k ∈ vecEffDom G := by
  induction k with
  | zero => exact hx.1
  | succ k ih =>
    rw [hx.2 k]; split_ifs
    · exact ih
    · exact convex_comb_mem_vecEffDom hG hDom ih
        (diminishingStep_nonneg k) (diminishingStep_le_one k)

/-- Along a diminishing run, `gapFun H G (x k) ≤ 0` for all `k`. -/
theorem IsDiminishingRun.gapFun_nonpos {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {x : ℕ → E}
    (hx : IsDiminishingRun H G hG hDom x) (k : ℕ) : gapFun H G (x k) ≤ 0 :=
  Papers.arxiv_2302_12912.gapFun_nonpos hG hDom (hx.mem_vecEffDom k)

/-- Once a diminishing run hits `gapFun H G (x k) = 0`, all subsequent iterates remain equal to
`x k`. -/
theorem IsDiminishingRun.eq_of_gapFun_eq_zero {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {x : ℕ → E}
    (hx : IsDiminishingRun H G hG hDom x) {k : ℕ} (hk : gapFun H G (x k) = 0) :
    ∀ n : ℕ, k ≤ n → x n = x k := fun n hkn ↦ by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [hx.2 m, ih, ite_eq_left hk]

/-- Dichotomy for a diminishing run: either it terminates at a step `k` with `gapFun H G (x k) = 0`
(remaining constant thereafter), or `gapFun H G (x k) < 0` for all `k`. -/
theorem IsDiminishingRun.dichotomy {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G} {x : ℕ → E}
    (hx : IsDiminishingRun H G hG hDom x) :
    (∃ k : ℕ, gapFun H G (x k) = 0 ∧ ∀ n : ℕ, k ≤ n → x n = x k) ∨
      (∀ k : ℕ, gapFun H G (x k) < 0) := by
  by_cases h : ∃ k : ℕ, gapFun H G (x k) = 0
  · obtain ⟨k, hk⟩ := h; exact Or.inl ⟨k, hk, hx.eq_of_gapFun_eq_zero hk⟩
  · push Not at h; exact Or.inr fun k ↦ lt_of_le_of_ne (hx.gapFun_nonpos k) (h k)

/-- Concrete recursive construction of the diminishing conditional-gradient sequence from `x₀`. -/
def diminishingSeq (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
    let xk := diminishingSeq H G hG hDom x0 k
    if gapFun H G xk = 0 then xk
    else xk + diminishingStep k • gapDir H hG hDom xk

/-- Initial term of `diminishingSeq` is `x0`. -/
@[simp, grind =]
theorem diminishingSeq_zero (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) (x0 : E) :
    diminishingSeq H G hG hDom x0 0 = x0 := rfl

/-- `diminishingSeq` satisfies `IsDiminishingRun` whenever `x0 ∈ vecEffDom G`. -/
theorem isDiminishingRun_diminishingSeq (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G) {x0 : E}
    (hx0 : x0 ∈ vecEffDom G) :
    IsDiminishingRun H G hG hDom (diminishingSeq H G hG hDom x0) := ⟨hx0, fun _ ↦ rfl⟩

/-- Unconditional existence of a diminishing conditional-gradient trajectory starting from any
`x₀ ∈ dom(G)`, either terminating at a Pareto critical point or having `θ(x^k) < 0` for all `k`. -/
theorem exists_diminishingRun (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {x0 : E} (hx0 : x0 ∈ vecEffDom G) :
    ∃ x : ℕ → E, x 0 = x0 ∧ IsDiminishingRun H G hG hDom x ∧
      ((∃ k : ℕ, IsParetoCritical (erealCompositeObjVec H G) (x k) ∧
          ∀ n : ℕ, k ≤ n → x n = x k) ∨
        (∀ k : ℕ, gapFun H G (x k) < 0)) := by
  have hrun := isDiminishingRun_diminishingSeq H G hG hDom hx0
  refine ⟨diminishingSeq H G hG hDom x0, rfl, hrun, ?_⟩
  rcases hrun.dichotomy with ⟨k, hk, hconst⟩ | hneg
  · exact Or.inl ⟨k, (gapFun_eq_zero_iff_isParetoCritical hH hG hDom
      (hrun.mem_vecEffDom k)).1 hk, hconst⟩
  · exact Or.inr hneg

end Trajectories

/-! ### Sufficient descent under adaptive step sizes (**Lemma 14**) -/

section AdaptiveDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

/-- **Lemma 14** in real representative form:
`f_j(x^{k+1}) - f_j(x^k) ≤ -(1/2) min(|θ(x^k)|, θ(x^k)^2 / (L Ω^2))` for all `k` and `j`. -/
theorem compositeObjVec_adaptive_descent {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {Ω : ℝ} (hΩ : DiamBound G Ω)
    {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x) (k : ℕ) (j : Fin m) :
    compositeObjVec H G (x (k + 1)) j - compositeObjVec H G (x k) j ≤
      -(1 / 2 : ℝ) * min |gapFun H G (x k)|
        (gapFun H G (x k) ^ 2 / (maxLipGrad hLip * Ω ^ 2)) := by
  have hxk := hx.mem_vecEffDom k
  have hL := maxLipGrad_pos hLip
  have hΩpos := hΩ.pos
  rw [hx.2 k]; split_ifs with hθ0
  · simp [hθ0]
  · have hθ_lt : gapFun H G (x k) < 0 := lt_of_le_of_ne (hx.gapFun_nonpos k) hθ0
    set L := maxLipGrad hLip; set θ := gapFun H G (x k); set d := gapDir H hG hDom (x k)
    set lam := adaptiveStep H G hG hDom L (x k)
    have hstep := compositeObjVec_step_le hG hDom hLip hxk
      (adaptiveStep_nonneg H G hG hDom L (x k)) (adaptiveStep_le_one H G hG hDom L (x k)) j
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (gapDir_ne_zero_of_gapFun_lt_zero hG hDom hθ_lt)
    have hlam_eq : lam = min 1 (|θ| / (L * ‖d‖ ^ 2)) := adaptiveStep_eq_min hG hDom hL hθ_lt
    have hdesc_d : lam * θ + (L / 2) * ‖d‖ ^ 2 * lam ^ 2 ≤
        -(1 / 2 : ℝ) * min |θ| (θ ^ 2 / (L * ‖d‖ ^ 2)) := by
      by_cases hratio : |θ| / (L * ‖d‖ ^ 2) ≤ 1
      · have hlam_val : lam = -θ / (L * ‖d‖ ^ 2) := by
          rw [hlam_eq, min_eq_right hratio, abs_of_neg hθ_lt]
        rw [show lam * θ + (L / 2) * ‖d‖ ^ 2 * lam ^ 2 = -(1 / 2 : ℝ) * (θ ^ 2 / (L * ‖d‖ ^ 2)) by
          rw [hlam_val]; field_simp [hL.ne', hd_pos.ne']; ring]
        exact mul_le_mul_of_nonpos_left (min_le_right _ _) (by norm_num)
      · have hgt : 1 < |θ| / (L * ‖d‖ ^ 2) := not_le.1 hratio
        have hbound : L * ‖d‖ ^ 2 < |θ| := by
          simpa using (lt_div_iff₀ (show 0 < L * ‖d‖ ^ 2 by positivity)).1 hgt
        rw [abs_of_neg hθ_lt] at hbound
        have hcalc : lam * θ + (L / 2) * ‖d‖ ^ 2 * lam ^ 2 ≤ -(1 / 2 : ℝ) * |θ| := by
          rw [hlam_eq.trans (min_eq_left hgt.le), abs_of_neg hθ_lt]; linarith
        exact hcalc.trans (mul_le_mul_of_nonpos_left (min_le_left _ _) (by norm_num))
    have hd_le_Ω : ‖d‖ ≤ Ω := by
      have hdist := hΩ.dist_le hDom.compact (gapMinimizer_mem (H := H) hG hDom (x k)) hxk
      rwa [dist_eq_norm, ← gapDir_def] at hdist
    have hfrac_le : θ ^ 2 / (L * Ω ^ 2) ≤ θ ^ 2 / (L * ‖d‖ ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg θ) (by positivity) (by gcongr)
    linarith [mul_le_mul_of_nonpos_left (min_le_min (le_rfl (a := |θ|)) hfrac_le)
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)]

/-- **Lemma 14** in extended-real orthant form:
`F(x^{k+1}) - F(x^k) ⪯ -(1/2) min(|θ(x^k)|, θ(x^k)^2 / (L Ω^2)) e`. -/
theorem erealCompositeObjVec_adaptive_descent {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {Ω : ℝ} (hΩ : DiamBound G Ω)
    {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x) (k : ℕ) :
    erealOrthantLe
      (fun j ↦ erealCompositeObjVec H G (x (k + 1)) j - erealCompositeObjVec H G (x k) j)
      (fun j ↦ (((-(1 / 2 : ℝ) * min |gapFun H G (x k)|
        (gapFun H G (x k) ^ 2 / (maxLipGrad hLip * Ω ^ 2))) * onesVec m j : ℝ) : EReal)) :=
  fun j ↦ by
  dsimp only
  rw [erealCompositeObjVec_eq_coe (H := H) hG.ne_bot (hx.mem_vecEffDom (k + 1)) j,
    erealCompositeObjVec_eq_coe (H := H) hG.ne_bot (hx.mem_vecEffDom k) j,
    ← EReal.coe_sub, EReal.coe_le_coe_iff, onesVec_apply, mul_one]
  exact compositeObjVec_adaptive_descent hΩ hx k j

/-- Along an adaptive run, `f_j(x^{k+1}) ≤ f_j(x^k)` for all `k` and `j`. -/
theorem compositeObjVec_adaptive_step_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x)
    (k : ℕ) (j : Fin m) :
    compositeObjVec H G (x (k + 1)) j ≤ compositeObjVec H G (x k) j := by
  let Ω : ℝ := Metric.diam (vecEffDom G) + 1
  have hΩ : DiamBound G Ω := ⟨by positivity [Metric.diam_nonneg (s := vecEffDom G)], by linarith⟩
  have hL := maxLipGrad_pos hLip
  have hmin_nn : 0 ≤ min |gapFun H G (x k)|
      (gapFun H G (x k) ^ 2 / (maxLipGrad hLip * Ω ^ 2)) :=
    le_min (abs_nonneg _) (div_nonneg (sq_nonneg _) (by positivity [hΩ.pos]))
  linarith [compositeObjVec_adaptive_descent hΩ hx k j]

/-- Coordinatewise monotonicity (nonincreasingness) of `compositeObjVec H G (x k) j` along any
adaptive run. -/
theorem antitone_compositeObjVec_of_isAdaptiveRun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x)
    (j : Fin m) : Antitone (fun k ↦ compositeObjVec H G (x k) j) :=
  antitone_nat_of_succ_le fun k ↦ compositeObjVec_adaptive_step_le hx k j

/-- Extended-real coordinatewise monotonicity of `erealCompositeObjVec H G (x k) j` along any
adaptive run. -/
theorem antitone_erealCompositeObjVec_of_isAdaptiveRun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {hLip : HasLipschitzGradPart H} {x : ℕ → E} (hx : IsAdaptiveRun H G hG hDom hLip x)
    (j : Fin m) : Antitone (fun k ↦ erealCompositeObjVec H G (x k) j) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [erealCompositeObjVec_eq_coe (H := H) hG.ne_bot (hx.mem_vecEffDom (k + 1)) j,
      erealCompositeObjVec_eq_coe (H := H) hG.ne_bot (hx.mem_vecEffDom k) j,
      EReal.coe_le_coe_iff]
    exact compositeObjVec_adaptive_step_le hx k j

end AdaptiveDescent

end Papers.arxiv_2302_12912
