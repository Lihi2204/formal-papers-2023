module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.Defs
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stationarity, Prox-Regularity, and Proximal Lower Bounds

Formalizes Sections 2.2 and 3.1 (together with Lemma 3.2 of Section 3.2) of Wu–Pan–Yang
(`arXiv:2312.15718v1`), under standard Lean axioms:

- `Papers.arxiv_2312_15718.IsProxBounded`, `regFun_isProxBounded`, `regFun_lowerSemicontinuous`,
  and `boxSet_nonempty_of_zero_mem`.
- `Papers.arxiv_2312_15718.isStationary_of_isLStationary`,
  `Papers.arxiv_2312_15718.isLStationary_of_isStationary`,
  `Papers.arxiv_2312_15718.isLStationary_iff_isStationary_of_proxRegular` (Proposition 2.1).
- `Papers.arxiv_2312_15718.mem_innerLimitingNormalCone_PiMap_iff`,
  `Papers.arxiv_2312_15718.innerLimitingSubdiff_regFun_eq_normalCone`,
  `Papers.arxiv_2312_15718.innerLimitingSubdiff_objFun_eq`,
  `Papers.arxiv_2312_15718.isStationary_of_subproblem_stationary` (Lemma 2.1).
- `Papers.arxiv_2312_15718.cq_counterexample_fused_l0` (counterexample to CQ
  `\eqref{constraint-qualification}`, `main.tex:263`).
- `Papers.arxiv_2312_15718.regFun_isProxRegularAt`,
  `Papers.arxiv_2312_15718.isStationary_objFun_iff_isLStationary` (Lemma 3.1).
- `Papers.arxiv_2312_15718.exists_lower_bound_proxMap`,
  `Papers.arxiv_2312_15718.exists_lower_bound_proxMap_coord`,
  `Papers.arxiv_2312_15718.exists_lower_bound_proxMap_split` (Lemma 3.2).

## Source correspondence

Formalizes Definition 1.23 (Rockafellar–Wets), Proposition `\ref{prop-opt}` (Prop 2.1), Lemma
`\ref{subdiff-hpconvex}` (Lemma 2.1), the CQ counterexample `\eqref{constraint-qualification}`,
Lemma `\ref{lemma-pregular}` (Lemma 3.1), and Lemma `\ref{lemma-lb}` (Lemma 3.2) from
`main.tex` (L197–360).

## Formalization Notes

In `main.tex:275`, the proof of Lemma `\ref{lemma-pregular}` picks
`\varepsilon \in (0, \min\{\lambda, \|\bar{v}\|, \lambda / (5 \|\bar{v}\|)\})`, which is
degenerate when `\bar{v} = 0`; the lemma statement holds unconditionally and is proved here using
`\|\bar{v}\| + 1` in place of `\|\bar{v}\|`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2312_15718

/-! ### Prox-Boundedness, Lower Semicontinuity, and Basic Helpers -/

section ProxBoundedHelpers

/-- A function `φ : H → EReal` is *prox-bounded* (Rockafellar–Wets Definition 1.23) if there
exists `τ > 0` and `x ∈ H` such that its Moreau–Yosida envelope `TauCeti.moreauYosida φ τ x`
is greater than `⊥`. -/
def IsProxBounded {H : Type*} [PseudoEMetricSpace H] (φ : H → EReal) : Prop :=
  ∃ (τ : ℝ≥0) (x : H), 0 < τ ∧ TauCeti.moreauYosida φ τ x ≠ ⊥

/-- Definitional unfolding of `IsProxBounded`. -/
theorem isProxBounded_def {H : Type*} [PseudoEMetricSpace H] (φ : H → EReal) :
    IsProxBounded φ =
      (∃ (τ : ℝ≥0) (x : H), 0 < τ ∧ TauCeti.moreauYosida φ τ x ≠ ⊥) := by rfl

/-- Characterization of `IsProxBounded`. -/
@[simp]
theorem isProxBounded_iff {H : Type*} [PseudoEMetricSpace H] {φ : H → EReal} :
    IsProxBounded φ ↔
      ∃ (τ : ℝ≥0) (x : H), 0 < τ ∧ TauCeti.moreauYosida φ τ x ≠ ⊥ := by
  rw [isProxBounded_def]

/-- Under `l ≤ 0 ≤ u`, the origin belongs to `boxSet l u`. -/
theorem boxSet_nonempty_of_zero_mem {n : ℕ} {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ boxSet l u :=
  mem_boxSet_iff.mpr fun i ↦ ⟨hl i, hu i⟩

/-- When `boxSet l u` is nonempty, `regFun B lam1 lam2 l u` is proper. -/
theorem regFun_proper {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ)
    {l u : EuclideanSpace ℝ (Fin n)} (hne : (boxSet l u).Nonempty) :
    (∀ y, regFun B lam1 lam2 l u y ≠ ⊥) ∧ (∃ y, regFun B lam1 lam2 l u y ≠ ⊤) :=
  let ⟨y, hy⟩ := hne
  ⟨regFun_ne_bot B lam1 lam2 l u, y, by rw [regFun_of_mem B lam1 lam2 hy]; exact EReal.coe_ne_top _⟩

/-- For `0 ≤ lam1` and `0 ≤ lam2`, `regFun` is everywhere nonnegative. -/
theorem regFun_nonneg {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (l u x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ regFun B lam1 lam2 l u x := by
  rw [regFun_def]
  exact add_nonneg (EReal.coe_nonneg.mpr (by positivity))
    (VariationalAnalysis.charIndicator_nonneg _ _)

/-- For `0 ≤ lam1` and `0 ≤ lam2`, `regFun B lam1 lam2 l u` is prox-bounded. -/
theorem regFun_isProxBounded {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (l u : EuclideanSpace ℝ (Fin n)) :
    IsProxBounded (regFun B lam1 lam2 l u) := by
  refine ⟨1, 0, zero_lt_one, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ?_)⟩
  rw [TauCeti.le_moreauYosida_iff]
  exact fun y _ ↦ add_nonneg (regFun_nonneg B h1 h2 l u y) (EReal.coe_ennreal_nonneg _)

private theorem l0Norm_le_of_supp_subset {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (h : suppFinset x ⊆ suppFinset y) :
    (EuclideanSpace.l0Norm x : ℝ) ≤ (EuclideanSpace.l0Norm y : ℝ) := by
  exact_mod_cast (by rw [← card_suppFinset, ← card_suppFinset]; exact Finset.card_le_card h)

private theorem eventually_norm_mul_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    (v x₀ : H) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y in 𝓝 x₀, ‖v‖ * ‖y - x₀‖ ≤ c :=
  Filter.eventually_of_mem
    (Metric.ball_mem_nhds x₀ (div_pos hc (by positivity : 0 < ‖v‖ + 1))) fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc ‖v‖ * ‖y - x₀‖ ≤ (‖v‖ + 1) * (c / (‖v‖ + 1)) :=
          mul_le_mul (by linarith) hy.le (norm_nonneg _) (by positivity)
      _ = c := by field_simp [show ‖v‖ + 1 ≠ 0 by positivity]

private theorem eventually_suppFinset_subset_self {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ∀ᶠ y in 𝓝 z, suppFinset z ⊆ suppFinset y := by
  have hcoord : ∀ i : Fin m, ∀ᶠ y in 𝓝 z, z i ≠ 0 → y i ≠ 0 := fun i ↦
    if hzi : z i = 0 then Eventually.of_forall fun _ h ↦ False.elim (h hzi)
    else ((EuclideanSpace.proj i).continuous.continuousAt.eventually_ne hzi).mono fun _ h _ ↦ h
  exact (Filter.eventually_all.mpr hcoord).mono fun y hy i hi ↦
    mem_suppFinset_iff.mpr (hy i (mem_suppFinset_iff.mp hi))

private theorem eventually_suppFinset_subset {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ y in 𝓝 z,
      suppFinset z ⊆ suppFinset y ∧
        suppFinset (matMulLin B z) ⊆ suppFinset (matMulLin B y) :=
  (eventually_suppFinset_subset_self z).and
    ((matMulLin B).continuous.continuousAt.eventually
      (eventually_suppFinset_subset_self (matMulLin B z)))

/-- For `0 ≤ lam1` and `0 ≤ lam2`, `regFun B lam1 lam2 l u` is lower semicontinuous. -/
theorem regFun_lowerSemicontinuous {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (l u : EuclideanSpace ℝ (Fin n)) :
    LowerSemicontinuous (regFun B lam1 lam2 l u) := by
  intro x a ha
  by_cases hx : x ∈ boxSet l u
  · refine (eventually_suppFinset_subset B x).mono fun y ⟨hy1, hy2⟩ ↦ ?_
    have hc1 := l0Norm_le_of_supp_subset hy1
    have hc2 := l0Norm_le_of_supp_subset hy2
    rw [regFun_of_mem B lam1 lam2 hx] at ha
    refine lt_of_lt_of_le ha ?_
    rw [regFun_def]
    exact (EReal.coe_le_coe_iff.mpr (by nlinarith)).trans
      (le_add_of_nonneg_right (VariationalAnalysis.charIndicator_nonneg _ _))
  · exact Filter.eventually_of_mem ((isClosed_boxSet l u).isOpen_compl.mem_nhds hx) fun y hy ↦ by
      dsimp only
      rw [regFun_of_notMem B lam1 lam2 hx] at ha
      rwa [regFun_of_notMem B lam1 lam2 hy]

end ProxBoundedHelpers

/-! ### Proposition 2.1: Stationarity vs L-Stationarity -/

section Proposition21

private theorem prox_penalty_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} (hμ : 0 < μ) (xBar g y : H) :
    ‖y - (xBar - μ⁻¹ • g)‖ ^ 2 / (2 * μ⁻¹) - ‖μ⁻¹ • g‖ ^ 2 / (2 * μ⁻¹) =
      (μ / 2) * ‖y - xBar‖ ^ 2 + ⟪g, y - xBar⟫_ℝ := by
  have hsub : y - (xBar - μ⁻¹ • g) = (y - xBar) + μ⁻¹ • g := by abel
  rw [hsub, norm_add_sq_real, show ⟪y - xBar, μ⁻¹ • g⟫_ℝ = μ⁻¹ * ⟪g, y - xBar⟫_ℝ by
    rw [inner_smul_right, real_inner_comm]]
  field_simp [hμ.ne']
  ring

private theorem fderiv_eq_innerSL_gradMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ψ : H → ℝ} {xBar : H}
    (hψ : ContDiffAt ℝ 1 ψ xBar) :
    fderiv ℝ ψ xBar = innerSL ℝ (gradMap ψ xBar) :=
  (hasFDerivAt_gradMap (hψ.differentiableAt one_ne_zero)).fderiv

private theorem neg_gradMap_mem_innerLimitingSubdiff_of_stationary {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ψ : H → ℝ} {φ : H → EReal} {xBar : H} (hψ : ContDiffAt ℝ 1 ψ xBar)
    (hstat : IsStationary (fun y ↦ (ψ y : EReal) + φ y) xBar) :
    -gradMap ψ xBar ∈ VariationalAnalysis.innerLimitingSubdiff φ xBar := by
  rwa [isStationary_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    show (fun y ↦ (ψ y : EReal) + φ y) = fun y ↦ φ y + (ψ y : EReal) from
      funext fun y ↦ add_comm _ _,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hψ,
    fderiv_eq_innerSL_gradMap hψ, map_zero, zero_sub, ← map_neg] at hstat

/-- **Proposition 2.1 (forward direction)**: every `L`-stationary point of `(ψ : EReal) + φ`
with `φ` proper and `ψ` of class `C¹` at `xBar` is a limiting stationary point. -/
theorem isStationary_of_isLStationary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ψ : H → ℝ} {φ : H → EReal} {xBar : H}
    (hbot : ∀ y, φ y ≠ ⊥) (htop : ∃ y, φ y ≠ ⊤) (hψ : ContDiffAt ℝ 1 ψ xBar)
    (hL : IsLStationary ψ φ xBar) :
    IsStationary (fun y ↦ (ψ y : EReal) + φ y) xBar := by
  obtain ⟨μ, hμ, hxBar⟩ := isLStationary_iff.mp hL
  rw [mem_proxMap_iff (inv_pos.mpr hμ)] at hxBar
  set g : H := gradMap ψ xBar
  have hx_top : φ xBar ≠ ⊤ := by
    obtain ⟨y₀, hy₀⟩ := htop
    intro htop_x
    have hle := hxBar y₀
    rw [htop_x, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
    exact (EReal.add_lt_top hy₀ (EReal.coe_ne_top _)).ne hle
  have hfrechet : -g ∈ VariationalAnalysis.innerFrechetSubdiff φ xBar := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨hbot xBar, hx_top, fun ε hε ↦ ⟨2 * ε / μ, by positivity, fun y hy ↦ ?_⟩⟩
    by_cases hy_top : φ y = ⊤
    · rw [hy_top]; exact le_top
    · have hle := hxBar y
      have hx_eq : φ xBar = ((φ xBar).toReal : EReal) := (EReal.coe_toReal hx_top (hbot xBar)).symm
      have hy_eq : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal hy_top (hbot y)).symm
      rw [hx_eq, hy_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        show xBar - (xBar - μ⁻¹ • g) = μ⁻¹ • g by abel] at hle
      have hdiff := prox_penalty_diff hμ xBar g y
      have hμnorm : (μ / 2) * ‖y - xBar‖ ≤ ε :=
        (mul_le_mul_of_nonneg_left hy.le (by positivity)).trans_eq (by field_simp [hμ.ne'])
      have hsq : (μ / 2) * ‖y - xBar‖ ^ 2 ≤ ε * ‖y - xBar‖ := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hμnorm (norm_nonneg _)
      rw [hy_eq, EReal.coe_le_coe_iff, inner_neg_left]; linarith
  have hlim := VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff φ xBar hfrechet
  rw [isStationary_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    show (fun y ↦ (ψ y : EReal) + φ y) = fun y ↦ φ y + (ψ y : EReal) from
      funext fun y ↦ add_comm _ _,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hψ,
    fderiv_eq_innerSL_gradMap hψ, map_zero, zero_sub, ← map_neg]
  exact hlim

/-- **Proposition 2.1 (converse direction)**: if `xBar` is a limiting stationary point of
`(ψ : EReal) + φ`, `φ` is proper and prox-bounded, and `φ` is prox-regular at `xBar` for
`-∇ψ(xBar)`, then `xBar` is `L`-stationary. -/
theorem isLStationary_of_isStationary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ψ : H → ℝ} {φ : H → EReal} {xBar : H}
    (hbot : ∀ y, φ y ≠ ⊥) (_htop : ∃ y, φ y ≠ ⊤) (hψ : ContDiffAt ℝ 1 ψ xBar)
    (hstat : IsStationary (fun y ↦ (ψ y : EReal) + φ y) xBar)
    (hprox : VariationalAnalysis.IsProxRegularAtFor φ xBar (-gradMap ψ xBar))
    (hpb : IsProxBounded φ) :
    IsLStationary ψ φ xBar := by
  set g : H := gradMap ψ xBar
  have hmem_lim := neg_gradMap_mem_innerLimitingSubdiff_of_stationary hψ hstat
  obtain ⟨hlsc, _, ε, hε, r, hr, hquad⟩ := VariationalAnalysis.isProxRegularAtFor_iff.mp hprox
  obtain ⟨τ, x₀, hτ, hmy_ne_bot⟩ := isProxBounded_iff.mp hpb
  have hmy_ne_top : TauCeti.moreauYosida φ τ x₀ ≠ ⊤ := by
    have hlt : φ xBar + (edist x₀ xBar ^ 2 / (2 * τ) : ℝ≥0∞) < ⊤ :=
      EReal.add_lt_top hlsc.ne_top (EReal.coe_ennreal_eq_top_iff.not.mpr
        (ENNReal.div_ne_top (by finiteness) (by simp [hτ.ne'])))
    exact ne_top_of_le_ne_top hlt.ne (TauCeti.moreauYosida_le φ τ (edist_ne_top _ _))
  set a : ℝ := (φ xBar).toReal
  set m : ℝ := (TauCeti.moreauYosida φ τ x₀).toReal
  have hglobal : ∀ y : H, (m : EReal) ≤
      φ y + ((‖y - x₀‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := fun y ↦ by
    have hle := (EReal.coe_toReal hmy_ne_top hmy_ne_bot).le.trans
      (TauCeti.moreauYosida_le φ τ (x := x₀) (y := y) (edist_ne_top _ _))
    rwa [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_comm, dist_eq_norm] at hle
  set C₀ : ℝ := max 0 (a - m + (1 / (τ : ℝ)) * ‖xBar - x₀‖ ^ 2)
  set μ : ℝ := max (r + 1) (2 * (1 / (τ : ℝ) + ‖g‖ / ε + C₀ / ε ^ 2))
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_le_μ : r ≤ μ := le_trans (by linarith) (le_max_left _ _)
  have hμ_bound : 1 / (τ : ℝ) + ‖g‖ / ε + C₀ / ε ^ 2 ≤ μ / 2 := by
    linarith [le_max_right (r + 1) (2 * (1 / (τ : ℝ) + ‖g‖ / ε + C₀ / ε ^ 2))]
  rw [isLStationary_iff]
  refine ⟨μ, hμ_pos, (mem_proxMap_iff (inv_pos.mpr hμ_pos)).mpr fun y ↦ ?_⟩
  by_cases hy_top : φ y = ⊤
  · rw [hy_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have hx_eq : φ xBar = (a : EReal) := (EReal.coe_toReal hlsc.ne_top hlsc.ne_bot).symm
    have hy_eq : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal hy_top (hbot y)).symm
    rw [hx_eq, hy_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      show xBar - (xBar - μ⁻¹ • g) = μ⁻¹ • g by abel]
    have hdiff := prox_penalty_diff hμ_pos xBar g y
    suffices hgoal : a + ⟪-g, y - xBar⟫_ℝ - (μ / 2) * ‖y - xBar‖ ^ 2 ≤ (φ y).toReal by
      rw [inner_neg_left] at hgoal; linarith
    by_cases hy_ball : y ∈ Metric.closedBall xBar ε
    · have hq := hquad xBar (Metric.mem_closedBall_self hε.le) y hy_ball
        (by rw [hx_eq, EReal.coe_le_coe_iff]; linarith) (-g)
        ⟨hmem_lim, Metric.mem_closedBall_self hε.le⟩
      rw [hy_eq, EReal.coe_le_coe_iff] at hq
      nlinarith [sq_nonneg ‖y - xBar‖]
    · have hd_gt : ε < ‖y - xBar‖ := by
        rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hy_ball
      have hgy := hglobal y
      rw [hy_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hgy
      have htri : ‖y - x₀‖ ^ 2 ≤ 2 * ‖y - xBar‖ ^ 2 + 2 * ‖xBar - x₀‖ ^ 2 := by
        have h1 : ‖y - x₀‖ ≤ ‖y - xBar‖ + ‖xBar - x₀‖ := by
          simpa [dist_eq_norm] using dist_triangle y xBar x₀
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖y - xBar‖ - ‖xBar - x₀‖)]
      have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
      have hpen : ‖y - x₀‖ ^ 2 / (2 * (τ : ℝ)) ≤
          (1 / (τ : ℝ)) * ‖y - xBar‖ ^ 2 + (1 / (τ : ℝ)) * ‖xBar - x₀‖ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        calc ‖y - x₀‖ ^ 2 ≤ 2 * ‖y - xBar‖ ^ 2 + 2 * ‖xBar - x₀‖ ^ 2 := htri
          _ = ((1 / (τ : ℝ)) * ‖y - xBar‖ ^ 2 + (1 / (τ : ℝ)) * ‖xBar - x₀‖ ^ 2) *
              (2 * (τ : ℝ)) := by field_simp [hτ_pos.ne']
      have hcs : ⟪-g, y - xBar⟫_ℝ ≤ ‖g‖ * ‖y - xBar‖ := by
        rw [← norm_neg g]; exact real_inner_le_norm (-g) (y - xBar)
      have hC0_sq : C₀ ≤ (C₀ / ε ^ 2) * ‖y - xBar‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hε)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hd_gt.le 2) (le_max_left _ _)
      have hg_sq : ‖g‖ * ‖y - xBar‖ ≤ (‖g‖ / ε) * ‖y - xBar‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        calc ‖g‖ * ‖y - xBar‖ * ε ≤ ‖g‖ * ‖y - xBar‖ * ‖y - xBar‖ :=
              mul_le_mul_of_nonneg_left hd_gt.le (by positivity)
          _ = ‖g‖ * ‖y - xBar‖ ^ 2 := by ring
      have hquad_rhs := mul_le_mul_of_nonneg_right hμ_bound (sq_nonneg ‖y - xBar‖)
      linarith [le_max_right (0 : ℝ) (a - m + (1 / (τ : ℝ)) * ‖xBar - x₀‖ ^ 2)]

/-- **Proposition 2.1 (equivalence)**: under prox-regularity of `φ` at `xBar` for `-∇ψ(xBar)`
and prox-boundedness of `φ`, limiting stationarity and `L`-stationarity coincide. -/
theorem isLStationary_iff_isStationary_of_proxRegular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ψ : H → ℝ} {φ : H → EReal} {xBar : H}
    (hbot : ∀ y, φ y ≠ ⊥) (htop : ∃ y, φ y ≠ ⊤) (hψ : ContDiffAt ℝ 1 ψ xBar)
    (hprox : VariationalAnalysis.IsProxRegularAtFor φ xBar (-gradMap ψ xBar))
    (hpb : IsProxBounded φ) :
    IsLStationary ψ φ xBar ↔ IsStationary (fun y ↦ (ψ y : EReal) + φ y) xBar :=
  ⟨isStationary_of_isLStationary hbot htop hψ,
    fun hstat ↦ isLStationary_of_isStationary hbot htop hψ hstat hprox hpb⟩

end Proposition21

/-! ### Lemma 2.1: Subdifferential and Normal Cone Identification -/

section Lemma21

/-- Because `PiMap B l u z` is closed and convex, its primal limiting normal cone at any `x`
coincides with `Optimization.normalCone (PiMap B l u z) x`. -/
theorem mem_innerLimitingNormalCone_PiMap_iff {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u z x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerLimitingNormalCone (PiMap B l u z) x ↔
      v ∈ Optimization.normalCone (PiMap B l u z) x := by
  by_cases hx : x ∈ PiMap B l u z
  · rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex (convex_PiMap B l u z)
        hx,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (convex_PiMap B l u z) hx,
      Optimization.mem_normalCone_iff]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  · rw [Optimization.normalCone_of_notMem hx]
    refine ⟨fun h ↦ False.elim (hx ?_), fun h ↦ False.elim (Set.notMem_empty v h)⟩
    exact VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone
      (isClosed_PiMap B l u z) ⟨innerSL ℝ v, h⟩

/-- Explicit inner-product characterization of `innerLimitingNormalCone (PiMap B l u z) x`. -/
theorem mem_innerLimitingNormalCone_PiMap_iff_forall {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u z x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerLimitingNormalCone (PiMap B l u z) x ↔
      x ∈ PiMap B l u z ∧ ∀ y ∈ PiMap B l u z, ⟪v, y - x⟫_ℝ ≤ 0 := by
  rw [mem_innerLimitingNormalCone_PiMap_iff, Optimization.mem_normalCone_iff]

/-- Set equality between `innerLimitingNormalCone (PiMap B l u z) x` and
`Optimization.normalCone (PiMap B l u z) x`. -/
theorem innerLimitingNormalCone_PiMap_eq {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u z x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerLimitingNormalCone (PiMap B l u z) x =
      Optimization.normalCone (PiMap B l u z) x := by
  ext v; exact mem_innerLimitingNormalCone_PiMap_iff B l u z x v

private theorem regFun_toReal_of_mem {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (lam1 lam2 : ℝ) {l u x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxSet l u) :
    (regFun B lam1 lam2 l u x).toReal =
      lam1 * (EuclideanSpace.l0Norm (matMulLin B x) : ℝ) +
        lam2 * (EuclideanSpace.l0Norm x : ℝ) := by
  rw [regFun_of_mem B lam1 lam2 hx, EReal.toReal_coe]

private theorem regFun_add_min_le_of_ssubset {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxSet l u) (hy : y ∈ boxSet l u)
    (h1 : suppFinset x ⊆ suppFinset y)
    (h2 : suppFinset (matMulLin B x) ⊆ suppFinset (matMulLin B y))
    (hne : ¬ (suppFinset y = suppFinset x ∧
      suppFinset (matMulLin B y) = suppFinset (matMulLin B x))) :
    (regFun B lam1 lam2 l u x).toReal + min lam1 lam2 ≤ (regFun B lam1 lam2 l u y).toReal := by
  rw [regFun_toReal_of_mem B lam1 lam2 hx, regFun_toReal_of_mem B lam1 lam2 hy]
  have hc1_real := l0Norm_le_of_supp_subset h1
  have hc2_real := l0Norm_le_of_supp_subset h2
  by_cases he1 : suppFinset y = suppFinset x
  · have hlt2 : (EuclideanSpace.l0Norm (matMulLin B x) : ℝ) + 1 ≤
        (EuclideanSpace.l0Norm (matMulLin B y) : ℝ) := by
      exact_mod_cast (by
        rw [← card_suppFinset, ← card_suppFinset]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨h2, fun h ↦ hne ⟨he1, h.symm⟩⟩))
    nlinarith [min_le_left lam1 lam2]
  · have hlt1 : (EuclideanSpace.l0Norm x : ℝ) + 1 ≤ (EuclideanSpace.l0Norm y : ℝ) := by
      exact_mod_cast (by
        rw [← card_suppFinset, ← card_suppFinset]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun h ↦ he1 h.symm⟩))
    nlinarith [min_le_right lam1 lam2]

private theorem optNormalCone_PiMap_subset_innerFrechetSubdiff_regFun {p n : ℕ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ boxSet l u) :
    Optimization.normalCone (PiMap B l u z) z ⊆
      VariationalAnalysis.innerFrechetSubdiff (regFun B lam1 lam2 l u) z := by
  intro v hv
  rw [Optimization.mem_normalCone_iff] at hv
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨regFun_ne_bot B lam1 lam2 l u z,
    by rw [regFun_of_mem B lam1 lam2 hz]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hU⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_suppFinset_subset B z).and
      (eventually_norm_mul_norm_sub_le v z (lt_min hlam1 hlam2)))
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  by_cases hy_box : y ∈ boxSet l u
  · obtain ⟨⟨hy1, hy2⟩, hnorm⟩ := hU y (by simpa [dist_eq_norm] using hy)
    rw [regFun_of_mem B lam1 lam2 hy_box, EReal.coe_le_coe_iff]
    have hεnorm : 0 ≤ ε * ‖y - z‖ := mul_nonneg hε.le (norm_nonneg _)
    by_cases hsame : suppFinset y = suppFinset z ∧
        suppFinset (matMulLin B y) = suppFinset (matMulLin B z)
    · have hy_Pi : y ∈ PiMap B l u z :=
        mem_PiMap_iff.mpr ⟨hy_box, hsame.1.subset, hsame.2.subset⟩
      have hval_eq : (regFun B lam1 lam2 l u z).toReal =
          lam1 * (EuclideanSpace.l0Norm (matMulLin B y) : ℝ) +
            lam2 * (EuclideanSpace.l0Norm y : ℝ) := by
        rw [regFun_toReal_of_mem B lam1 lam2 hz, ← card_suppFinset y, ← card_suppFinset z, hsame.1,
          ← card_suppFinset (matMulLin B y), ← card_suppFinset (matMulLin B z), hsame.2]
      linarith [hv.2 y hy_Pi]
    · have hgap := regFun_add_min_le_of_ssubset B hlam1 hlam2 hz hy_box hy1 hy2 hsame
      rw [regFun_toReal_of_mem B lam1 lam2 hy_box] at hgap
      linarith [real_inner_le_norm v (y - z)]
  · rw [regFun_of_notMem B lam1 lam2 hy_box]; exact le_top

private theorem innerLimitingSubdiff_regFun_subset_optNormalCone {p n : ℕ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ boxSet l u) :
    VariationalAnalysis.innerLimitingSubdiff (regFun B lam1 lam2 l u) z ⊆
      Optimization.normalCone (PiMap B l u z) z := by
  intro v hv
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hv
  rcases hv with ⟨_, _, uSeq, dSeq, hd_mem, hu_lim, hval_lim, hd_lim⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((hu_lim.eventually (eventually_suppFinset_subset B z)).and
      (hval_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (lt_min hlam1 hlam2)))))
  have hu_Pi : ∀ k ≥ K, uSeq k ∈ PiMap B l u z ∧ suppFinset (uSeq k) = suppFinset z ∧
      suppFinset (matMulLin B (uSeq k)) = suppFinset (matMulLin B z) := fun k hk ↦ by
    have hu_box : uSeq k ∈ boxSet l u := by
      by_contra hnot; exact (hd_mem k).2.1 (regFun_of_notMem B lam1 lam2 hnot)
    obtain ⟨⟨hs1, hs2⟩, hlt⟩ := hK k hk
    have hsame : suppFinset (uSeq k) = suppFinset z ∧
        suppFinset (matMulLin B (uSeq k)) = suppFinset (matMulLin B z) := by
      by_contra hne
      linarith [regFun_add_min_le_of_ssubset B hlam1 hlam2 hz hu_box hs1 hs2 hne]
    exact ⟨mem_PiMap_iff.mpr ⟨hu_box, hsame.1.subset, hsame.2.subset⟩, hsame⟩
  rw [Optimization.mem_normalCone_iff]
  refine ⟨self_mem_PiMap hz, fun y hy ↦ ?_⟩
  have hk_le : ∀ k ≥ K, ⟪dSeq k, y - uSeq k⟫_ℝ ≤ 0 := fun k hk ↦ by
    by_contra hpos; push Not at hpos
    have hnorm_pos : 0 < ‖y - uSeq k‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, inner_zero_right] at hpos; linarith
    set ε : ℝ := ⟪dSeq k, y - uSeq k⟫_ℝ / (2 * ‖y - uSeq k‖)
    obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
      (hd_mem k)).2.2 ε (div_pos hpos (by positivity))
    set t : ℝ := min 1 (δ / (2 * ‖y - uSeq k‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
    set w : EuclideanSpace ℝ (Fin n) := uSeq k + t • (y - uSeq k)
    have hw_Pi : w ∈ PiMap B l u z := by
      rw [show w = (1 - t) • uSeq k + t • y by
        dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel]
      exact convex_PiMap B l u z (hu_Pi k hk).1 hy
        (by linarith [min_le_left 1 (δ / (2 * ‖y - uSeq k‖))]) ht_pos.le (by ring)
    have hw_sub : w - uSeq k = t • (y - uSeq k) := by dsimp only [w]; abel
    have hw_dist : ‖w - uSeq k‖ < δ := by
      rw [hw_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖y - uSeq k‖ ≤ (δ / (2 * ‖y - uSeq k‖)) * ‖y - uSeq k‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = δ / 2 := by field_simp [hnorm_pos.ne']
        _ < δ := half_lt_self hδ
    have hsub_le := hball w hw_dist
    have hw_box := (mem_PiMap_iff.mp hw_Pi).1
    have hu_box := (mem_PiMap_iff.mp (hu_Pi k hk).1).1
    rw [regFun_of_mem B lam1 lam2 hw_box, EReal.coe_le_coe_iff, hw_sub, inner_smul_right,
      norm_smul, Real.norm_of_nonneg ht_pos.le] at hsub_le
    have hreg_le : lam1 * (EuclideanSpace.l0Norm (matMulLin B w) : ℝ) +
          lam2 * (EuclideanSpace.l0Norm w : ℝ) ≤ (regFun B lam1 lam2 l u (uSeq k)).toReal := by
      rw [regFun_toReal_of_mem B lam1 lam2 hu_box]
      have h1r := l0Norm_le_of_supp_subset
        ((mem_PiMap_iff.mp hw_Pi).2.1.trans (hu_Pi k hk).2.1.symm.subset)
      have h2r := l0Norm_le_of_supp_subset
        ((mem_PiMap_iff.mp hw_Pi).2.2.trans (hu_Pi k hk).2.2.symm.subset)
      nlinarith
    have heq_eps : ε * (t * ‖y - uSeq k‖) = t * (⟪dSeq k, y - uSeq k⟫_ℝ / 2) := by
      dsimp only [ε]; field_simp [hnorm_pos.ne']
    linarith [mul_pos ht_pos (half_pos hpos)]
  exact le_of_tendsto (hd_lim.inner (tendsto_const_nhds.sub hu_lim))
    (eventually_atTop.2 ⟨K, hk_le⟩)

/-- **Lemma 2.1 (regularity subdifferential formula)**: for `0 < lam1`, `0 < lam2`, and
`z ∈ boxSet l u`, `∂g(z) = N_{Π(z)}(z)` (equal to `Optimization.normalCone (PiMap B l u z) z`).
-/
theorem innerLimitingSubdiff_regFun_eq_normalCone {p n : ℕ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ boxSet l u) :
    VariationalAnalysis.innerLimitingSubdiff (regFun B lam1 lam2 l u) z =
      VariationalAnalysis.innerLimitingNormalCone (PiMap B l u z) z := by
  rw [innerLimitingNormalCone_PiMap_eq]
  exact Subset.antisymm (innerLimitingSubdiff_regFun_subset_optNormalCone B hlam1 hlam2 hz)
    ((optNormalCone_PiMap_subset_innerFrechetSubdiff_regFun B hlam1 hlam2 hz).trans
      (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _))

/-- Fréchet subdifferential of `regFun` equals `Optimization.normalCone (PiMap B l u z) z`. -/
theorem innerFrechetSubdiff_regFun_eq_optNormalCone {p n : ℕ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ boxSet l u) :
    VariationalAnalysis.innerFrechetSubdiff (regFun B lam1 lam2 l u) z =
      Optimization.normalCone (PiMap B l u z) z :=
  Subset.antisymm
    ((VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _).trans
      (innerLimitingSubdiff_regFun_subset_optNormalCone B hlam1 hlam2 hz))
    (optNormalCone_PiMap_subset_innerFrechetSubdiff_regFun B hlam1 hlam2 hz)

/-- **Lemma 2.1(i)**: at `z ∈ boxSet l u` with `f` of class `C¹` at `z`,
`∂F(z) = ∇f(z) + ∂g(z) = ∇f(z) + N_{Π(z)}(z)`. -/
theorem innerLimitingSubdiff_objFun_eq {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 1 f z) (hz : z ∈ boxSet l u) :
    VariationalAnalysis.innerLimitingSubdiff (objFun f B lam1 lam2 l u) z =
        (fun v ↦ gradMap f z + v) ''
          VariationalAnalysis.innerLimitingSubdiff (regFun B lam1 lam2 l u) z ∧
      VariationalAnalysis.innerLimitingSubdiff (objFun f B lam1 lam2 l u) z =
        (fun v ↦ gradMap f z + v) ''
          VariationalAnalysis.innerLimitingNormalCone (PiMap B l u z) z := by
  have h1 : VariationalAnalysis.innerLimitingSubdiff (objFun f B lam1 lam2 l u) z =
      (fun v ↦ gradMap f z + v) ''
        VariationalAnalysis.innerLimitingSubdiff (regFun B lam1 lam2 l u) z := by
    ext w
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      show objFun f B lam1 lam2 l u = fun y ↦ regFun B lam1 lam2 l u y + (f y : EReal) from
        funext fun y ↦ by rw [objFun_def, add_comm],
      VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf,
      fderiv_eq_innerSL_gradMap hf, ← map_sub,
      ← VariationalAnalysis.mem_innerLimitingSubdiff_iff, Set.mem_image]
    exact ⟨fun hw ↦ ⟨w - gradMap f z, hw, by abel⟩,
      fun ⟨v, hv, hveq⟩ ↦ by rwa [← hveq, add_sub_cancel_left]⟩
  exact ⟨h1, by rw [h1, innerLimitingSubdiff_regFun_eq_normalCone B hlam1 hlam2 hz]⟩

/-- **Lemma 2.1(ii)** (without redundant `z ∈ boxSet l u` hypothesis):
`-∇f(x) ∈ N_{Π(z)}(x)` implies `0 ∈ ∂F(x)`. -/
theorem isStationary_of_normalCone_PiMap {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u z x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 1 f x)
    (hsub : -gradMap f x ∈ VariationalAnalysis.innerLimitingNormalCone (PiMap B l u z) x) :
    IsStationary (objFun f B lam1 lam2 l u) x := by
  rw [mem_innerLimitingNormalCone_PiMap_iff, Optimization.mem_normalCone_iff] at hsub
  have hx_Pi : x ∈ PiMap B l u z := hsub.1
  have hx_box : x ∈ boxSet l u := (mem_PiMap_iff.mp hx_Pi).1
  have hsub_x : -gradMap f x ∈
      VariationalAnalysis.innerLimitingNormalCone (PiMap B l u x) x := by
    rw [mem_innerLimitingNormalCone_PiMap_iff, Optimization.mem_normalCone_iff]
    exact ⟨self_mem_PiMap hx_box, fun y hy ↦ hsub.2 y (PiMap_subset_of_mem hx_Pi hy)⟩
  rw [isStationary_iff, (innerLimitingSubdiff_objFun_eq B hlam1 hlam2 hf hx_box).2]
  exact ⟨-gradMap f x, hsub_x, add_neg_cancel _⟩

/-- **Lemma 2.1(ii)**: for `z ∈ boxSet l u`, `-∇f(x) ∈ N_{Π(z)}(x)` implies `0 ∈ ∂F(x)`. -/
theorem isStationary_of_subproblem_stationary {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u z x : EuclideanSpace ℝ (Fin n)} (_hz : z ∈ boxSet l u) (hf : ContDiffAt ℝ 1 f x)
    (hsub : -gradMap f x ∈ VariationalAnalysis.innerLimitingNormalCone (PiMap B l u z) x) :
    IsStationary (objFun f B lam1 lam2 l u) x :=
  isStationary_of_normalCone_PiMap B hlam1 hlam2 hf hsub

end Lemma21

/-! ### Counterexample to Constraint Qualification `\eqref{constraint-qualification}` -/

section CounterexampleCQ

private theorem coord_eq_zero_of_suppFinset_singleton {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    {i₀ j : Fin m} (hs : suppFinset x = {i₀}) (hne : j ≠ i₀) : x j = 0 := by
  by_contra h0
  have hm := mem_suppFinset_iff.mpr h0
  rw [hs, Finset.mem_singleton] at hm
  exact hne hm

private theorem l0_eq_one_of_supp_eq_singleton {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    {i₀ : Fin m} (hx : suppFinset x = {i₀}) (hy0 : ∀ j ≠ i₀, y j = 0) (hyi : y i₀ ≠ 0) :
    ((EuclideanSpace.l0Norm y : ℝ) : EReal) = ((EuclideanSpace.l0Norm x : ℝ) : EReal) := by
  have hs : suppFinset y = {i₀} := by
    ext j; rw [mem_suppFinset_iff, Finset.mem_singleton]
    exact ⟨fun hj ↦ by_contra fun hne ↦ hj (hy0 j hne), fun h ↦ h ▸ hyi⟩
  rw [← card_suppFinset, ← card_suppFinset, hx, hs]

private theorem l0_comp_singleton_subdiff_eq {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (i₀ : Fin m)
    (hsupp : suppFinset (T xBar) = {i₀})
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hK_def : ∀ w y : EuclideanSpace ℝ (Fin n),
      w ∈ K → (∀ j : Fin m, j ≠ i₀ → (T y) j = 0) → ⟪w, y - xBar⟫_ℝ = 0)
    (hK_orth : ∀ u d : EuclideanSpace ℝ (Fin n),
      d ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun x ↦ ((EuclideanSpace.l0Norm (T x) : ℝ) : EReal)) u →
      suppFinset (T u) = {i₀} → d ∈ K) :
    let φ : EuclideanSpace ℝ (Fin n) → EReal :=
      fun x ↦ ((EuclideanSpace.l0Norm (T x) : ℝ) : EReal)
    VariationalAnalysis.innerHorizonSubdiff φ xBar = (K : Set _) ∧
      VariationalAnalysis.innerLimitingSubdiff φ xBar = (K : Set _) := by
  intro φ
  have hval_x : (φ xBar).toReal = 1 := by
    dsimp only [φ]; rw [EReal.toReal_coe, ← card_suppFinset, hsupp, Finset.card_singleton]; norm_num
  have hfr_sub : (K : Set _) ⊆ VariationalAnalysis.innerFrechetSubdiff φ xBar := by
    intro w hw
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    have hev_i0 : ∀ᶠ y in 𝓝 xBar, (T y) i₀ ≠ 0 :=
      ((EuclideanSpace.proj i₀).continuous.continuousAt.comp
        T.continuous.continuousAt).eventually_ne
        (mem_suppFinset_iff.mp (by rw [hsupp]; exact Finset.mem_singleton_self i₀))
    obtain ⟨δ, hδ, hU⟩ := Metric.eventually_nhds_iff_ball.mp
      (hev_i0.and (eventually_norm_mul_norm_sub_le w xBar one_pos))
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    obtain ⟨hi0, hnorm⟩ := hU y (by simpa [dist_eq_norm] using hy)
    dsimp only [φ]; rw [EReal.coe_le_coe_iff, hval_x]
    have hεn : 0 ≤ ε * ‖y - xBar‖ := mul_nonneg hε.le (norm_nonneg _)
    by_cases hall : ∀ j : Fin m, j ≠ i₀ → (T y) j = 0
    · have hin : ⟪w, y - xBar⟫_ℝ = 0 := hK_def w y hw hall
      have hcard : (1 : ℝ) ≤ (EuclideanSpace.l0Norm (T y) : ℝ) := by
        exact_mod_cast (by
          rw [← card_suppFinset]; exact Finset.card_pos.mpr ⟨i₀, mem_suppFinset_iff.mpr hi0⟩)
      linarith
    · push Not at hall; obtain ⟨j, hj_ne, hj0⟩ := hall
      have hcard : (2 : ℝ) ≤ (EuclideanSpace.l0Norm (T y) : ℝ) := by
        exact_mod_cast (by
          rw [← card_suppFinset]
          exact Finset.one_lt_card.mpr
            ⟨j, mem_suppFinset_iff.mpr hj0, i₀, mem_suppFinset_iff.mpr hi0, hj_ne⟩)
      linarith [real_inner_le_norm w (y - xBar)]
  have hhor_sub : (K : Set _) ⊆ VariationalAnalysis.innerHorizonSubdiff φ xBar := fun w hw ↦ by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ ↦ xBar, fun k ↦ ((k : ℝ) + 1) • w,
      fun k ↦ ((k : ℝ) + 1)⁻¹, fun k ↦ by positivity,
      by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      fun k ↦ hfr_sub (K.smul_mem _ hw), tendsto_const_nhds, tendsto_const_nhds,
      tendsto_const_nhds.congr fun k ↦ by rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]⟩
  have hlim_sub : (K : Set _) ⊆ VariationalAnalysis.innerLimitingSubdiff φ xBar :=
    hfr_sub.trans (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _)
  have hev_eq : ∀ uSeq : ℕ → EuclideanSpace ℝ (Fin n), Tendsto uSeq atTop (𝓝 xBar) →
      Tendsto (fun k ↦ (φ (uSeq k)).toReal) atTop (𝓝 (φ xBar).toReal) →
      ∃ N : ℕ, ∀ k ≥ N, suppFinset (T (uSeq k)) = {i₀} := fun uSeq hu hval ↦ by
    have hev_supp : ∀ᶠ k in atTop, suppFinset (T xBar) ⊆ suppFinset (T (uSeq k)) :=
      (T.continuous.continuousAt.tendsto.comp hu).eventually
        (eventually_suppFinset_subset_self (T xBar))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_supp.and (hval.eventually
      (Iio_mem_nhds (by rw [hval_x]; norm_num : (φ xBar).toReal < 2))))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hsub, hlt⟩ := hN k hk
    have hcard_lt : (suppFinset (T (uSeq k))).card < 2 := by
      rw [card_suppFinset]; dsimp only [φ] at hlt; rw [EReal.toReal_coe] at hlt; exact_mod_cast hlt
    have hi0 : i₀ ∈ suppFinset (T (uSeq k)) :=
      hsub (by rw [hsupp]; exact Finset.mem_singleton_self i₀)
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hi0, fun j hj ↦ by
      by_contra hne
      exact absurd (Finset.one_lt_card.mpr ⟨j, hj, i₀, hi0, hne⟩)
        (not_lt.mpr (Nat.le_of_lt_succ hcard_lt))⟩
  have hK_cl : IsClosed (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Submodule.isClosed_of_finiteDimensional K
  refine ⟨Subset.antisymm (fun w hw ↦ ?_) hhor_sub, Subset.antisymm (fun w hw ↦ ?_) hlim_sub⟩
  · rcases VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq.mp hw with
      ⟨_, _, uSeq, dSeq, _, _, _, hd_mem, hu, hval, htd⟩
    obtain ⟨N, hN⟩ := hev_eq uSeq hu hval
    exact hK_cl.mem_of_tendsto htd (eventually_atTop.2 ⟨N, fun k hk ↦
      K.smul_mem _ (hK_orth (uSeq k) (dSeq k) (hd_mem k) (hN k hk))⟩)
  · rcases VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.mp hw with
      ⟨_, _, uSeq, dSeq, hd_mem, hu, hval, hd⟩
    obtain ⟨N, hN⟩ := hev_eq uSeq hu hval
    exact hK_cl.mem_of_tendsto hd (eventually_atTop.2 ⟨N, fun k hk ↦
      hK_orth (uSeq k) (dSeq k) (hd_mem k) (hN k hk)⟩)

private theorem inner_eq_zero_of_mem_innerFrechetSubdiff_const_line {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EReal} {u d v : EuclideanSpace ℝ (Fin m)}
    (hd : d ∈ VariationalAnalysis.innerFrechetSubdiff f u)
    (hconst : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f (u + t • v) = f u) :
    ⟪d, v⟫_ℝ = 0 := by
  have hle : ∀ s : ℝ, s = 1 ∨ s = -1 → ⟪d, s • v⟫_ℝ ≤ 0 := fun s _ ↦ by
    by_contra hpos; push Not at hpos
    have hnorm_pos : 0 < ‖s • v‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, inner_zero_right] at hpos; linarith
    set ε : ℝ := ⟪d, s • v⟫_ℝ / (2 * ‖s • v‖)
    have hd' := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp hd
    obtain ⟨δ, hδ, hball⟩ := hd'.2.2 ε (div_pos hpos (by positivity))
    have hts : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f (u + t • (s • v)) = f u :=
      (((continuous_mul_const s).continuousAt.tendsto.comp (tendsto_id)).eventually
        (by simpa only [zero_mul] using hconst)).mono fun t ht ↦ by simpa [smul_smul] using ht
    obtain ⟨r, hr, hr_eq⟩ := Metric.eventually_nhds_iff.mp hts
    set t : ℝ := min (r / 2) (δ / (2 * ‖s • v‖))
    have ht_pos : 0 < t := lt_min (half_pos hr) (div_pos hδ (by positivity))
    have hft : f (u + t • (s • v)) = f u := hr_eq (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr))
    have hdist : ‖(u + t • (s • v)) - u‖ < δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖s • v‖ ≤ (δ / (2 * ‖s • v‖)) * ‖s • v‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = δ / 2 := by field_simp [hnorm_pos.ne']
        _ < δ := half_lt_self hδ
    have hsub := hball (u + t • (s • v)) hdist
    rw [hft.trans (EReal.coe_toReal hd'.2.1 hd'.1).symm, EReal.coe_le_coe_iff,
      add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hsub
    have heq_eps : ε * (t * ‖s • v‖) = t * (⟪d, s • v⟫_ℝ / 2) := by
      dsimp only [ε]; field_simp [hnorm_pos.ne']
    linarith [mul_pos ht_pos (half_pos hpos)]
  linarith [show ⟪d, v⟫_ℝ ≤ 0 by simpa using hle 1 (Or.inl rfl),
    show -⟪d, v⟫_ℝ ≤ 0 by simpa [inner_neg_right] using hle (-1) (Or.inr rfl)]

private noncomputable def cqSubmodule1 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {w | w 0 + w 1 + w 2 = 0 ∧ w 3 = 0}
  add_mem' ha hb := ⟨by simp only [PiLp.add_apply]; linarith [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c _ ha := ⟨by simp only [PiLp.smul_apply, smul_eq_mul]; linear_combination c * ha.1,
    by simp [ha.2]⟩

private noncomputable def cqSubmodule2 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {w | w 3 = 0}
  add_mem' {a b} ha hb := by
    change a 3 + b 3 = 0; rw [show a 3 = 0 from ha, show b 3 = 0 from hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by change c * a 3 = 0; rw [show a 3 = 0 from ha, mul_zero]

/-- **Counterexample to constraint qualification `\eqref{constraint-qualification}`**
(`main.tex:262-269`): for `n = 4`,
`f₁(x) = ‖B̂ x‖₀`, `f₂(x) = ‖x‖₀`, and `x̄ = (0, 0, 0, 1)ᵀ`, we have
`∂^∞ f₁(x̄) = ∂ f₁(x̄) = {w | w₀ + w₁ + w₂ = 0 ∧ w₃ = 0}` and
`∂^∞ f₂(x̄) = ∂ f₂(x̄) = {w | w₃ = 0}`, so there exist nonzero `w₁ ∈ ∂^∞ f₁(x̄)` and
`w₂ ∈ ∂^∞ f₂(x̄)` with `w₁ + w₂ = 0`. -/
theorem cq_counterexample_fused_l0 :
    let xBar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1]
    let f₁ : EuclideanSpace ℝ (Fin 4) → EReal :=
      fun x ↦ ((EuclideanSpace.l0Norm (matMulLin (fusedDiffMat 4) x) : ℝ) : EReal)
    let f₂ : EuclideanSpace ℝ (Fin 4) → EReal :=
      fun x ↦ ((EuclideanSpace.l0Norm x : ℝ) : EReal)
    VariationalAnalysis.innerHorizonSubdiff f₁ xBar =
        VariationalAnalysis.innerLimitingSubdiff f₁ xBar ∧
      VariationalAnalysis.innerHorizonSubdiff f₂ xBar =
        VariationalAnalysis.innerLimitingSubdiff f₂ xBar ∧
      VariationalAnalysis.innerHorizonSubdiff f₁ xBar =
        {w : EuclideanSpace ℝ (Fin 4) | w 0 + w 1 + w 2 = 0 ∧ w 3 = 0} ∧
      VariationalAnalysis.innerHorizonSubdiff f₂ xBar =
        {w : EuclideanSpace ℝ (Fin 4) | w 3 = 0} ∧
      ∃ w₁ ∈ VariationalAnalysis.innerHorizonSubdiff f₁ xBar,
        ∃ w₂ ∈ VariationalAnalysis.innerHorizonSubdiff f₂ xBar,
          w₁ + w₂ = 0 ∧ w₁ ≠ 0 ∧ w₂ ≠ 0 := by
  intro xBar f₁ f₂
  have hsupp1 : suppFinset (matMulLin (fusedDiffMat 4) xBar) = {2} := by
    ext i; rw [mem_suppFinset_iff, Finset.mem_singleton, matMulLin_fusedDiffMat_apply]
    fin_cases i <;> simp [xBar]
  have hsupp2 : suppFinset ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) xBar) = {3} := by
    ext i; rw [mem_suppFinset_iff, Finset.mem_singleton, ContinuousLinearMap.id_apply]
    fin_cases i <;> simp [xBar]
  have h1 := l0_comp_singleton_subdiff_eq (matMulLin (fusedDiffMat 4)) xBar 2 hsupp1 cqSubmodule1
    (fun w y hw hy ↦ by
      have hy0 : y 0 = y 1 := sub_eq_zero.mp (by
        have h := hy 0 (by decide); rw [matMulLin_fusedDiffMat_apply] at h; exact h)
      have hy1 : y 1 = y 2 := sub_eq_zero.mp (by
        have h := hy 1 (by decide); rw [matMulLin_fusedDiffMat_apply] at h; exact h)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, show xBar 0 = 0 by simp [xBar],
        show xBar 1 = 0 by simp [xBar], show xBar 2 = 0 by simp [xBar],
        sub_zero, hw.2, mul_zero, add_zero]
      rw [hy0, hy1]; linear_combination y 2 * hw.1)
    (fun u d hd hu ↦ by
      have hu2 : (matMulLin (fusedDiffMat 4) u) 2 ≠ 0 :=
        mem_suppFinset_iff.mp (by rw [hu]; exact Finset.mem_singleton_self 2)
      have horth : ∀ v : EuclideanSpace ℝ (Fin 4),
          (matMulLin (fusedDiffMat 4) v) 0 = 0 → (matMulLin (fusedDiffMat 4) v) 1 = 0 →
          ⟪d, v⟫_ℝ = 0 := fun v hv0 hv1 ↦ by
        refine inner_eq_zero_of_mem_innerFrechetSubdiff_const_line hd ?_
        have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
            (matMulLin (fusedDiffMat 4) u) 2 + t * (matMulLin (fusedDiffMat 4) v) 2 ≠ 0 :=
          (Continuous.continuousAt (by fun_prop)).eventually_ne (by simpa using hu2)
        refine hne.mono fun t ht ↦ l0_eq_one_of_supp_eq_singleton hu (fun j hj ↦ ?_)
          (by simpa [map_add, map_smul] using ht)
        have hvj : (matMulLin (fusedDiffMat 4) v) j = 0 := by
          fin_cases j
          · exact hv0
          · exact hv1
          · exact absurd rfl hj
        rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          coord_eq_zero_of_suppFinset_singleton hu hj, hvj]; ring
      have hA := horth (WithLp.toLp 2 ![1, 1, 1, 0])
        (by rw [matMulLin_fusedDiffMat_apply]; norm_num)
        (by rw [matMulLin_fusedDiffMat_apply]; norm_num)
      have hB := horth (WithLp.toLp 2 ![0, 0, 0, 1])
        (by rw [matMulLin_fusedDiffMat_apply]; norm_num)
        (by rw [matMulLin_fusedDiffMat_apply]; norm_num)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four]
        at hA hB
      exact ⟨by simpa using hA, by simpa using hB⟩)
  have h2 := l0_comp_singleton_subdiff_eq (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))
    xBar 3 hsupp2 cqSubmodule2
    (fun w y hw hy ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four]
      simp [show y 0 = 0 by simpa using hy 0 (by decide),
        show y 1 = 0 by simpa using hy 1 (by decide),
        show y 2 = 0 by simpa using hy 2 (by decide),
        show xBar 0 = 0 by simp [xBar], show xBar 1 = 0 by simp [xBar],
        show xBar 2 = 0 by simp [xBar], show w 3 = 0 from hw])
    (fun u d hd hu ↦ by
      rw [ContinuousLinearMap.id_apply] at hu
      have hu3 : u 3 ≠ 0 := mem_suppFinset_iff.mp (by rw [hu]; exact Finset.mem_singleton_self 3)
      set v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1]
      have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), u 3 + t * v 3 ≠ 0 :=
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_ne
          (by simpa using hu3)
      have hconst : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ((EuclideanSpace.l0Norm ((ContinuousLinearMap.id ℝ _)
            (u + t • v)) : ℝ) : EReal) = ((EuclideanSpace.l0Norm ((ContinuousLinearMap.id ℝ _)
              u) : ℝ) : EReal) := by
        refine hne.mono fun t ht ↦ l0_eq_one_of_supp_eq_singleton hu (fun j hj ↦ ?_)
          (by simpa [v] using ht)
        have hvj : v j = 0 := by fin_cases j <;> simp_all [v]
        simp [coord_eq_zero_of_suppFinset_singleton hu hj, hvj]
      have hin := inner_eq_zero_of_mem_innerFrechetSubdiff_const_line hd hconst
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four]
        at hin
      change d 3 = 0; simpa [v] using hin)
  refine ⟨h1.1.trans h1.2.symm, h2.1.trans h2.2.symm, h1.1, h2.1,
    WithLp.toLp 2 ![1, -1, 0, 0], by rw [h1.1]; change (1 : ℝ) + -1 + 0 = 0 ∧ (0 : ℝ) = 0; norm_num,
    WithLp.toLp 2 ![-1, 1, 0, 0], h2.1.symm.subset (by change (0 : ℝ) = 0; rfl),
    by ext i; fin_cases i <;> simp,
    fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h,
    fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h⟩

end CounterexampleCQ

/-! ### Lemma 3.1: Prox-Regularity of `g` and Equivalence of Stationarity -/

section Lemma31

/-- **Lemma 3.1 (prox-regularity of `g`)**: for `0 < lam1`, `0 < lam2`, and any
`xBar ∈ boxSet l u`, `regFun B lam1 lam2 l u` is prox-regular at `xBar` (with quadratic
parameter `r = 0`). -/
theorem regFun_isProxRegularAt {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ boxSet l u) :
    VariationalAnalysis.IsProxRegularAt (regFun B lam1 lam2 l u) xBar := by
  have hlsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt
      (regFun B lam1 lam2 l u) xBar :=
    (regFun_lowerSemicontinuous B hlam1.le hlam2.le l u).isLocallyLowerSemicontinuousAt
      (regFun_ne_bot B lam1 lam2 l u xBar)
      (by rw [regFun_of_mem B lam1 lam2 hxBar]; exact EReal.coe_ne_top _)
  rw [VariationalAnalysis.isProxRegularAt_iff]
  refine ⟨hlsc, fun vBar hvBar ↦ ?_⟩
  rw [VariationalAnalysis.isProxRegularAtFor_iff]
  refine ⟨hlsc, hvBar, ?_⟩
  set lam : ℝ := min lam1 lam2
  have hlam : 0 < lam := lt_min hlam1 hlam2
  obtain ⟨δ₀, hδ₀, hU⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_suppFinset_subset B xBar)
  set ε : ℝ := min (min (lam / 2) (δ₀ / 2)) (min (1 : ℝ) (lam / (4 * (‖vBar‖ + 1))))
  have hε : 0 < ε :=
    lt_min (lt_min (half_pos hlam) (half_pos hδ₀)) (lt_min zero_lt_one (by positivity))
  refine ⟨ε, hε, 0, le_rfl, fun x hx x' hx' hx_le v ⟨hv_sub, hv_ball⟩ ↦ ?_⟩
  have hx_box : x ∈ boxSet l u := by
    by_contra hnot
    exact EReal.coe_ne_top _ (by rwa [regFun_of_notMem B lam1 lam2 hnot, top_le_iff] at hx_le)
  have hx_dist : dist x xBar < δ₀ :=
    (Metric.mem_closedBall.mp hx).trans_lt
      (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀))
  obtain ⟨hx_s1, hx_s2⟩ := hU x hx_dist
  have hx_same : suppFinset x = suppFinset xBar ∧
      suppFinset (matMulLin B x) = suppFinset (matMulLin B xBar) := by
    by_contra hne
    have hgap := regFun_add_min_le_of_ssubset B hlam1 hlam2 hxBar hx_box hx_s1 hx_s2 hne
    rw [regFun_of_mem B lam1 lam2 hx_box, EReal.coe_le_coe_iff] at hx_le
    rw [regFun_toReal_of_mem B lam1 lam2 hx_box] at hgap
    have hε_lt : ε ≤ lam / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  by_cases hx'_box : x' ∈ boxSet l u
  · have hx'_dist : dist x' xBar < δ₀ := (Metric.mem_closedBall.mp hx').trans_lt
      (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀))
    obtain ⟨hx'_s1, hx'_s2⟩ := hU x' hx'_dist
    rw [regFun_of_mem B lam1 lam2 hx'_box, EReal.coe_le_coe_iff, zero_div, zero_mul, sub_zero]
    by_cases hsame' : suppFinset x' = suppFinset x ∧
        suppFinset (matMulLin B x') = suppFinset (matMulLin B x)
    · have hv_norm : v ∈ Optimization.normalCone (PiMap B l u x) x := by
        rwa [← mem_innerLimitingNormalCone_PiMap_iff,
          ← innerLimitingSubdiff_regFun_eq_normalCone B hlam1 hlam2 hx_box]
      have hval_eq : (regFun B lam1 lam2 l u x).toReal =
          lam1 * (EuclideanSpace.l0Norm (matMulLin B x') : ℝ) +
            lam2 * (EuclideanSpace.l0Norm x' : ℝ) := by
        rw [regFun_toReal_of_mem B lam1 lam2 hx_box, ← card_suppFinset x, ← card_suppFinset x',
          hsame'.1, ← card_suppFinset (matMulLin B x), ← card_suppFinset (matMulLin B x'),
          hsame'.2]
      linarith [(Optimization.mem_normalCone_iff.mp hv_norm).2 x'
        (mem_PiMap_iff.mpr ⟨hx'_box, hsame'.1.subset, hsame'.2.subset⟩)]
    · have hgap := regFun_add_min_le_of_ssubset B hlam1 hlam2 hx_box hx'_box
        (hx_same.1.symm ▸ hx'_s1) (hx_same.2.symm ▸ hx'_s2) hsame'
      rw [regFun_toReal_of_mem B lam1 lam2 hx'_box] at hgap
      have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hv_norm : ‖v‖ ≤ ‖vBar‖ + 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hv_ball
        linarith [show ‖v‖ ≤ ‖vBar‖ + ‖v - vBar‖ by
          simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' v vBar]
      have hxx' : ‖x' - x‖ ≤ 2 * ε := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx hx'
        calc ‖x' - x‖ = ‖(x' - xBar) - (x - xBar)‖ := by abel_nf
          _ ≤ ‖x' - xBar‖ + ‖x - xBar‖ := norm_sub_le _ _
          _ ≤ 2 * ε := by linarith
      have hε_bd : ε ≤ lam / (4 * (‖vBar‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hin : ⟪v, x' - x⟫_ℝ ≤ lam / 2 := calc
        ⟪v, x' - x⟫_ℝ ≤ ‖v‖ * ‖x' - x‖ := real_inner_le_norm v (x' - x)
        _ ≤ (‖vBar‖ + 1) * (2 * ε) := mul_le_mul hv_norm hxx' (norm_nonneg _) (by positivity)
        _ ≤ (‖vBar‖ + 1) * (2 * (lam / (4 * (‖vBar‖ + 1)))) := by gcongr
        _ = lam / 2 := by field_simp [show ‖vBar‖ + 1 ≠ 0 by positivity]; ring
      linarith
  · rw [regFun_of_notMem B lam1 lam2 hx'_box]; exact le_top

private theorem mem_boxSet_of_isStationary_objFun {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) {l u xBar : EuclideanSpace ℝ (Fin n)}
    (hstat : IsStationary (objFun f B lam1 lam2 l u) xBar) :
    xBar ∈ boxSet l u := by
  rw [isStationary_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hstat
  by_contra hnot
  exact (VariationalAnalysis.ne_top_of_mem_limitingSubdiff hstat)
    (objFun_of_notMem f B lam1 lam2 hnot)

/-- **Lemma 3.1 (consequence)**: when `boxSet l u` is nonempty, `0 < lam1`, `0 < lam2`, and
`f` is `C¹` at `xBar`, `xBar` is a limiting stationary point of `objFun` if and only if it is
an `L`-stationary point. -/
theorem isStationary_objFun_iff_isLStationary {p n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u xBar : EuclideanSpace ℝ (Fin n)} (hne : (boxSet l u).Nonempty)
    (hf : ContDiffAt ℝ 1 f xBar) :
    IsStationary (objFun f B lam1 lam2 l u) xBar ↔
      IsLStationary f (regFun B lam1 lam2 l u) xBar := by
  have hproper := regFun_proper B lam1 lam2 hne
  have hobj : objFun f B lam1 lam2 l u = fun y ↦ (f y : EReal) + regFun B lam1 lam2 l u y :=
    funext (objFun_def f B lam1 lam2 l u)
  constructor
  · intro hstat
    have hx_box := mem_boxSet_of_isStationary_objFun B lam1 lam2 hstat
    rw [hobj] at hstat
    exact isLStationary_of_isStationary hproper.1 hproper.2 hf hstat
      ((regFun_isProxRegularAt B hlam1 hlam2 hx_box).for_mem
        (neg_gradMap_mem_innerLimitingSubdiff_of_stationary hf hstat))
      (regFun_isProxBounded B hlam1.le hlam2.le l u)
  · intro hL; rw [hobj]; exact isStationary_of_isLStationary hproper.1 hproper.2 hf hL

/-- Equivalence with explicit `xBar ∈ boxSet l u` membership on the left-hand side. -/
theorem mem_boxSet_and_isStationary_objFun_iff_isLStationary {p n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u xBar : EuclideanSpace ℝ (Fin n)} (hne : (boxSet l u).Nonempty)
    (hf : ContDiffAt ℝ 1 f xBar) :
    xBar ∈ boxSet l u ∧ IsStationary (objFun f B lam1 lam2 l u) xBar ↔
      IsLStationary f (regFun B lam1 lam2 l u) xBar :=
  ⟨fun ⟨_, hstat⟩ ↦ (isStationary_objFun_iff_isLStationary B hlam1 hlam2 hne hf).mp hstat,
    fun hL ↦ let hstat := (isStationary_objFun_iff_isLStationary B hlam1 hlam2 hne hf).mpr hL
      ⟨mem_boxSet_of_isStationary_objFun B lam1 lam2 hstat, hstat⟩⟩

end Lemma31

/-! ### Lemma 3.2: Uniform Lower Bound on Proximal Mappings -/

section Lemma32

/-- Action of `matMulLin (stackBI B)` on the first `p` coordinates equals `matMulLin B`. -/
theorem matMulLin_stackBI_castAdd {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (matMulLin (stackBI B) x) (Fin.castAdd n i) = (matMulLin B x) i := by
  rw [matMulLin_apply_coord, matMulLin_apply_coord]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [stackBI_castAdd]

/-- Action of `matMulLin (stackBI B)` on the last `n` coordinates equals `x`. -/
theorem matMulLin_stackBI_natAdd {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (matMulLin (stackBI B) x) (Fin.natAdd p i) = x i := by
  rw [matMulLin_apply_coord]; simp [stackBI_natAdd]

/-- Lower bound on `minNzAbs (matMulLin (stackBI B) x)` implies lower bound on
`minNzAbs (matMulLin B x)`. -/
theorem coe_le_minNzAbs_B_of_stackBI {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {ν : ℝ}
    (h : (ν : WithTop ℝ) ≤ minNzAbs (matMulLin (stackBI B) x)) :
    (ν : WithTop ℝ) ≤ minNzAbs (matMulLin B x) := by
  rw [coe_le_minNzAbs_iff] at h ⊢
  intro i hi; rw [← matMulLin_stackBI_castAdd B x i] at hi ⊢; exact h (Fin.castAdd n i) hi

/-- Lower bound on `minNzAbs (matMulLin (stackBI B) x)` implies lower bound on `minNzAbs x`. -/
theorem coe_le_minNzAbs_self_of_stackBI {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {ν : ℝ}
    (h : (ν : WithTop ℝ) ≤ minNzAbs (matMulLin (stackBI B) x)) :
    (ν : WithTop ℝ) ≤ minNzAbs x := by
  rw [coe_le_minNzAbs_iff] at h ⊢
  intro i hi; rw [← matMulLin_stackBI_natAdd B x i] at hi ⊢; exact h (Fin.natAdd p i) hi

private noncomputable def rowMap {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (J : Finset (Fin (p + n))) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ J :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (fun j : J ↦ (matMulLin (stackBI B) x) j.1)
     map_add' := fun x y ↦ by ext j; dsimp; rw [map_add, PiLp.add_apply]
     map_smul' := fun c x ↦ by ext j; dsimp; rw [map_smul, PiLp.smul_apply, smul_eq_mul] } :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ J).toContinuousLinearMap

private theorem rowMap_apply {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (J : Finset (Fin (p + n))) (x : EuclideanSpace ℝ (Fin n)) (j : J) :
    rowMap B J x j = (matMulLin (stackBI B) x) j.1 := rfl

private theorem rowMap_eq_zero_coord {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {J : Finset (Fin (p + n))} {x : EuclideanSpace ℝ (Fin n)} (hx : rowMap B J x = 0)
    {k : Fin (p + n)} (hk : k ∈ J) : (matMulLin (stackBI B) x) k = 0 :=
  by simpa [rowMap_apply] using congrArg (fun w : EuclideanSpace ℝ J ↦ w ⟨k, hk⟩) hx

private theorem norm_rowMap_of_compl_union_singleton {p n : ℕ}
    (B : Matrix (Fin p) (Fin n) ℝ) {v : EuclideanSpace ℝ (Fin n)} {i : Fin (p + n)}
    (hi : i ∈ suppFinset (matMulLin (stackBI B) v)) :
    ‖rowMap B ((suppFinset (matMulLin (stackBI B) v))ᶜ ∪ {i}) v‖ =
      |(matMulLin (stackBI B) v) i| := by
  set J : Finset (Fin (p + n)) := (suppFinset (matMulLin (stackBI B) v))ᶜ ∪ {i}
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ j : J, ‖rowMap B J v j‖ ^ 2 = ∑ j : J, ((matMulLin (stackBI B) v) j.1) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [rowMap_apply, Real.norm_eq_abs, sq_abs]
  have hzero : ∑ j ∈ (suppFinset (matMulLin (stackBI B) v))ᶜ,
      ((matMulLin (stackBI B) v) j) ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have hj0 : (matMulLin (stackBI B) v) j = 0 :=
      by_contra fun hne ↦ (Finset.mem_compl.mp hj) (mem_suppFinset_iff.mpr hne)
    rw [hj0]; ring
  rw [h1, Finset.sum_coe_sort J (fun j ↦ ((matMulLin (stackBI B) v) j) ^ 2),
    show J = insert i (suppFinset (matMulLin (stackBI B) v))ᶜ by simp [J],
    Finset.sum_insert (Finset.notMem_compl.mpr hi), hzero, add_zero, Real.sqrt_sq_eq_abs]

/-- **Lemma 3.2**: for compact `Ξ`, `0 < μMin < μMax`, `0 < lam1, lam2`, and `l ≤ 0 ≤ u`,
the nonzero entries of `[B; I] u` over `u ∈ ⋃_{z ∈ Ξ, μ ∈ [μMin, μMax]} prox_{μ⁻¹ g}(z) \ {0}`
are uniformly bounded below by some `ν > 0`. -/
theorem exists_lower_bound_proxMap {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {Ξ : Set (EuclideanSpace ℝ (Fin n))} (hΞ : IsCompact Ξ)
    {μMin μMax : ℝ} (hμMin : 0 < μMin) (hμ_lt : μMin < μMax) :
    let Z : Set (EuclideanSpace ℝ (Fin n)) :=
      {v | ∃ z ∈ Ξ, ∃ μ ∈ Set.Icc μMin μMax,
        v ∈ proxMap (regFun B lam1 lam2 l u) μ⁻¹ z}
    ∃ ν > (0 : ℝ),
      ∀ v ∈ Z, v ≠ 0 → (ν : WithTop ℝ) ≤ minNzAbs (matMulLin (stackBI B) v) := by
  intro Z
  have hex_kappa : ∀ J : Finset (Fin (p + n)), ∃ c > (0 : ℝ),
      ∀ x ∈ boxSet l u, ∃ xHat ∈ boxSet l u, rowMap B J xHat = 0 ∧
        ‖x - xHat‖ ≤ c * ‖rowMap B J x‖ := fun J ↦ by
    set S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ boxSet l u | rowMap B J x = 0}
    have hne : S.Nonempty := ⟨0, boxSet_nonempty_of_zero_mem hl hu, map_zero _⟩
    obtain ⟨c, hc, hbound⟩ := TauCeti.exists_hoffman_bound_inter_affine
      (isConvexPolyhedron_boxSet l u) (rowMap B J) 0 hne
    have hpoly := TauCeti.isConvexPolyhedron_inter_affine
      (isConvexPolyhedron_boxSet l u) (rowMap B J) 0
    refine ⟨c, hc, fun x hx ↦ ?_⟩
    have hm := GameTheory.hilbertProjection_mem S hne hpoly.isClosed.isComplete hpoly.convex x
    have hb := hbound x hx; rw [sub_zero] at hb; exact ⟨_, hm.1, hm.2, hb⟩
  choose cFun hcFun hboundFun using hex_kappa
  set κ : ℝ := Finset.univ.sup' Finset.univ_nonempty cFun
  have hκ_pos : 0 < κ := lt_of_lt_of_le (hcFun ∅) (Finset.le_sup' cFun (Finset.mem_univ ∅))
  obtain ⟨R₁_raw, hR₁⟩ := (isCompact_boxSet l u).isBounded.exists_norm_le
  obtain ⟨R₂_raw, hR₂⟩ := hΞ.isBounded.exists_norm_le
  set R₁ : ℝ := max R₁_raw 0; set R₂ : ℝ := max R₂_raw 0; set lam : ℝ := min lam1 lam2
  have hlam : 0 < lam := lt_min hlam1 hlam2
  have hμMax_pos : 0 < μMax := lt_trans hμMin hμ_lt
  set M : ℝ := μMax * (R₁ + R₂) + 1; have hM_pos : 0 < M := by positivity
  set ν : ℝ := lam / (2 * κ * M)
  refine ⟨ν, by positivity, fun v hv hv0 ↦ ?_⟩
  rcases hv with ⟨z, hz, μ, hμ, hv_prox⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμMin hμ.1
  have hv_prox' := (mem_proxMap_iff (inv_pos.mpr hμ_pos)).mp hv_prox
  have hv_box : v ∈ boxSet l u := by
    by_contra hnot
    have hle := hv_prox' 0
    rw [regFun_of_notMem B lam1 lam2 hnot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      top_le_iff, regFun_of_mem B lam1 lam2 (boxSet_nonempty_of_zero_mem hl hu),
      ← EReal.coe_add] at hle
    exact (EReal.coe_lt_top _).ne hle
  have hCv0 : matMulLin (stackBI B) v ≠ 0 := fun h0 ↦ hv0 (by
    ext j; have hj := congrArg (fun w : EuclideanSpace ℝ (Fin (p + n)) ↦ w (Fin.natAdd p j)) h0
    rwa [matMulLin_stackBI_natAdd] at hj)
  obtain ⟨i, hi_supp, hi_eq⟩ := exists_abs_eq_minNzAbs hCv0
  rw [← hi_eq, WithTop.coe_le_coe]
  by_contra hlt; push Not at hlt
  set J : Finset (Fin (p + n)) := (suppFinset (matMulLin (stackBI B) v))ᶜ ∪ {i}
  obtain ⟨xHat, hxHat_box, hxHat_row, hdist_c⟩ := hboundFun J v hv_box
  have hdist : ‖v - xHat‖ ≤ κ * ‖rowMap B J v‖ := hdist_c.trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' cFun (Finset.mem_univ J)) (norm_nonneg _))
  rw [norm_rowMap_of_compl_union_singleton B hi_supp] at hdist
  have hv_xHat_lt : ‖v - xHat‖ < lam / (2 * M) :=
    hdist.trans_lt ((mul_lt_mul_of_pos_left hlt hκ_pos).trans_eq
      (by dsimp only [ν]; field_simp [hκ_pos.ne', hM_pos.ne']))
  have hC_sub : suppFinset (matMulLin (stackBI B) xHat) ⊆
      suppFinset (matMulLin (stackBI B) v) := fun j hj ↦ by
    by_contra hj_not
    exact mem_suppFinset_iff.mp hj (rowMap_eq_zero_coord hxHat_row
      (Finset.mem_union_left _ (Finset.mem_compl.mpr hj_not)))
  have hi_not : i ∉ suppFinset (matMulLin (stackBI B) xHat) := fun hm ↦
    mem_suppFinset_iff.mp hm (rowMap_eq_zero_coord hxHat_row
      (Finset.mem_union_right _ (Finset.mem_singleton_self i)))
  have hB_sub : suppFinset (matMulLin B xHat) ⊆ suppFinset (matMulLin B v) := fun j hj ↦ by
    rw [mem_suppFinset_iff, ← matMulLin_stackBI_castAdd B xHat j] at hj
    have hjC := hC_sub (mem_suppFinset_iff.mpr hj)
    rw [mem_suppFinset_iff, matMulLin_stackBI_castAdd] at hjC; exact mem_suppFinset_iff.mpr hjC
  have hx_sub : suppFinset xHat ⊆ suppFinset v := fun j hj ↦ by
    rw [mem_suppFinset_iff, ← matMulLin_stackBI_natAdd B xHat j] at hj
    have hjC := hC_sub (mem_suppFinset_iff.mpr hj)
    rw [mem_suppFinset_iff, matMulLin_stackBI_natAdd] at hjC; exact mem_suppFinset_iff.mpr hjC
  have hne_both : ¬ (suppFinset v = suppFinset xHat ∧
      suppFinset (matMulLin B v) = suppFinset (matMulLin B xHat)) := fun ⟨hsx, hsB⟩ ↦ by
    have hi_eq' : i = finSumFinEquiv (finSumFinEquiv.symm i) := (Equiv.apply_symm_apply _ i).symm
    rcases hsum : finSumFinEquiv.symm i with i₁ | i₂
    · have hi₁ : i = Fin.castAdd n i₁ := hi_eq'.trans (by rw [hsum]; rfl)
      have hm := mem_suppFinset_iff.mp hi_supp
      rw [hi₁, matMulLin_stackBI_castAdd, ← mem_suppFinset_iff, hsB, mem_suppFinset_iff,
        ← matMulLin_stackBI_castAdd, ← hi₁] at hm
      exact hi_not (mem_suppFinset_iff.mpr hm)
    · have hi₂ : i = Fin.natAdd p i₂ := hi_eq'.trans (by rw [hsum]; rfl)
      have hm := mem_suppFinset_iff.mp hi_supp
      rw [hi₂, matMulLin_stackBI_natAdd, ← mem_suppFinset_iff, hsx, mem_suppFinset_iff,
        ← matMulLin_stackBI_natAdd, ← hi₂] at hm
      exact hi_not (mem_suppFinset_iff.mpr hm)
  have hreg_gap := regFun_add_min_le_of_ssubset B hlam1 hlam2 hxHat_box hv_box hx_sub hB_sub
    hne_both
  have hquad_diff : ‖xHat - z‖ ^ 2 / (2 * μ⁻¹) - ‖v - z‖ ^ 2 / (2 * μ⁻¹) < lam / 2 := by
    have hid : ‖xHat - z‖ ^ 2 - ‖v - z‖ ^ 2 = ⟪xHat - v, xHat + v - (2 : ℝ) • z⟫_ℝ := by
      rw [norm_sub_sq_real xHat z, norm_sub_sq_real v z, inner_sub_right, inner_add_right,
        inner_sub_left, inner_sub_left, inner_sub_left, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v xHat]; ring
    have hnorm_sum : ‖xHat + v - (2 : ℝ) • z‖ ≤ 2 * R₁ + 2 * R₂ := calc
      ‖xHat + v - (2 : ℝ) • z‖ ≤ (‖xHat‖ + ‖v‖) + 2 * ‖z‖ := by
        grw [norm_sub_le, norm_add_le xHat v, norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (R₁ + R₁) + 2 * R₂ := by
        gcongr <;> exact ((le_max_left _ _).trans' (by
          first | exact hR₁ xHat hxHat_box | exact hR₁ v hv_box | exact hR₂ z hz))
      _ = 2 * R₁ + 2 * R₂ := by ring
    have hcs : ‖xHat - z‖ ^ 2 - ‖v - z‖ ^ 2 ≤ ‖v - xHat‖ * (2 * R₁ + 2 * R₂) := by
      have h1 := (real_inner_le_norm (xHat - v) (xHat + v - (2 : ℝ) • z)).trans
        (mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg _))
      rwa [← hid, norm_sub_rev xHat v] at h1
    rw [show ‖xHat - z‖ ^ 2 / (2 * μ⁻¹) - ‖v - z‖ ^ 2 / (2 * μ⁻¹) =
        (μ / 2) * (‖xHat - z‖ ^ 2 - ‖v - z‖ ^ 2) by field_simp [hμ_pos.ne']]
    calc (μ / 2) * (‖xHat - z‖ ^ 2 - ‖v - z‖ ^ 2)
        ≤ (μ / 2) * (‖v - xHat‖ * (2 * R₁ + 2 * R₂)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (μMax / 2) * (‖v - xHat‖ * (2 * R₁ + 2 * R₂)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ.2 (by norm_num)) (by positivity)
      _ = μMax * (R₁ + R₂) * ‖v - xHat‖ := by ring
      _ ≤ M * ‖v - xHat‖ := by gcongr; dsimp only [M]; linarith
      _ < M * (lam / (2 * M)) := mul_lt_mul_of_pos_left hv_xHat_lt hM_pos
      _ = lam / 2 := by field_simp [hM_pos.ne']
  have hprox_contra := hv_prox' xHat
  rw [regFun_of_mem B lam1 lam2 hv_box, regFun_of_mem B lam1 lam2 hxHat_box,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox_contra
  rw [regFun_toReal_of_mem B lam1 lam2 hxHat_box,
    regFun_toReal_of_mem B lam1 lam2 hv_box] at hreg_gap
  linarith

/-- Explicit coordinatewise version of **Lemma 3.2**. -/
theorem exists_lower_bound_proxMap_coord {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {Ξ : Set (EuclideanSpace ℝ (Fin n))} (hΞ : IsCompact Ξ)
    {μMin μMax : ℝ} (hμMin : 0 < μMin) (hμ : μMin < μMax) :
    let Z : Set (EuclideanSpace ℝ (Fin n)) :=
      {v | ∃ z ∈ Ξ, ∃ μ ∈ Set.Icc μMin μMax,
        v ∈ proxMap (regFun B lam1 lam2 l u) μ⁻¹ z}
    ∃ ν > (0 : ℝ), ∀ v ∈ Z, v ≠ 0 → ∀ i, (matMulLin (stackBI B) v) i ≠ 0 →
      ν ≤ |(matMulLin (stackBI B) v) i| := by
  obtain ⟨ν, hν, hbound⟩ := exists_lower_bound_proxMap B hlam1 hlam2 hl hu hΞ hμMin hμ
  exact ⟨ν, hν, fun v hv hv0 i hi ↦ (coe_le_minNzAbs_iff.mp (hbound v hv hv0)) i hi⟩

/-- Split form of **Lemma 3.2** giving simultaneous lower bounds on `minNzAbs (matMulLin B v)`
and `minNzAbs v` (valid for all `v ∈ Z`, including `v = 0` where `minNzAbs 0 = ⊤`). -/
theorem exists_lower_bound_proxMap_split {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {Ξ : Set (EuclideanSpace ℝ (Fin n))} (hΞ : IsCompact Ξ)
    {μMin μMax : ℝ} (hμMin : 0 < μMin) (hμ : μMin < μMax) :
    let Z : Set (EuclideanSpace ℝ (Fin n)) :=
      {v | ∃ z ∈ Ξ, ∃ μ ∈ Set.Icc μMin μMax,
        v ∈ proxMap (regFun B lam1 lam2 l u) μ⁻¹ z}
    ∃ ν > (0 : ℝ), ∀ v ∈ Z,
      (ν : WithTop ℝ) ≤ minNzAbs (matMulLin B v) ∧ (ν : WithTop ℝ) ≤ minNzAbs v := by
  obtain ⟨ν, hν, hbound⟩ := exists_lower_bound_proxMap B hlam1 hlam2 hl hu hΞ hμMin hμ
  refine ⟨ν, hν, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; rw [map_zero]
    exact ⟨coe_le_minNzAbs_iff.mpr fun _ h ↦ False.elim (h rfl),
      coe_le_minNzAbs_iff.mpr fun _ h ↦ False.elim (h rfl)⟩
  · have hC := hbound v hv hv0
    exact ⟨coe_le_minNzAbs_B_of_stackBI hC, coe_le_minNzAbs_self_of_stackBI hC⟩

end Lemma32

end Papers.arxiv_2312_15718
