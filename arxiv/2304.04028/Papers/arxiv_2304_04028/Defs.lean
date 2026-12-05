module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "A descent subgradient method using Mifflin line search for nonsmooth nonconvex
   optimization", arXiv:2304.04028, https://arxiv.org/abs/2304.04028. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Optimization.NonsmoothOptimization.GoldsteinSmoothing
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Core Definitions for Nonsmooth Descent Subgradient Method (`arXiv:2304.04028`)

This module defines the core variational-analytic notions used throughout the descent subgradient
method with two-point Mifflin line search:
- the open-ball Goldstein `ε`-subdifferential `goldsteinOpenSubdiff`, together with its
  inclusion into `NonsmoothOptimization.goldsteinSubdiff`, compactness, convexity, and closed-graph
  upper semicontinuity as `(x_k, ε_k) → (x*, 0)`;
- the unique minimum-norm element `minNormConvHull` of the convex hull of a nonempty finite set
  of subgradients in `EuclideanSpace ℝ (Fin n)`;
- `(δ, G_ε(x))`-stationarity (`IsDeltaGStationary`);
- weak upper semismoothness (`IsWeaklyUpperSemismooth`).

## Main declarations

- `Papers.arxiv_2304_04028.goldsteinOpenSubdiff`: open-ball Goldstein `ε`-subdifferential.
- `Papers.arxiv_2304_04028.mem_clarkeGradSubdiff_of_tendsto_goldsteinOpenSubdiff`: upper
  semicontinuity / closed graph of `(x, ε) ↦ goldsteinOpenSubdiff f ε x` at `ε = 0`.
- `Papers.arxiv_2304_04028.minNormConvHull`: minimum-norm element of `convexHull ℝ G`.
- `Papers.arxiv_2304_04028.IsDeltaGStationary`: `(δ, G_ε(x))`-stationarity predicate.
- `Papers.arxiv_2304_04028.IsWeaklyUpperSemismooth`: weak upper semismoothness hypothesis.

## Source correspondence

- `interactnlmsample.tex` (`arXiv:2304.04028`), Section 2 and Section 3.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2304_04028

open Filter Topology
open scoped InnerProductSpace

public section

section GoldsteinSubdiff

variable {n : ℕ}

/-- The open-ball Goldstein `ε`-subdifferential of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`:
closure of convex hull of `⋃ y ∈ Metric.ball x ε, VariationalAnalysis.clarkeGradSubdiff f y`. -/
noncomputable def goldsteinOpenSubdiff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  closure (convexHull ℝ (⋃ y ∈ Metric.ball x ε, VariationalAnalysis.clarkeGradSubdiff f y))

/-- Definitional unfolding of `goldsteinOpenSubdiff`. -/
theorem goldsteinOpenSubdiff_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    goldsteinOpenSubdiff f ε x =
      closure (convexHull ℝ
        (⋃ y ∈ Metric.ball x ε, VariationalAnalysis.clarkeGradSubdiff f y)) := by
  rfl

/-- `goldsteinOpenSubdiff f ε x` is closed. -/
theorem isClosed_goldsteinOpenSubdiff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (goldsteinOpenSubdiff f ε x) :=
  isClosed_closure

/-- `goldsteinOpenSubdiff f ε x` is convex. -/
theorem convex_goldsteinOpenSubdiff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (goldsteinOpenSubdiff f ε x) :=
  (convex_convexHull ℝ _).closure

/-- Every Clarke subgradient at a point `y ∈ Metric.ball x ε` belongs to
`goldsteinOpenSubdiff f ε x`. -/
theorem clarkeGradSubdiff_subset_goldsteinOpenSubdiff
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.ball x ε) :
    VariationalAnalysis.clarkeGradSubdiff f y ⊆ goldsteinOpenSubdiff f ε x := by
  intro g hg
  exact subset_closure (subset_convexHull ℝ _ (Set.mem_biUnion hy hg))

/-- For locally Lipschitz `f` and `0 < ε`, `goldsteinOpenSubdiff f ε x` is nonempty. -/
theorem nonempty_goldsteinOpenSubdiff
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    (goldsteinOpenSubdiff f ε x).Nonempty := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f x :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  obtain ⟨g, hg⟩ := hlip.nonempty_clarkeGradSubdiff
  exact ⟨g, clarkeGradSubdiff_subset_goldsteinOpenSubdiff (Metric.mem_ball_self hε) hg⟩

/-- The open-ball Goldstein `ε`-subdifferential is contained in the closed-ball
`NonsmoothOptimization.goldsteinSubdiff`. -/
theorem goldsteinOpenSubdiff_subset_goldsteinSubdiff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    goldsteinOpenSubdiff f ε x ⊆ NonsmoothOptimization.goldsteinSubdiff f ε x := by
  rw [goldsteinOpenSubdiff_def, NonsmoothOptimization.goldsteinSubdiff_def,
    NonsmoothOptimization.clarkeGradBall_def]
  refine closure_mono (convexHull_mono ?_)
  intro g hg
  rcases Set.mem_iUnion₂.1 hg with ⟨y, hy, hg_y⟩
  refine Set.mem_iUnion₂.2 ⟨y, Metric.ball_subset_closedBall hy, ?_⟩
  rwa [NonsmoothOptimization.clarkeGradSet_eq_clarkeGradSubdiff]

/-- For a locally Lipschitz function `f`, `goldsteinOpenSubdiff f ε x` is compact. -/
theorem isCompact_goldsteinOpenSubdiff
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (goldsteinOpenSubdiff f ε x) := by
  obtain ⟨K, hLip⟩ :=
    hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall x (|ε| + 1))
  have hsub : goldsteinOpenSubdiff f ε x ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (K : ℝ) := by
    rw [goldsteinOpenSubdiff_def]
    refine (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (ε := (K : ℝ))).closure_subset_iff.2 ?_
    refine convexHull_min ?_ (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (K : ℝ))
    intro g hg
    rcases Set.mem_iUnion₂.1 hg with ⟨y, hy, hg_y⟩
    have hy_cl : y ∈ Metric.closedBall x |ε| := by
      rw [Metric.mem_closedBall]
      exact (Metric.mem_ball.1 hy).le.trans (le_abs_self ε)
    have hLip_y : VariationalAnalysis.IsLocallyLipschitzWithAt (K : ℝ) f y :=
      NonsmoothOptimization.isLocallyLipschitzWithAt_of_lipschitzOnWith_closedBall
        zero_lt_one hy_cl hLip
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hLip_y.norm_le_of_mem_clarkeGradSubdiff hg_y
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (K : ℝ)).of_isClosed_subset
    (isClosed_goldsteinOpenSubdiff f ε x) hsub

/-- Upper semicontinuity / closed-graph property of `goldsteinOpenSubdiff` at `ε = 0`:
if `f` is locally Lipschitz, `x_k → x*`, `ε_k → 0`, `g_k → g*`, and
`g_k ∈ goldsteinOpenSubdiff f (ε_k) (x_k)` eventually along `atTop`, then
`g* ∈ VariationalAnalysis.clarkeGradSubdiff f x*`. -/
theorem mem_clarkeGradSubdiff_of_tendsto_goldsteinOpenSubdiff
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    {u g : ℕ → EuclideanSpace ℝ (Fin n)} {ε : ℕ → ℝ} {xStar gStar : EuclideanSpace ℝ (Fin n)}
    (hu : Tendsto u atTop (𝓝 xStar)) (hε : Tendsto ε atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 gStar))
    (hmem : ∀ᶠ k in atTop, g k ∈ goldsteinOpenSubdiff f (ε k) (u k)) :
    gStar ∈ VariationalAnalysis.clarkeGradSubdiff f xStar := by
  by_contra hnot
  have hlip_at : VariationalAnalysis.IsLocallyLipschitzAt f xStar :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf xStar
  obtain ⟨K₀, hK₀⟩ := hlip_at
  have hcomp_clarke : IsCompact (VariationalAnalysis.clarkeGradSubdiff f xStar) :=
    hK₀.isCompact_clarkeGradSubdiff
  obtain ⟨L, u₀, hLu₀, hu₀L⟩ := geometric_hahn_banach_closed_point
    (VariationalAnalysis.convex_clarkeGradSubdiff f xStar) hcomp_clarke.isClosed hnot
  -- Find `η > 0` such that `L ξ ≤ u₀` for all `y ∈ Metric.ball xStar η` and `ξ ∈ ∂f(y)`.
  have hex_eta : ∃ η > 0, ∀ y ∈ Metric.ball xStar η,
      ∀ ξ ∈ VariationalAnalysis.clarkeGradSubdiff f y, L ξ ≤ u₀ := by
    by_contra hno_eta
    push Not at hno_eta
    choose y hy ξ hξ hLξ using fun k : ℕ ↦ hno_eta (1 / ((k : ℝ) + 1)) (by positivity)
    have hy_tendsto : Tendsto y atTop (𝓝 xStar) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (Metric.mem_ball.1 (hy k)).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨K₁, hLip₁⟩ :=
      hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall xStar 2)
    have hξ_bdd : ∀ k : ℕ, ξ k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (K₁ : ℝ) := by
      intro k
      have hy_cl : y k ∈ Metric.closedBall xStar 1 := by
        rw [Metric.mem_closedBall]
        refine (Metric.mem_ball.1 (hy k)).le.trans ?_
        have hpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact div_le_one_of_le₀ (by linarith) (by linarith)
      have hLip_yk : VariationalAnalysis.IsLocallyLipschitzWithAt (K₁ : ℝ) f (y k) :=
        NonsmoothOptimization.isLocallyLipschitzWithAt_of_lipschitzOnWith_closedBall
          zero_lt_one hy_cl (by simpa [one_add_one_eq_two] using hLip₁)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hLip_yk.norm_le_of_mem_clarkeGradSubdiff (hξ k)
    obtain ⟨ξStar, _, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (K₁ : ℝ)).tendsto_subseq hξ_bdd
    have hξStar_mem : ξStar ∈ VariationalAnalysis.clarkeGradSubdiff f xStar :=
      VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hK₀.isLocallyLipschitzAt
        (hy_tendsto.comp hφ_mono.tendsto_atTop) hφ_tendsto
        (Eventually.of_forall fun k ↦ hξ (φ k))
    have hL_lt : L ξStar < u₀ := hLu₀ ξStar hξStar_mem
    have hL_ge : u₀ ≤ L ξStar :=
      ge_of_tendsto (L.continuous.tendsto ξStar |>.comp hφ_tendsto)
        (Eventually.of_forall fun k ↦ (hLξ (φ k)).le)
    linarith
  obtain ⟨η, hη, hη_bound⟩ := hex_eta
  let H : Set (EuclideanSpace ℝ (Fin n)) := {w | L w ≤ u₀}
  have hH_closed : IsClosed H := isClosed_le L.continuous continuous_const
  have hH_conv : Convex ℝ H := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change L (a • w₁ + b • w₂) ≤ u₀
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * L w₁ ≤ a * u₀ := mul_le_mul_of_nonneg_left hw₁ ha
    have h2 : b * L w₂ ≤ b * u₀ := mul_le_mul_of_nonneg_left hw₂ hb
    have hu : a * u₀ + b * u₀ = u₀ := by rw [← add_mul, hab, one_mul]
    linarith
  have h_ev_H : ∀ᶠ k in atTop, g k ∈ H := by
    have hu_small : ∀ᶠ k in atTop, dist (u k) xStar < η / 2 :=
      (tendsto_iff_dist_tendsto_zero.1 hu).eventually (gt_mem_nhds (half_pos hη))
    have hε_small : ∀ᶠ k in atTop, ε k < η / 2 :=
      hε.eventually (gt_mem_nhds (half_pos hη))
    filter_upwards [hmem, hu_small, hε_small] with k hgk huk hεk
    rw [goldsteinOpenSubdiff_def] at hgk
    refine hH_closed.closure_subset_iff.2 (convexHull_min ?_ hH_conv) hgk
    intro w hw
    rcases Set.mem_iUnion₂.1 hw with ⟨y, hy, hw_y⟩
    have hy_star : y ∈ Metric.ball xStar η := by
      rw [Metric.mem_ball] at hy ⊢
      calc dist y xStar ≤ dist y (u k) + dist (u k) xStar := dist_triangle y (u k) xStar
        _ < ε k + η / 2 := add_lt_add hy huk
        _ < η / 2 + η / 2 := by gcongr
        _ = η := add_halves η
    exact hη_bound y hy_star w hw_y
  have hgStar_H : gStar ∈ H := hH_closed.mem_of_tendsto hg h_ev_H
  change L gStar ≤ u₀ at hgStar_H
  linarith

/-- A point `x ∈ ℝ^n` is Clarke stationary for `f` if `0 ∈ ∂f(x)`. -/
def IsClarkeStationary (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈ VariationalAnalysis.clarkeGradSubdiff f x

/-- Definitional unfolding of `IsClarkeStationary`. -/
theorem isClarkeStationary_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClarkeStationary f x ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
  rfl

/-- Necessary first-order condition: every local minimizer of `f` is Clarke stationary. -/
theorem isClarkeStationary_of_isLocalMin {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMin f x) :
    IsClarkeStationary f x := by
  rw [isClarkeStationary_def]
  exact VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hmin

end GoldsteinSubdiff

section MinNorm

variable {n : ℕ}

private lemma existsUnique_minNormConvHull {G : Finset (EuclideanSpace ℝ (Fin n))}
    (hG : G.Nonempty) :
    ∃! y,
      y ∈ VariationalAnalysis.nearestPts (convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n)))) 0 :=
  VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
    (S := convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))))
    hG.to_set.convexHull (G.finite_toSet.isCompact_convexHull ℝ).isClosed
    (convex_convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n)))) 0

/-- The unique minimum-norm element `g* = argmin {‖g‖ : g ∈ convexHull ℝ G}` for a nonempty finite
set `G ⊂ EuclideanSpace ℝ (Fin n)` (Equation `\eqref{Approx-eps-d-d}`). -/
noncomputable def minNormConvHull (G : Finset (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) :=
  if h : G.Nonempty then Classical.choose (existsUnique_minNormConvHull h) else 0

/-- `minNormConvHull G` belongs to `convexHull ℝ (G : Set _)` whenever `G.Nonempty`. -/
theorem minNormConvHull_mem {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty) :
    minNormConvHull G ∈ convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))) := by
  have hspec := (Classical.choose_spec (existsUnique_minNormConvHull hG)).1
  simp only [minNormConvHull, hG, ↓reduceDIte]
  exact VariationalAnalysis.nearestPts_subset _ _ hspec

/-- Optimality of `minNormConvHull G`: `‖minNormConvHull G‖ ≤ ‖g‖` for all `g ∈ convexHull ℝ G`.
-/
theorem norm_minNormConvHull_le {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖minNormConvHull G‖ ≤ ‖g‖ := by
  have hspec := (Classical.choose_spec (existsUnique_minNormConvHull hG)).1
  have hdist := (VariationalAnalysis.mem_nearestPts_iff.1 hspec).2 g hg
  simp only [minNormConvHull, hG, ↓reduceDIte]
  simpa [dist_zero_left] using hdist

/-- Variational inequality characterizing `minNormConvHull G` (Equation `\eqref{L1-1}`):
`‖minNormConvHull G‖ ^ 2 ≤ ⟪g, minNormConvHull G⟫_ℝ` for every `g ∈ convexHull ℝ G`. -/
theorem norm_sq_le_inner_minNormConvHull {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖minNormConvHull G‖ ^ 2 ≤ ⟪g, minNormConvHull G⟫_ℝ := by
  have hspec := (Classical.choose_spec (existsUnique_minNormConvHull hG)).1
  have hinner := (VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex
    (convex_convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))))).1 hspec |>.2 g hg
  simp only [minNormConvHull, hG, ↓reduceDIte]
  set gStar := Classical.choose (existsUnique_minNormConvHull hG)
  have h1 : ⟪0 - gStar, g - gStar⟫_ℝ = ‖gStar‖ ^ 2 - ⟪g, gStar⟫_ℝ := by
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  linarith

/-- If `G.Nonempty` and `G ⊆ S` where `S` is convex, then `minNormConvHull G ∈ S`. -/
theorem minNormConvHull_mem_of_subset {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    (hGS : (G : Set (EuclideanSpace ℝ (Fin n))) ⊆ S) :
    minNormConvHull G ∈ S :=
  convexHull_min hGS hS (minNormConvHull_mem hG)

/-- Minimum-norm element of a singleton convex hull `{g}` is `g`. -/
@[simp]
theorem minNormConvHull_singleton (g : EuclideanSpace ℝ (Fin n)) :
    minNormConvHull ({g} : Finset (EuclideanSpace ℝ (Fin n))) = g := by
  have hmem := minNormConvHull_mem (Finset.singleton_nonempty g)
  simpa [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hmem

/-- Definition 2.1: `x ∈ ℝ^n` is a `(δ, G_ε(x))`-stationary point if
`G` is a nonempty finite subset of `goldsteinOpenSubdiff f ε x` and
`min {‖g‖ : g ∈ convexHull ℝ G} ≤ δ`. -/
def IsDeltaGStationary (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε δ : ℝ)
    (G : Finset (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  G.Nonempty ∧
    (G : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff f ε x ∧
    ∃ g ∈ convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))), ‖g‖ ≤ δ

/-- Unfolding of `IsDeltaGStationary`. -/
theorem isDeltaGStationary_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε δ : ℝ)
    (G : Finset (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    IsDeltaGStationary f ε δ G x ↔
      G.Nonempty ∧
        (G : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff f ε x ∧
        ∃ g ∈ convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin n))), ‖g‖ ≤ δ := by
  rfl

/-- Characterization of `IsDeltaGStationary` via the minimum-norm element `minNormConvHull G`. -/
theorem isDeltaGStationary_iff_norm_minNormConvHull_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε δ : ℝ} {G : Finset (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    IsDeltaGStationary f ε δ G x ↔
      G.Nonempty ∧
        (G : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff f ε x ∧
        ‖minNormConvHull G‖ ≤ δ := by
  rw [isDeltaGStationary_def]
  refine ⟨fun ⟨hG, hsub, g, hg, hle⟩ ↦ ⟨hG, hsub, (norm_minNormConvHull_le hG hg).trans hle⟩,
    fun ⟨hG, hsub, hle⟩ ↦ ⟨hG, hsub, minNormConvHull G, minNormConvHull_mem hG, hle⟩⟩

/-- Assumption 3.1: Weak upper semismoothness of `f : ℝ^n → ℝ`.
For any `z, d ∈ ℝ^n`, any strictly decreasing sequence `h : ℕ → ℝ` of positive scalars with
`h i → 0`, and any sequence `ξ : ℕ → ℝ^n` with `ξ i ∈ ∂f(z + h i • d)`,
`liminf_{i → ∞} (f (z + h i • d) - f z) / h i ≤ limsup_{i → ∞} ⟪ξ i, d⟫_ℝ`. -/
def IsWeaklyUpperSemismooth (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (z d : EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ i, 0 < h i) → StrictAnti h → Tendsto h atTop (𝓝 0) →
    (∀ i, ξ i ∈ VariationalAnalysis.clarkeGradSubdiff f (z + h i • d)) →
    Filter.liminf (fun i ↦ (f (z + h i • d) - f z) / h i) atTop ≤
      Filter.limsup (fun i ↦ ⟪ξ i, d⟫_ℝ) atTop

/-- Unfolding of `IsWeaklyUpperSemismooth`. -/
theorem isWeaklyUpperSemismooth_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeaklyUpperSemismooth f ↔
      ∀ (z d : EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 < h i) → StrictAnti h → Tendsto h atTop (𝓝 0) →
        (∀ i, ξ i ∈ VariationalAnalysis.clarkeGradSubdiff f (z + h i • d)) →
        Filter.liminf (fun i ↦ (f (z + h i • d) - f z) / h i) atTop ≤
          Filter.limsup (fun i ↦ ⟪ξ i, d⟫_ℝ) atTop := by
  rfl

end MinNorm

end

end Papers.arxiv_2304_04028
