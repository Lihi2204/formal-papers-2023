module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "On semi-continuity and
   continuity of the smallest and largest minimizing point of real convex functions with
   applications in probability and statistics", arXiv:2306.08358 (v2),
   https://arxiv.org/abs/2306.08358v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2306_08358.MinimizerLocation

import PaperLib.Analysis.Convex.ConvexConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Uniform Net Convergence, Topologies, and Convex Stochastic Processes

This module develops the topological and measure-theoretic structure of the space `ConvexFun` of
real convex functions `ℝ → ℝ`, establishing net convergence from dense subsets to compact-uniform
convergence, second countability, Borel generation by coordinate projections, and measurability of
convex stochastic processes:

1. **Compact-open and dense-pointwise topologies**: the canonical continuous-map embedding
   `ConvexFun.toContinuousMap : ConvexFun → C(ℝ, ℝ)`, the induced topology
   `ConvexFun.compactOpenTopology` ($\mathcal{T}_{uc}$) of uniform convergence on compacta, and the
   topology `ConvexFun.pointwiseOnTopology D` ($\mathcal{T}(D)$) of pointwise convergence on a
   subset $D \subseteq \mathbb{R}$.
2. **Eight-point dense Lipschitz bound**: for any dense $D \subseteq \mathbb{R}$ and compact
   $K \subseteq \mathbb{R}$, there exist $C > 0$ and $d_1, \dots, d_8 \in D$ bounding the Lipschitz
   constant of every convex function on $K$ by $C \sum_{i=1}^8 |f(d_i)|$
   (`ConvexFun.exists_eight_point_lipschitz_of_dense`).
3. **Dense-to-compact-uniform net convergence and topological coincidence**: pointwise net
   convergence of convex functions on a dense subset $D \subseteq \mathbb{R}$ uniquely determines a
   convex limit on $\mathbb{R}$ to which the net converges uniformly on compact sets
   (`ConvexFun.existsUnique_convexFun_tendstoUniformlyOn_of_dense`,
   `ConvexFun.convexOn_and_tendstoUniformlyOn_of_dense_of_continuous`,
   `ConvexFun.tendstoUniformlyOn_of_dense_tendsto`), implying
   $\mathcal{T}(D) = \mathcal{T}_{uc} = \mathcal{T}$ whenever $D$ is dense
   (`ConvexFun.instTopologicalSpace_eq_compactOpenTopology`,
   `ConvexFun.pointwiseOnTopology_eq_instTopologicalSpace`,
   `ConvexFun.pointwiseOnTopology_eq_compactOpenTopology`).
4. **Countable dense sequence projection and second countability**: for any sequence
   $t : \mathbb{N} \to \mathbb{R}$ with dense range, the evaluation map
   `ConvexFun.denseSeqProj t : ConvexFun → (ℕ → ℝ)` is a topological embedding onto its range
   (`ConvexFun.isEmbedding_denseSeqProj`, `ConvexFun.denseSeqHomeomorph`), yielding
   `SecondCountableTopology ConvexFun` (`ConvexFun.instSecondCountableTopology`).
5. **Convex stochastic processes and Borel $\sigma$-algebra coincidence**: predicates
   `ConvexFun.IsConvexProcess` and `ConvexFun.IsConvexProcessIn`, equality of the pointwise Borel
   $\sigma$-algebra, the compact-open Borel $\sigma$-algebra, and the cylinder $\sigma$-algebra
   $\mathcal{C}$ (`ConvexFun.borel_eq_borel_compactOpenTopology`,
   `ConvexFun.borel_eq_instMeasurableSpace`, `ConvexFun.instBorelSpace`,
   `ConvexFun.subtype_borel_eq_measurableSpace`), and Borel measurability of convex stochastic
   processes (`ConvexFun.measurable_borel_of_isConvexProcess`,
   `ConvexFun.measurable_borel_subtype_of_isConvexProcessIn`).

## Main declarations

* `ConvexFun.toContinuousMap`, `ConvexFun.compactOpenTopology`, `ConvexFun.pointwiseOnTopology`,
  `ConvexFun.tendsto_compactOpenTopology_iff`, `ConvexFun.tendsto_pointwiseOnTopology_iff`.
* `ConvexFun.exists_eight_point_lipschitz_of_dense`.
* `ConvexFun.exists_dense_pointwise_tendsto_not_convexOn_and_not_tendstoUniformlyOn`,
  `ConvexFun.existsUnique_convexFun_tendstoUniformlyOn_of_dense`,
  `ConvexFun.convexOn_and_tendstoUniformlyOn_of_dense_of_continuous`,
  `ConvexFun.tendstoUniformlyOn_of_dense_tendsto`, `ConvexFun.tendsto_of_dense_tendsto`.
* `ConvexFun.instTopologicalSpace_eq_compactOpenTopology`,
  `ConvexFun.pointwiseOnTopology_eq_instTopologicalSpace`,
  `ConvexFun.pointwiseOnTopology_eq_compactOpenTopology`.
* `ConvexFun.denseSeqProj`, `ConvexFun.denseSeqProj_injective`,
  `ConvexFun.isEmbedding_denseSeqProj`, `ConvexFun.denseSeqHomeomorph`,
  `ConvexFun.continuous_symm_denseSeqHomeomorph`, `ConvexFun.instSecondCountableTopology`.
* `ConvexFun.IsConvexProcess`, `ConvexFun.IsConvexProcessIn`,
  `ConvexFun.borel_eq_borel_compactOpenTopology`, `ConvexFun.borel_eq_instMeasurableSpace`,
  `ConvexFun.instBorelSpace`, `ConvexFun.subtype_borel_eq_measurableSpace`,
  `ConvexFun.measurable_borel_of_isConvexProcess`,
  `ConvexFun.measurable_borel_subtype_of_isConvexProcessIn`,
  `ConvexFun.measurable_subtype_of_forall_eval`.

## Source correspondence

* Section 2, topologies $\mathcal{T}_{uc}$ and $\mathcal{T}(D)$ (lines 442–448, 504–511, 573):
  `ConvexFun.toContinuousMap`, `ConvexFun.compactOpenTopology`, `ConvexFun.pointwiseOnTopology`,
  `ConvexFun.tendsto_compactOpenTopology_iff`, `ConvexFun.tendsto_pointwiseOnTopology_iff`.
* Section 2, Lemma 2 (`\label{inequality}`, eq. `\label{Lip}`, lines 450–475):
  `ConvexFun.exists_eight_point_lipschitz_of_dense`.
* Section 2, Theorem 3 (`\label{uniformnet}`, lines 481–500):
  `ConvexFun.exists_dense_pointwise_tendsto_not_convexOn_and_not_tendstoUniformlyOn`,
  `ConvexFun.existsUnique_convexFun_tendstoUniformlyOn_of_dense`,
  `ConvexFun.convexOn_and_tendstoUniformlyOn_of_dense_of_continuous`,
  `ConvexFun.tendstoUniformlyOn_of_dense_tendsto`, `ConvexFun.tendsto_of_dense_tendsto`.
* Section 2, Corollary 4 (`\label{puc}`, lines 504–506) and Remark 3 (`\label{match}`,
  lines 508–511): `ConvexFun.instTopologicalSpace_eq_compactOpenTopology`,
  `ConvexFun.pointwiseOnTopology_eq_instTopologicalSpace`,
  `ConvexFun.pointwiseOnTopology_eq_compactOpenTopology`.
* Section 2, Lemma 3 (`\label{projmap}`, lines 522–548): `ConvexFun.denseSeqProj`,
  `ConvexFun.denseSeqProj_injective`, `ConvexFun.isEmbedding_denseSeqProj`,
  `ConvexFun.denseSeqHomeomorph`, `ConvexFun.continuous_symm_denseSeqHomeomorph`,
  `ConvexFun.instSecondCountableTopology`.
* Section 3, convex stochastic processes (lines 556–560): `ConvexFun.IsConvexProcess`,
  `ConvexFun.IsConvexProcessIn`.
* Section 3, Proposition 4 (`\label{char}`, lines 566–582):
  `ConvexFun.borel_eq_borel_compactOpenTopology`, `ConvexFun.borel_eq_instMeasurableSpace`,
  `ConvexFun.instBorelSpace`, `ConvexFun.subtype_borel_eq_measurableSpace`.
* Section 3, Lemma 4 (`\label{mb}`, lines 584–592):
  `ConvexFun.measurable_borel_of_isConvexProcess`, `ConvexFun.IsConvexProcess.measurable`,
  `ConvexFun.measurable_borel_subtype_of_isConvexProcessIn`,
  `ConvexFun.measurable_subtype_of_forall_eval`.

## Formalization Notes

* **Section 2, Theorem 3 (`\label{uniformnet}`, `arXiv:2306.08358v2`, lines 481–500)**: Theorem 3
  states that if $D$ is dense in $\mathbb{R}$ and a net $(f_\alpha)_{\alpha \in I}$ in $C$
  converges pointwise on $D$ to an arbitrary function $f : \mathbb{R} \to \mathbb{R}$, then $f$ is
  convex and $(f_\alpha)$ converges uniformly to $f$ on every compact subset of $\mathbb{R}$,
  without assuming continuity of $f$ (or $f \in C$). Because pointwise convergence on $D$ leaves
  $f$ unconstrained on $\mathbb{R} \setminus D$ — as illustrated by $D = \mathbb{Q}$,
  $f_n \equiv 0$, and $f = \mathbf{1}_{\mathbb{R} \setminus \mathbb{Q}}$
  (`ConvexFun.exists_dense_pointwise_tendsto_not_convexOn_and_not_tendstoUniformlyOn`) — both
  natural completions are formalized alongside the counterexample: assuming `Continuous f` (or
  `f : ConvexFun`) in `ConvexFun.convexOn_and_tendstoUniformlyOn_of_dense_of_continuous` and
  `ConvexFun.tendstoUniformlyOn_of_dense_tendsto`, and proving without any regularity assumption on
  `f` the existence and uniqueness of `F : ConvexFun` agreeing with `f` on `D` and serving as the
  compact-uniform limit (`ConvexFun.existsUnique_convexFun_tendstoUniformlyOn_of_dense`).
-/

public section

open Filter Set
open scoped Topology MeasureTheory

namespace Papers.arxiv_2306_08358

namespace ConvexFun

/-! ### Compact-open topology `𝒯_{uc}` and dense-pointwise topology `𝒯(D)` -/

/-- Canonical injection `i : ConvexFun → C(ℝ, ℝ)` viewing a convex function on `ℝ` as a continuous
map `ℝ → ℝ`. -/
def toContinuousMap (f : ConvexFun) : C(ℝ, ℝ) := ⟨f, f.continuous⟩

theorem toContinuousMap_def (f : ConvexFun) : f.toContinuousMap = ⟨f, f.continuous⟩ := by rfl

@[simp, grind =]
theorem toContinuousMap_apply (f : ConvexFun) (t : ℝ) : f.toContinuousMap t = f t := by rfl

/-- The canonical injection `toContinuousMap : ConvexFun → C(ℝ, ℝ)` is injective. -/
theorem toContinuousMap_injective : Function.Injective toContinuousMap :=
  fun _ _ h ↦ ext fun t ↦ DFunLike.congr_fun h t

@[simp, grind =]
theorem toContinuousMap_inj {f g : ConvexFun} :
    f.toContinuousMap = g.toContinuousMap ↔ f = g :=
  toContinuousMap_injective.eq_iff

/-- Two convex functions on `ℝ` agreeing on a dense subset `D ⊆ ℝ` are equal everywhere. -/
theorem ext_of_dense {D : Set ℝ} (hD : Dense D) {f g : ConvexFun}
    (h : ∀ t ∈ D, f t = g t) : f = g := by
  have heq : ⇑f = ⇑g := Continuous.ext_on hD f.continuous g.continuous h
  exact ext (congr_fun heq)

/-- The topology `𝒯_{uc}` of uniform convergence on compacta on `ConvexFun`, induced from the
compact-open topology on `C(ℝ, ℝ)` via `toContinuousMap`. -/
@[instance_reducible]
def compactOpenTopology : TopologicalSpace ConvexFun :=
  TopologicalSpace.induced toContinuousMap inferInstance

theorem compactOpenTopology_def :
    compactOpenTopology = TopologicalSpace.induced toContinuousMap inferInstance := by rfl

/-- Net/filter convergence in `(ConvexFun, 𝒯_{uc})` is equivalent to uniform convergence on every
compact subset `K ⊆ ℝ`. -/
theorem tendsto_compactOpenTopology_iff {I : Type*} {l : Filter I} {g : I → ConvexFun}
    {f : ConvexFun} :
    Filter.Tendsto g l (@nhds ConvexFun compactOpenTopology f) ↔
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun α t ↦ g α t) f l K := by
  rw [compactOpenTopology_def, nhds_induced, tendsto_comap_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  rfl

/-- The topology `𝒯(D)` on `ConvexFun` of pointwise convergence on a subset `D ⊆ ℝ`, generated by
the coordinate projections `eval t` for `t ∈ D`. -/
@[instance_reducible]
def pointwiseOnTopology (D : Set ℝ) : TopologicalSpace ConvexFun :=
  ⨅ t : D, TopologicalSpace.induced (eval t.1) inferInstance

theorem pointwiseOnTopology_def (D : Set ℝ) :
    pointwiseOnTopology D = ⨅ t : D, TopologicalSpace.induced (eval t.1) inferInstance := by rfl

/-- Net/filter convergence in `(ConvexFun, 𝒯(D))` is equivalent to pointwise convergence at every
point `t ∈ D`. -/
theorem tendsto_pointwiseOnTopology_iff {D : Set ℝ} {I : Type*} {l : Filter I}
    {g : I → ConvexFun} {f : ConvexFun} :
    Filter.Tendsto g l (@nhds ConvexFun (pointwiseOnTopology D) f) ↔
      ∀ t ∈ D, Filter.Tendsto (fun α ↦ g α t) l (𝓝 (f t)) := by
  rw [pointwiseOnTopology_def, nhds_iInf, tendsto_iInf]
  simp_rw [nhds_induced, tendsto_comap_iff, Function.comp_def, eval_apply, Subtype.forall]

/-! ### Eight-point Lipschitz inequality from a dense subset -/

/-- For every dense subset `D ⊆ ℝ` and every compact subset `K ⊆ ℝ`, there exist a positive
constant `C > 0` and eight points `d : Fin 8 → ℝ` in `D` such that every convex function
`f : ConvexFun` satisfies `|f s - f t| ≤ C * (∑ i, |f (d i)|) * |s - t|` for all `s, t ∈ K`. -/
theorem exists_eight_point_lipschitz_of_dense {D K : Set ℝ} (hD : Dense D) (hK : IsCompact K) :
    ∃ (C : ℝ) (d : Fin 8 → ℝ), 0 < C ∧ (∀ i : Fin 8, d i ∈ D) ∧
      ∀ f : ConvexFun, ∀ s ∈ K, ∀ t ∈ K,
        |f s - f t| ≤ C * (∑ i : Fin 8, |f (d i)|) * |s - t| := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0
  obtain ⟨a, ha_lt : a < -M, haD⟩ :=
    hD.inter_open_nonempty (Iio (-M)) isOpen_Iio ⟨-M - 1, by simp⟩
  obtain ⟨b, hb_gt : M < b, hbD⟩ :=
    hD.inter_open_nonempty (Ioi M) isOpen_Ioi ⟨M + 1, by simp⟩
  have hK_sub : K ⊆ Icc a b := fun z hz ↦ by
    have hzR : |z| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hz
    have hzM : |z| ≤ M := hzR.trans (le_max_left R 0)
    rw [abs_le] at hzM
    exact ⟨ha_lt.le.trans hzM.1, hzM.2.trans hb_gt.le⟩
  obtain ⟨x, hax : a < x, hxD⟩ := hD.inter_open_nonempty (Ioi a) isOpen_Ioi ⟨a + 1, by simp⟩
  obtain ⟨y, hya : y < a, hyD⟩ := hD.inter_open_nonempty (Iio a) isOpen_Iio ⟨a - 1, by simp⟩
  obtain ⟨u, hub : u < b, huD⟩ := hD.inter_open_nonempty (Iio b) isOpen_Iio ⟨b - 1, by simp⟩
  obtain ⟨v, hbv : b < v, hvD⟩ := hD.inter_open_nonempty (Ioi b) isOpen_Ioi ⟨b + 1, by simp⟩
  have hx_pos : 0 < x - a := sub_pos.2 hax
  have hy_pos : 0 < a - y := sub_pos.2 hya
  have hu_pos : 0 < b - u := sub_pos.2 hub
  have hv_pos : 0 < v - b := sub_pos.2 hbv
  let C₁ : ℝ := max (x - a)⁻¹ (a - y)⁻¹
  let C₂ : ℝ := max (b - u)⁻¹ (v - b)⁻¹
  let C : ℝ := max C₁ C₂
  have hC₁_pos : 0 < C₁ := lt_max_of_lt_left (inv_pos.2 hx_pos)
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁_pos
  let d : Fin 8 → ℝ := ![x, a, y, a, u, b, v, b]
  have hd_mem : ∀ i : Fin 8, d i ∈ D := by
    intro i
    fin_cases i <;> assumption
  refine ⟨C, d, hC_pos, hd_mem, fun f s hs t ht ↦ ?_⟩
  have hsum : ∑ i : Fin 8, |f (d i)| =
      |f x| + |f a| + |f y| + |f a| + |f u| + |f b| + |f v| + |f b| := by
    rw [Fin.sum_univ_eight]
    rfl
  have hDa_upper : f.rightDeriv a ≤ C₁ * (|f x| + |f a| + |f y| + |f a|) := by
    have h1 : f.rightDeriv a ≤ (f x - f a) / (x - a) := f.rightDeriv_le_slope hax
    have h2 : (f x - f a) / (x - a) ≤ (x - a)⁻¹ * (|f x| + |f a|) := by
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hx_pos.le)
      exact (le_abs_self _).trans (abs_sub (f x) (f a))
    have h3 : (x - a)⁻¹ * (|f x| + |f a|) ≤ C₁ * (|f x| + |f a| + |f y| + |f a|) := by
      refine mul_le_mul (le_max_left _ _) ?_ (by positivity) hC₁_pos.le
      linarith [abs_nonneg (f y), abs_nonneg (f a)]
    exact h1.trans (h2.trans h3)
  have hDa_lower : -(C₁ * (|f x| + |f a| + |f y| + |f a|)) ≤ f.rightDeriv a := by
    have h1 : (f y - f a) / (y - a) ≤ f.rightDeriv a :=
      (f.slope_le_leftDeriv hya).trans (f.leftDeriv_le_rightDeriv a)
    have h2 : -((a - y)⁻¹ * (|f y| + |f a|)) ≤ (f y - f a) / (y - a) := by
      have heq : (f y - f a) / (y - a) = -((a - y)⁻¹ * (f y - f a)) := by
        rw [← neg_sub a y, div_neg, div_eq_inv_mul]
      rw [heq, neg_le_neg_iff]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hy_pos.le)
      exact (le_abs_self _).trans (abs_sub (f y) (f a))
    have h3 : (a - y)⁻¹ * (|f y| + |f a|) ≤ C₁ * (|f x| + |f a| + |f y| + |f a|) := by
      refine mul_le_mul (le_max_right _ _) ?_ (by positivity) hC₁_pos.le
      linarith [abs_nonneg (f x), abs_nonneg (f a)]
    exact (neg_le_neg h3).trans (h2.trans h1)
  have hDa_abs : |f.rightDeriv a| ≤ C * (∑ i : Fin 8, |f (d i)|) := by
    have habs : |f.rightDeriv a| ≤ C₁ * (|f x| + |f a| + |f y| + |f a|) :=
      abs_le.2 ⟨hDa_lower, hDa_upper⟩
    rw [hsum]
    refine habs.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) hC_pos.le)
    linarith [abs_nonneg (f u), abs_nonneg (f b), abs_nonneg (f v)]
  have hC₂_pos : 0 < C₂ := lt_max_of_lt_left (inv_pos.2 hu_pos)
  have hDb_upper : f.leftDeriv b ≤ C₂ * (|f u| + |f b| + |f v| + |f b|) := by
    have h1 : f.leftDeriv b ≤ (f v - f b) / (v - b) :=
      (f.leftDeriv_le_rightDeriv b).trans (f.rightDeriv_le_slope hbv)
    have h2 : (f v - f b) / (v - b) ≤ (v - b)⁻¹ * (|f v| + |f b|) := by
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hv_pos.le)
      exact (le_abs_self _).trans (abs_sub (f v) (f b))
    have h3 : (v - b)⁻¹ * (|f v| + |f b|) ≤ C₂ * (|f u| + |f b| + |f v| + |f b|) := by
      refine mul_le_mul (le_max_right _ _) ?_ (by positivity) hC₂_pos.le
      linarith [abs_nonneg (f u), abs_nonneg (f b)]
    exact h1.trans (h2.trans h3)
  have hDb_lower : -(C₂ * (|f u| + |f b| + |f v| + |f b|)) ≤ f.leftDeriv b := by
    have h1 : (f u - f b) / (u - b) ≤ f.leftDeriv b := f.slope_le_leftDeriv hub
    have h2 : -((b - u)⁻¹ * (|f u| + |f b|)) ≤ (f u - f b) / (u - b) := by
      have heq : (f u - f b) / (u - b) = -((b - u)⁻¹ * (f u - f b)) := by
        rw [← neg_sub b u, div_neg, div_eq_inv_mul]
      rw [heq, neg_le_neg_iff]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hu_pos.le)
      exact (le_abs_self _).trans (abs_sub (f u) (f b))
    have h3 : (b - u)⁻¹ * (|f u| + |f b|) ≤ C₂ * (|f u| + |f b| + |f v| + |f b|) := by
      refine mul_le_mul (le_max_left _ _) ?_ (by positivity) hC₂_pos.le
      linarith [abs_nonneg (f v), abs_nonneg (f b)]
    exact (neg_le_neg h3).trans (h2.trans h1)
  have hDb_abs : |f.leftDeriv b| ≤ C * (∑ i : Fin 8, |f (d i)|) := by
    have habs : |f.leftDeriv b| ≤ C₂ * (|f u| + |f b| + |f v| + |f b|) :=
      abs_le.2 ⟨hDb_lower, hDb_upper⟩
    rw [hsum]
    refine habs.trans (mul_le_mul (le_max_right _ _) ?_ (by positivity) hC_pos.le)
    linarith [abs_nonneg (f x), abs_nonneg (f a), abs_nonneg (f y)]
  exact (f.abs_sub_le_max_abs_deriv_mul (hK_sub hs) (hK_sub ht)).trans
    (mul_le_mul_of_nonneg_right (max_le hDa_abs hDb_abs) (abs_nonneg _))

/-! ### Uniform net convergence from dense subsets and topological coincidence -/

/-- Counterexample showing that pointwise convergence of convex functions on a dense subset `D ⊆ ℝ`
to an arbitrary function `f : ℝ → ℝ` (without assuming `Continuous f` or `f ∈ C`) implies neither
convexity of `f` on `ℝ` nor uniform convergence on compact intervals: for `D = ℚ`, `g n = const 0`,
and `f = 0` on `ℚ`, `1` off `ℚ`, `g n → f` pointwise on `D` while `f` is non-convex and fails to
be the uniform limit of `g n` on `[0, 2]`. -/
theorem exists_dense_pointwise_tendsto_not_convexOn_and_not_tendstoUniformlyOn :
    ∃ (D : Set ℝ) (g : ℕ → ConvexFun) (f : ℝ → ℝ),
      Dense D ∧ D.Countable ∧
        (∀ t ∈ D, Filter.Tendsto (fun n ↦ g n t) Filter.atTop (𝓝 (f t))) ∧
        ¬ ConvexOn ℝ Set.univ f ∧
        ¬ TendstoUniformlyOn (fun n t ↦ g n t) f Filter.atTop (Set.Icc 0 2) := by
  classical
  let D : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let g : ℕ → ConvexFun := fun _ ↦ const 0
  let f : ℝ → ℝ := fun t ↦ if t ∈ D then 0 else 1
  have hD_dense : Dense D := Rat.denseRange_cast
  have hD_count : D.Countable := Set.countable_range _
  have hconv : ∀ t ∈ D, Tendsto (fun n ↦ g n t) atTop (𝓝 (f t)) := by
    intro t ht
    simp only [g, const_apply, f, ht, ↓reduceIte]
    exact tendsto_const_nhds
  have hsqrt_notMem : √2 ∉ D := irrational_sqrt_two
  have hsqrt_nonneg : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hsqrt_le_two : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hnot_conv : ¬ ConvexOn ℝ Set.univ f := by
    intro hf
    have h0D : (0 : ℝ) ∈ D := ⟨0, by norm_num⟩
    have h2D : (2 : ℝ) ∈ D := ⟨2, by norm_num⟩
    let a : ℝ := √2 / 2
    let b : ℝ := 1 - √2 / 2
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hab : a + b = 1 := by ring
    have hcomb : a • (2 : ℝ) + b • (0 : ℝ) = √2 := by
      simp only [smul_eq_mul, a, b]
      ring
    have hineq := hf.2 (mem_univ (2 : ℝ)) (mem_univ (0 : ℝ)) ha hb hab
    rw [hcomb] at hineq
    simp only [f, hsqrt_notMem, h2D, h0D, ↓reduceIte, smul_zero, add_zero] at hineq
    linarith
  have hnot_unif : ¬ TendstoUniformlyOn (fun n t ↦ g n t) f atTop (Icc 0 2) := by
    intro hu
    have hpt := hu.tendsto_at (x := √2) ⟨hsqrt_nonneg, hsqrt_le_two⟩
    simp only [g, const_apply, f, hsqrt_notMem, ↓reduceIte] at hpt
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hpt
    norm_num at h01
  exact ⟨D, g, f, hD_dense, hD_count, hconv, hnot_conv, hnot_unif⟩

/-- Eventual uniform Lipschitz bound on any compact set `K` for a family of convex functions
converging pointwise on a dense subset `D ⊆ ℝ`. -/
private lemma eventually_lipschitz_on_isCompact_of_dense {I : Type*} {l : Filter I} {D K : Set ℝ}
    (hD : Dense D) (hK : IsCompact K) {g : I → ConvexFun} {f : ℝ → ℝ}
    (hconv : ∀ t ∈ D, Tendsto (fun α ↦ g α t) l (𝓝 (f t))) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ α in l, ∀ s ∈ K, ∀ t ∈ K, |g α s - g α t| ≤ L * |s - t| := by
  obtain ⟨C, d, hC_pos, hd_mem, hlip⟩ := exists_eight_point_lipschitz_of_dense hD hK
  let L : ℝ := C * (∑ i : Fin 8, |f (d i)|) + 1
  have hL_pos : 0 < L := by
    have hnn : 0 ≤ C * (∑ i : Fin 8, |f (d i)|) :=
      mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith
  have hsum_tendsto :
      Tendsto (fun α ↦ C * (∑ i : Fin 8, |g α (d i)|)) l (𝓝 (C * (∑ i : Fin 8, |f (d i)|))) := by
    simp_rw [Fin.sum_univ_eight]
    exact tendsto_const_nhds.mul
      ((((((((hconv _ (hd_mem 0)).abs.add (hconv _ (hd_mem 1)).abs).add
        (hconv _ (hd_mem 2)).abs).add (hconv _ (hd_mem 3)).abs).add
        (hconv _ (hd_mem 4)).abs).add (hconv _ (hd_mem 5)).abs).add
        (hconv _ (hd_mem 6)).abs).add (hconv _ (hd_mem 7)).abs)
  have hev : ∀ᶠ α in l, C * (∑ i : Fin 8, |g α (d i)|) < L :=
    hsum_tendsto.eventually (gt_mem_nhds (by dsimp [L]; linarith))
  refine ⟨L, hL_pos, ?_⟩
  filter_upwards [hev] with α hα s hs t ht
  exact (hlip (g α) s hs t ht).trans (mul_le_mul_of_nonneg_right hα.le (abs_nonneg _))

/-- If a net/filter `(g α)` of convex functions along a nontrivial filter `l` converges pointwise
on a dense subset `D ⊆ ℝ` to a function `f : ℝ → ℝ` (with no continuity assumption on `f`), then
there exists a unique convex function `F : ConvexFun` agreeing with `f` on `D` such that `g α`
converges uniformly to `F` on every compact subset `K ⊆ ℝ`. -/
theorem existsUnique_convexFun_tendstoUniformlyOn_of_dense {I : Type*} {l : Filter I} [l.NeBot]
    {D : Set ℝ} (hD : Dense D) {g : I → ConvexFun} {f : ℝ → ℝ}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ g α t) l (𝓝 (f t))) :
    ∃! F : ConvexFun,
      (∀ t ∈ D, F t = f t) ∧
        ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun α t ↦ g α t) F l K := by
  have hex : ∀ x : ℝ, ∃ y : ℝ, Tendsto (fun α ↦ g α x) l (𝓝 y) := by
    intro x
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦ ?_⟩)
    obtain ⟨L, hL_pos, hev_lip⟩ :=
      eventually_lipschitz_on_isCompact_of_dense hD (isCompact_Icc (a := x - 1) (b := x + 1)) hconv
    let δ : ℝ := min 1 (ε / (4 * L))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨q, hq_ball, hqD⟩ :=
      hD.inter_open_nonempty (Metric.ball x δ) Metric.isOpen_ball (Metric.nonempty_ball.2 hδ_pos)
    have hqx_dist : |x - q| < δ := by
      simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hq_ball
    have hq_Icc : q ∈ Icc (x - 1) (x + 1) := by
      have h1 : |x - q| < 1 := hqx_dist.trans_le (min_le_left _ _)
      rw [abs_lt] at h1
      exact ⟨by linarith, by linarith⟩
    have hx_Icc : x ∈ Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
    have hLqx : L * |x - q| < ε / 4 := by
      have h2 : |x - q| < ε / (4 * L) := hqx_dist.trans_le (min_le_right _ _)
      have hmul : L * |x - q| < L * (ε / (4 * L)) := mul_lt_mul_of_pos_left h2 hL_pos
      have hcalc : L * (ε / (4 * L)) = ε / 4 := by field_simp [hL_pos.ne']
      linarith
    have hev_q : ∀ᶠ α in l, dist (g α q) (f q) < ε / 4 :=
      Metric.tendsto_nhds.1 (hconv q hqD) (ε / 4) (by positivity)
    let S : Set I :=
      {α : I | (∀ s ∈ Icc (x - 1) (x + 1), ∀ t ∈ Icc (x - 1) (x + 1),
          |g α s - g α t| ≤ L * |s - t|) ∧ dist (g α q) (f q) < ε / 4}
    have hS : S ∈ l := hev_lip.and hev_q
    refine ⟨(fun α ↦ g α x) '' S, image_mem_map hS, ?_⟩
    rintro _ ⟨α, ⟨hα_lip, hα_q⟩, rfl⟩ _ ⟨β, ⟨hβ_lip, hβ_q⟩, rfl⟩
    have hd1 : dist (g α x) (g α q) < ε / 4 := by
      rw [Real.dist_eq]
      exact (hα_lip x hx_Icc q hq_Icc).trans_lt hLqx
    have hd2 : dist (g β q) (g β x) < ε / 4 := by
      rw [Real.dist_eq, abs_sub_comm]
      exact (hβ_lip x hx_Icc q hq_Icc).trans_lt hLqx
    have hd3 : dist (f q) (g β q) < ε / 4 := by rwa [dist_comm]
    have htri1 := dist_triangle (g α x) (g α q) (f q)
    have htri2 := dist_triangle (g α x) (f q) (g β q)
    have htri3 := dist_triangle (g α x) (g β q) (g β x)
    linarith
  let F₀ : ℝ → ℝ := fun x ↦ (hex x).choose
  have hF₀_tendsto : ∀ x : ℝ, Tendsto (fun α ↦ g α x) l (𝓝 (F₀ x)) :=
    fun x ↦ (hex x).choose_spec
  have hF₀_conv : ConvexOn ℝ Set.univ F₀ :=
    TauCeti.convexOn_of_tendsto (Eventually.of_forall fun α ↦ (g α).convexOn)
      (fun x _ ↦ hF₀_tendsto x)
  let F : ConvexFun := ⟨F₀, hF₀_conv⟩
  refine ⟨F, ⟨fun t ht ↦ tendsto_nhds_unique (hF₀_tendsto t) (hconv t ht), fun K hK ↦ ?_⟩,
    fun G ⟨hGD, _⟩ ↦ ext_of_dense hD fun t ht ↦
      (hGD t ht).trans (tendsto_nhds_unique (hF₀_tendsto t) (hconv t ht)).symm⟩
  exact Convex.tendstoUniformlyOn_of_convexOn isOpen_univ hK (subset_univ K)
    (Eventually.of_forall fun α ↦ (g α).convexOn) (fun x _ ↦ hF₀_tendsto x)

/-- If a net/filter `(g α)` of convex functions along a nontrivial filter `l` converges pointwise
on a dense subset `D ⊆ ℝ` to a continuous function `f : ℝ → ℝ`, then `f` is convex on `ℝ` and
`g α` converges uniformly to `f` on every compact subset `K ⊆ ℝ`. -/
theorem convexOn_and_tendstoUniformlyOn_of_dense_of_continuous {I : Type*} {l : Filter I}
    [l.NeBot] {D : Set ℝ} (hD : Dense D) {g : I → ConvexFun} {f : ℝ → ℝ} (hf : Continuous f)
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ g α t) l (𝓝 (f t))) :
    ConvexOn ℝ Set.univ f ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun α t ↦ g α t) f l K := by
  obtain ⟨F, ⟨hFD, hFK⟩, _⟩ := existsUnique_convexFun_tendstoUniformlyOn_of_dense hD hconv
  have hFeq : ⇑F = f := Continuous.ext_on hD F.continuous hf hFD
  exact ⟨hFeq ▸ F.convexOn, fun K hK ↦ hFeq ▸ hFK K hK⟩

/-- Pointwise convergence of convex functions `g α` to `f : ConvexFun` on a dense subset `D ⊆ ℝ`
implies uniform convergence on every compact subset `K ⊆ ℝ`. -/
theorem tendstoUniformlyOn_of_dense_tendsto {I : Type*} {l : Filter I} {D : Set ℝ} (hD : Dense D)
    {g : I → ConvexFun} {f : ConvexFun}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ g α t) l (𝓝 (f t))) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun α t ↦ g α t) f l K := by
  rcases l.eq_or_neBot with rfl | _
  · simp [TendstoUniformlyOn]
  · exact (convexOn_and_tendstoUniformlyOn_of_dense_of_continuous hD f.continuous hconv).2 K hK

/-- Pointwise convergence of convex functions `g α` to `f : ConvexFun` on a dense subset `D ⊆ ℝ`
implies convergence `g α → f` in `(ConvexFun, 𝒯)`. -/
theorem tendsto_of_dense_tendsto {I : Type*} {l : Filter I} {D : Set ℝ} (hD : Dense D)
    {g : I → ConvexFun} {f : ConvexFun}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ g α t) l (𝓝 (f t))) :
    Filter.Tendsto g l (𝓝 f) :=
  tendsto_iff_forall_eval_tendsto.2 fun t ↦
    (tendstoUniformlyOn_of_dense_tendsto hD hconv isCompact_singleton).tendsto_at (mem_singleton t)

/-- On `ConvexFun`, the topology `𝒯` of pointwise convergence coincides with the topology `𝒯_{uc}`
of uniform convergence on compacta. -/
theorem instTopologicalSpace_eq_compactOpenTopology :
    (inferInstance : TopologicalSpace ConvexFun) = compactOpenTopology := by
  refine TopologicalSpace.ext_nhds fun f ↦ le_antisymm ?_ ?_
  · change Tendsto id (𝓝 f) (@nhds ConvexFun compactOpenTopology f)
    exact tendsto_compactOpenTopology_iff.2 fun K hK ↦
      tendstoUniformlyOn_of_dense_tendsto dense_univ
        (fun t _ ↦ ((continuous_eval t).congr (eval_apply t)).tendsto f) hK
  · change Tendsto id (@nhds ConvexFun compactOpenTopology f) (𝓝 f)
    refine tendsto_iff_forall_eval_tendsto.2 fun t ↦ ?_
    exact (tendsto_compactOpenTopology_iff.1 tendsto_id {t} isCompact_singleton).tendsto_at
      (mem_singleton t)

/-- For every dense subset `D ⊆ ℝ`, the topology `𝒯(D)` of pointwise convergence on `D` coincides
with the full pointwise topology `𝒯` on `ConvexFun`. -/
theorem pointwiseOnTopology_eq_instTopologicalSpace {D : Set ℝ} (hD : Dense D) :
    pointwiseOnTopology D = (inferInstance : TopologicalSpace ConvexFun) := by
  refine TopologicalSpace.ext_nhds fun f ↦ le_antisymm ?_ ?_
  · change Tendsto id (@nhds ConvexFun (pointwiseOnTopology D) f) (𝓝 f)
    exact tendsto_of_dense_tendsto hD (tendsto_pointwiseOnTopology_iff.1 tendsto_id)
  · change Tendsto id (𝓝 f) (@nhds ConvexFun (pointwiseOnTopology D) f)
    exact tendsto_pointwiseOnTopology_iff.2 fun t _ ↦
      ((continuous_eval t).congr (eval_apply t)).tendsto f

/-- For every dense subset `D ⊆ ℝ`, the topology `𝒯(D)` of pointwise convergence on `D` coincides
with the topology `𝒯_{uc}` of uniform convergence on compacta on `ConvexFun`. -/
theorem pointwiseOnTopology_eq_compactOpenTopology {D : Set ℝ} (hD : Dense D) :
    pointwiseOnTopology D = compactOpenTopology :=
  (pointwiseOnTopology_eq_instTopologicalSpace hD).trans instTopologicalSpace_eq_compactOpenTopology

/-! ### Countable dense sequence projection `H` and second countability -/

/-- The countable sequence projection `H : ConvexFun → (ℕ → ℝ)` along `t : ℕ → ℝ`, sending `f` to
`fun i ↦ f (t i)`. -/
def denseSeqProj (t : ℕ → ℝ) (f : ConvexFun) : ℕ → ℝ := fun i ↦ f (t i)

theorem denseSeqProj_def (t : ℕ → ℝ) (f : ConvexFun) :
    denseSeqProj t f = fun i ↦ f (t i) := by rfl

@[simp, grind =]
theorem denseSeqProj_apply (t : ℕ → ℝ) (f : ConvexFun) (i : ℕ) :
    denseSeqProj t f i = f (t i) := by rfl

/-- For every sequence `t : ℕ → ℝ`, `denseSeqProj t` is continuous into the product topology on
`ℕ → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_denseSeqProj (t : ℕ → ℝ) : Continuous (denseSeqProj t) :=
  continuous_pi fun i ↦ (continuous_eval (t i)).congr (eval_apply (t i))

/-- For every sequence `t : ℕ → ℝ`, `denseSeqProj t` is `𝒞`-measurable into `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_denseSeqProj (t : ℕ → ℝ) : Measurable (denseSeqProj t) :=
  Measurable.of_eval fun i ↦ (funext (eval_apply (t i))) ▸ measurable_eval (t i)

/-- If `Set.range t` is dense in `ℝ`, the sequence projection `denseSeqProj t` is injective on
`ConvexFun`. -/
theorem denseSeqProj_injective {t : ℕ → ℝ} (hD : Dense (Set.range t)) :
    Function.Injective (denseSeqProj t) := by
  intro f g hfg
  refine ext_of_dense hD ?_
  rintro _ ⟨i, rfl⟩
  exact congr_fun hfg i

/-- If `Set.range t` is dense in `ℝ`, `denseSeqProj t : ConvexFun → (ℕ → ℝ)` is a topological
embedding. -/
theorem isEmbedding_denseSeqProj {t : ℕ → ℝ} (hD : Dense (Set.range t)) :
    Topology.IsEmbedding (denseSeqProj t) := by
  refine ⟨⟨(pointwiseOnTopology_eq_instTopologicalSpace hD).symm.trans ?_⟩,
    denseSeqProj_injective hD⟩
  rw [pointwiseOnTopology_def, iInf_subtype]
  dsimp only
  rw [iInf_range, Pi.topologicalSpace, induced_iInf]
  refine iInf_congr fun i ↦ ?_
  rw [induced_compose]
  congr 1
  ext f
  exact eval_apply (t i) f

/-- Homeomorphism between `(ConvexFun, 𝒯)` and the subspace `Set.range (denseSeqProj t) ⊆ (ℕ → ℝ)`
for any sequence `t : ℕ → ℝ` with dense range. -/
noncomputable def denseSeqHomeomorph {t : ℕ → ℝ} (hD : Dense (Set.range t)) :
    ConvexFun ≃ₜ Set.range (denseSeqProj t) :=
  (isEmbedding_denseSeqProj hD).toHomeomorph

theorem denseSeqHomeomorph_def {t : ℕ → ℝ} (hD : Dense (Set.range t)) :
    denseSeqHomeomorph hD = (isEmbedding_denseSeqProj hD).toHomeomorph := by rfl

@[simp, grind =]
theorem denseSeqHomeomorph_apply {t : ℕ → ℝ} (hD : Dense (Set.range t)) (f : ConvexFun) :
    denseSeqHomeomorph hD f = ⟨denseSeqProj t f, Set.mem_range_self f⟩ := by rfl

@[simp, grind =]
theorem denseSeqHomeomorph_symm_apply_range {t : ℕ → ℝ} (hD : Dense (Set.range t))
    (f : ConvexFun) :
    (denseSeqHomeomorph hD).symm ⟨denseSeqProj t f, Set.mem_range_self f⟩ = f :=
  (denseSeqHomeomorph hD).symm_apply_apply f

@[simp, grind =]
theorem denseSeqProj_denseSeqHomeomorph_symm {t : ℕ → ℝ} (hD : Dense (Set.range t))
    (r : Set.range (denseSeqProj t)) :
    denseSeqProj t ((denseSeqHomeomorph hD).symm r) = r.1 :=
  congr_arg Subtype.val ((denseSeqHomeomorph hD).apply_symm_apply r)

/-- Continuity of the inverse `H⁻¹ : R → ConvexFun` from the range `Set.range (denseSeqProj t)`
equipped with the subspace topology into `(ConvexFun, 𝒯)`. -/
@[continuity, fun_prop]
theorem continuous_symm_denseSeqHomeomorph {t : ℕ → ℝ} (hD : Dense (Set.range t)) :
    Continuous (denseSeqHomeomorph hD).symm :=
  (denseSeqHomeomorph hD).continuous_symm

/-- `(ConvexFun, 𝒯)` is second-countable, realized via `isEmbedding_denseSeqProj` along an
enumeration of `ℚ` in `ℝ`. -/
instance instSecondCountableTopology : SecondCountableTopology ConvexFun := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have hD : Dense (Set.range fun i : ℕ ↦ (e i : ℝ)) := by
    have hrange : (Set.range fun i : ℕ ↦ (e i : ℝ)) = Set.range ((↑) : ℚ → ℝ) :=
      he.range_comp ((↑) : ℚ → ℝ)
    rw [hrange]
    exact Rat.denseRange_cast
  exact (isEmbedding_denseSeqProj hD).secondCountableTopology

/-! ### Convex stochastic processes, Borel `σ`-algebra `ℬ(C) = 𝒞`, and process measurability -/

/-- A map `Z : Ω → ConvexFun` on a measurable space `(Ω, 𝒜)` is a convex stochastic process if
every trajectory evaluation `ω ↦ Z ω t` (`t : ℝ`) is `(𝒜, ℬ(ℝ))`-measurable. -/
def IsConvexProcess {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ConvexFun) : Prop :=
  ∀ t : ℝ, Measurable (fun ω ↦ Z ω t)

theorem isConvexProcess_def {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ConvexFun) :
    IsConvexProcess Z = ∀ t : ℝ, Measurable (fun ω ↦ Z ω t) := by rfl

@[simp, grind =]
theorem isConvexProcess_iff {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ConvexFun} :
    IsConvexProcess Z ↔ ∀ t : ℝ, Measurable (fun ω ↦ Z ω t) := Iff.rfl

/-- `Z : Ω → ConvexFun` is a convex stochastic process if and only if `Z` is `(𝒜, 𝒞)`-measurable. -/
theorem isConvexProcess_iff_measurable {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ConvexFun} :
    IsConvexProcess Z ↔ Measurable Z :=
  measurable_iff_forall_eval.symm

/-- A convex stochastic process `Z : Ω → ConvexFun` is `(𝒜, 𝒞)`-measurable. -/
theorem IsConvexProcess.measurable {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcess Z) : Measurable Z :=
  measurable_iff_forall_eval.2 hZ

/-- A map `Z : Ω → ConvexFun` is a convex stochastic process in `U ⊆ ConvexFun` if it is a convex
stochastic process and all trajectories `Z ω` lie in `U`. -/
def IsConvexProcessIn {Ω : Type*} [MeasurableSpace Ω] (U : Set ConvexFun)
    (Z : Ω → ConvexFun) : Prop :=
  IsConvexProcess Z ∧ ∀ ω : Ω, Z ω ∈ U

theorem isConvexProcessIn_def {Ω : Type*} [MeasurableSpace Ω] (U : Set ConvexFun)
    (Z : Ω → ConvexFun) :
    IsConvexProcessIn U Z = (IsConvexProcess Z ∧ ∀ ω : Ω, Z ω ∈ U) := by rfl

@[simp, grind =]
theorem isConvexProcessIn_iff {Ω : Type*} [MeasurableSpace Ω] {U : Set ConvexFun}
    {Z : Ω → ConvexFun} :
    IsConvexProcessIn U Z ↔ IsConvexProcess Z ∧ ∀ ω : Ω, Z ω ∈ U := Iff.rfl

/-- Canonical restriction of a convex stochastic process `Z` in `U` to a `U`-valued map `Ω → U`. -/
def IsConvexProcessIn.toSubtype {Ω : Type*} [MeasurableSpace Ω] {U : Set ConvexFun}
    {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn U Z) (ω : Ω) : U :=
  ⟨Z ω, (isConvexProcessIn_iff.1 hZ).2 ω⟩

theorem IsConvexProcessIn.toSubtype_def {Ω : Type*} [MeasurableSpace Ω] {U : Set ConvexFun}
    {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn U Z) (ω : Ω) :
    hZ.toSubtype ω = ⟨Z ω, (isConvexProcessIn_iff.1 hZ).2 ω⟩ := by rfl

@[simp, grind =]
theorem IsConvexProcessIn.coe_toSubtype {Ω : Type*} [MeasurableSpace Ω] {U : Set ConvexFun}
    {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn U Z) (ω : Ω) :
    (hZ.toSubtype ω).1 = Z ω := by rfl

/-- For a subtype-valued map `Z : Ω → U`, `(fun ω ↦ (Z ω).1)` is a convex stochastic process iff
every coordinate `ω ↦ (Z ω).1 t` (`t : ℝ`) is measurable. -/
theorem isConvexProcess_subtype_coe {Ω : Type*} [MeasurableSpace Ω] {U : Set ConvexFun}
    {Z : Ω → U} :
    IsConvexProcess (fun ω ↦ (Z ω).1) ↔ ∀ t : ℝ, Measurable (fun ω ↦ (Z ω).1 t) :=
  Iff.rfl

/-- The Borel `σ`-algebra `ℬ(C) = σ(𝒯)` of pointwise convergence coincides with the Borel
`σ`-algebra `ℬ_{uc}(C) = σ(𝒯_{uc})` of uniform convergence on compacta. -/
theorem borel_eq_borel_compactOpenTopology :
    @borel ConvexFun inferInstance = @borel ConvexFun compactOpenTopology := by
  rw [instTopologicalSpace_eq_compactOpenTopology]

/-- The Borel `σ`-algebra `ℬ(C)` on `ConvexFun` coincides with the cylinder `σ`-algebra
`𝒞 = σ(π_t : t ∈ ℝ)`. -/
theorem borel_eq_instMeasurableSpace :
    borel ConvexFun = (inferInstance : MeasurableSpace ConvexFun) := by
  rw [borel_eq_borel_compactOpenTopology, compactOpenTopology_def, borel_comap,
    ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
    measurableSpace_eq_comap_coeFn]
  change _ = MeasurableSpace.comap (DFunLike.coe : ConvexFun → ℝ → ℝ) MeasurableSpace.pi
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp, BorelSpace.measurable_eq (α := ℝ)]
  rfl

/-- `(ConvexFun, 𝒯, 𝒞)` is a `BorelSpace`: its cylinder `σ`-algebra `𝒞` equals `borel ConvexFun`. -/
instance instBorelSpace : BorelSpace ConvexFun := ⟨borel_eq_instMeasurableSpace.symm⟩

/-- On every subset `U ⊆ ConvexFun`, the subspace Borel `σ`-algebra `ℬ(U) = σ(𝒯_U)` coincides
with the trace cylinder `σ`-algebra `𝒞_U`. -/
theorem subtype_borel_eq_measurableSpace (U : Set ConvexFun) :
    borel U = (inferInstance : MeasurableSpace U) :=
  BorelSpace.measurable_eq.symm

/-- Every convex stochastic process `Z : Ω → ConvexFun` is `(𝒜, ℬ(C))`-measurable. -/
theorem measurable_borel_of_isConvexProcess {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcess Z) :
    Measurable[_, borel ConvexFun] Z :=
  borel_eq_instMeasurableSpace ▸ hZ.measurable

/-- Every convex stochastic process `Z` in `U ⊆ ConvexFun` induces an `(𝒜, ℬ(U))`-measurable map
`hZ.toSubtype : Ω → U`. -/
theorem measurable_borel_subtype_of_isConvexProcessIn {Ω : Type*} [MeasurableSpace Ω]
    {U : Set ConvexFun} {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn U Z) :
    Measurable[_, borel U] hZ.toSubtype :=
  (subtype_borel_eq_measurableSpace U) ▸ (isConvexProcessIn_iff.1 hZ).1.measurable.subtype_mk

/-- Every convex stochastic process `Z` in `U ⊆ ConvexFun` induces a `(𝒜, 𝒞_U)`-measurable map
`hZ.toSubtype : Ω → U`. -/
theorem IsConvexProcessIn.measurable_toSubtype {Ω : Type*} [MeasurableSpace Ω]
    {U : Set ConvexFun} {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn U Z) :
    Measurable hZ.toSubtype :=
  (isConvexProcessIn_iff.1 hZ).1.measurable.subtype_mk

/-- A subtype-valued family `Z : Ω → U` (`U ⊆ ConvexFun`) is measurable if every trajectory
evaluation `ω ↦ (Z ω).1 t` (`t : ℝ`) is measurable. -/
theorem measurable_subtype_of_forall_eval {Ω : Type*} [MeasurableSpace Ω] {U : Set ConvexFun}
    {Z : Ω → U} (hZ : ∀ t : ℝ, Measurable (fun ω ↦ (Z ω).1 t)) :
    Measurable Z :=
  (measurable_iff_forall_eval.2 hZ).subtype_mk

/-- A subtype-valued family `Z : Ω → U` (`U ⊆ ConvexFun`) is measurable if and only if every
trajectory evaluation `ω ↦ (Z ω).1 t` (`t : ℝ`) is measurable. -/
theorem measurable_subtype_iff_forall_eval {Ω : Type*} [MeasurableSpace Ω] {U : Set ConvexFun}
    {Z : Ω → U} :
    Measurable Z ↔ ∀ t : ℝ, Measurable (fun ω ↦ (Z ω).1 t) :=
  ⟨fun hZ t ↦ by
    simpa only [Function.comp_def, eval_apply] using
      (measurable_eval t).comp (measurable_subtype_coe.comp hZ),
    measurable_subtype_of_forall_eval⟩

end ConvexFun

end Papers.arxiv_2306_08358
