module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henry-Louis de Kergorlay and Desmond John Higham, "Connectivity of Random Geometric Hypergraphs",
arXiv:2309.09305 (v1), https://arxiv.org/abs/2309.09305. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2309_09305.CoverageLemmas

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Connectivity Theorem for Random Geometric Hypergraphs

This module formalizes Theorem 1 (`\label{thm:conn}`) of de Kergorlay and Higham,
*Connectivity of Random Geometric Hypergraphs* (`arXiv:2309.09305v1`), establishing both asymptotic
connectivity in probability and almost-sure eventual connectivity for the random geometric bipartite
graph `SimpleGraph.geomBipartiteGraph` and its induced geometric hypergraph
`Hypergraph.geomInducedHypergraph` at threshold radius $2 r_n$ on a connected bounded Lipschitz
domain $D \subseteq \mathbb{R}^d$ ($d > 0$).

We also construct joint non-vacuity witnesses on the open Euclidean unit ball $B(0, 1) \subset
\mathbb{R}^d$ for every $d > 0$ and specialize them to $d = 2, 4, 10$, matching the computational
regimes from Section 2.

## Main declarations

- `ProbabilityTheory.isLocallyFiniteMeasure_densityMeasure_of_bdd`: local finiteness of
  `densityMeasure D f` for bounded measurable domains and bounded-above densities.
- **Asymptotic connectivity in probability (Theorem 1, Part 1)**:
  - `ProbabilityTheory.asymptotic_connectivity_of_hasLipschitzBoundary`: fixed-parameter version for
    `HasLipschitzBoundary r₀ M D`.
  - `ProbabilityTheory.asymptotic_connectivity`: domain-level existential version on
    `IsBoundedLipschitzDomain D` with constant $C > 0$ depending only on $D$ and $d$.
  - `ProbabilityTheory.asymptotic_connectivity_of_ratio`: ratio-assumption version assuming
    $n_1 + n_2 = n$ and $c_1 n_2 \le n_1 \le c_2 n_2$.
- **Non-asymptotic / almost-sure eventual connectivity (Theorem 1, Part 2)**:
  - `ProbabilityTheory.nonasymptotic_connectivity_of_hasLipschitzBoundary`: fixed-parameter version
    over arbitrary coupled probability spaces $(\Omega, P)$.
  - `ProbabilityTheory.nonasymptotic_connectivity`: domain-level existential version on
    `IsBoundedLipschitzDomain D`.
  - `ProbabilityTheory.nonasymptotic_connectivity_of_ratio`: ratio-assumption version.
  - `ProbabilityTheory.nonasymptotic_connectivity_infinitePi`: canonical product-space
    specialization on `Measure.infinitePi`.
- **Joint intended-domain non-vacuity witnesses**:
  - `ProbabilityTheory.exists_joint_connectivity_ball`: unit-ball witness in all dimensions
    $d > 0$ satisfying all hypotheses and conclusions of both parts of Theorem 1.
  - `ProbabilityTheory.isLocallyFiniteMeasure_densityMeasure_ball_const`: local finiteness for the
    uniform density measure on $B(0, 1)$.
  - `ProbabilityTheory.joint_connectivity_ball_2d`,
    `ProbabilityTheory.joint_connectivity_ball_4d`,
    `ProbabilityTheory.joint_connectivity_ball_10d`: specializations to $d = 2, 4, 10$.

## Source correspondence

- `RandomGeomHypergraph.tex` (`arXiv:2309.09305v1`):
  - Section 3, Theorem 1 (`\label{thm:conn}`, lines 458–481) and ratio setup (lines 359–370):
    `ProbabilityTheory.asymptotic_connectivity_of_hasLipschitzBoundary`,
    `ProbabilityTheory.asymptotic_connectivity`,
    `ProbabilityTheory.asymptotic_connectivity_of_ratio`,
    `ProbabilityTheory.nonasymptotic_connectivity_of_hasLipschitzBoundary`,
    `ProbabilityTheory.nonasymptotic_connectivity`,
    `ProbabilityTheory.nonasymptotic_connectivity_of_ratio`,
    `ProbabilityTheory.nonasymptotic_connectivity_infinitePi`.
  - Section 2, computational regimes (`\label{fig:d2}`, `\label{fig:4d}`, `\label{fig:10d}`,
    lines 269–330): `ProbabilityTheory.exists_joint_connectivity_ball`,
    `ProbabilityTheory.joint_connectivity_ball_2d`,
    `ProbabilityTheory.joint_connectivity_ball_4d`,
    `ProbabilityTheory.joint_connectivity_ball_10d`.

-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09305

namespace ProbabilityTheory

open _root_.ProbabilityTheory
open MeasureTheory

/-- A density measure on a bounded measurable domain with bounded-above density is locally
finite. -/
theorem isLocallyFiniteMeasure_densityMeasure_of_bdd {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_bdd : BddAbove (f '' D)) :
    IsLocallyFiniteMeasure (densityMeasure D f) := by
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨R, hR⟩ := hDb.subset_closedBall 0
  have hD_lt : volume D < ⊤ := (measure_mono hR).trans_lt measure_closedBall_lt_top
  have hfin : ∫⁻ x in D, ENNReal.ofReal (f x) ≠ ⊤ := by
    have hle : ∫⁻ x in D, ENNReal.ofReal (f x) ≤ ∫⁻ _ in D, ENNReal.ofReal (max M 0) :=
      setLIntegral_mono_ae' hDm
        (ae_of_all _ fun x hx ↦
          ENNReal.ofReal_le_ofReal ((hM ⟨x, hx, rfl⟩).trans (le_max_left M 0)))
    have hconst : ∫⁻ _ in D, ENNReal.ofReal (max M 0) < ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD_lt
    exact (hle.trans_lt hconst).ne
  have : IsFiniteMeasure (densityMeasure D f) := isFiniteMeasure_densityMeasure D f hfin
  infer_instance

private lemma eventually_r_div_le_lipCoverMaxWidth_of_hasLipschitzBoundary {d : ℕ} {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hL : HasLipschitzBoundary r₀ M D) {r : ℕ → ℝ}
    (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, r n / lipCoverConst M d ≤ lipCoverMaxWidth r₀ M d := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, _⟩
  have hC_pos : 0 < lipCoverConst M d := lipCoverConst_pos hM.le d
  have hW_pos : 0 < lipCoverMaxWidth r₀ M d := lipCoverMaxWidth_pos hr₀ hM.le d
  have hCW_pos : 0 < lipCoverConst M d * lipCoverMaxWidth r₀ M d := mul_pos hC_pos hW_pos
  filter_upwards [hr_lim.eventually (gt_mem_nhds hCW_pos)] with n hn
  exact (div_le_iff₀ hC_pos).mpr (by linarith)

private lemma connected_and_isConnected_of_repCell_hit {d : ℕ} {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) (hDb : Bornology.IsBounded D)
    (hconn : IsConnected D) (hL : HasLipschitzBoundary r₀ M D) {r : ℝ} (hr : 0 < r)
    (hr_max : r / lipCoverConst M d ≤ lipCoverMaxWidth r₀ M d)
    {ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))} (h1_sub : ω₁.pts ⊆ D) (h2_sub : ω₂.pts ⊆ D)
    (h1_hit : ∀ i ∈ interiorCubeFinset D (r / lipCoverConst M d),
      (ω₁.pts ∩ repCell D (r / lipCoverConst M d)
        (lipCellRadius M d (r / lipCoverConst M d)) i).Nonempty)
    (h2_hit : ∀ i ∈ interiorCubeFinset D (r / lipCoverConst M d),
      (ω₂.pts ∩ repCell D (r / lipCoverConst M d)
        (lipCellRadius M d (r / lipCoverConst M d)) i).Nonempty) :
    (SimpleGraph.geomBipartiteGraph ω₁.pts ω₂.pts (2 * r)).Connected ∧
      (Hypergraph.geomInducedHypergraph ω₁.pts ω₂.pts (2 * r)).IsConnected := by
  rcases exists_repCell_cover_of_hasLipschitzBoundary hd hDb hconn hL hr hr_max with
    ⟨hS_ne, _, hcov, hdiam, hG_conn, _, _⟩
  have hconnG : (SimpleGraph.geomBipartiteGraph ω₁.pts ω₂.pts (2 * r)).Connected :=
    SimpleGraph.connected_bipartite_of_cell_cover
      (SimpleGraph.geomBipartiteGraph ω₁.pts ω₂.pts (2 * r))
      hS_ne hcov.symm.subset hdiam hG_conn h1_sub h2_sub
      (fun a b hab ↦ SimpleGraph.geomBipartiteGraph_adj_inl_inr.mpr hab)
      (fun i hi ↦ ⟨h1_hit i hi, h2_hit i hi⟩)
  obtain ⟨i₀, hi₀⟩ := hS_ne
  obtain ⟨x₀, hx₀, _⟩ := h1_hit i₀ hi₀
  have hconnH : (Hypergraph.geomInducedHypergraph ω₁.pts ω₂.pts (2 * r)).IsConnected :=
    Hypergraph.isConnected_geomInducedHypergraph_of_connected_geomBipartiteGraph hconnG ⟨⟨x₀, hx₀⟩⟩
  exact ⟨hconnG, hconnH⟩

private lemma poissonConfigMeasure_real_inter_subset_eq {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (z : ℝ≥0) [IsFiniteMeasure (densityMeasure D f)]
    (H : Set (PointConfig (EuclideanSpace ℝ (Fin d)))) :
    (poissonConfigMeasure z (densityMeasure D f)).real
        (H ∩ {ω : PointConfig (EuclideanSpace ℝ (Fin d)) | ω.pts ⊆ D}) =
      (poissonConfigMeasure z (densityMeasure D f)).real H := by
  have hnull : NullSingletonClass (densityMeasure D f) := nullSingletonClass_densityMeasure hd D f
  have hae := ae_pts_subset_of_measure_compl_eq_zero z (densityMeasure D f) hDm
    (densityMeasure_compl_eq_zero hDm f)
  have hset_ae :
      (H ∩ {ω : PointConfig (EuclideanSpace ℝ (Fin d)) | ω.pts ⊆ D} : Set _) =ᵐ[
        poissonConfigMeasure z (densityMeasure D f)] H := by
    filter_upwards [hae] with ω hω
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  rw [Measure.real_def, Measure.real_def, measure_congr hset_ae]

private lemma eventually_ge_div_of_ratio {c₁ c₂ K : ℝ} {n₁ n₂ : ℕ → ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK_ge : max (1 + c₂) (1 + c₁⁻¹) ≤ K)
    (hn_sum : ∀ᶠ n : ℕ in atTop, n₁ n + n₂ n = n)
    (hn_ratio : ∀ᶠ n : ℕ in atTop,
      c₁ * (n₂ n : ℝ) ≤ (n₁ n : ℝ) ∧ (n₁ n : ℝ) ≤ c₂ * (n₂ n : ℝ)) :
    0 < K ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₁ n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₂ n : ℝ)) := by
  have hK_pos : 0 < K := by linarith [le_max_left (1 + c₂) (1 + c₁⁻¹)]
  refine ⟨hK_pos, ?_, ?_⟩
  · filter_upwards [hn_sum, hn_ratio] with n hsum hrat
    have hsum_r : (n : ℝ) = (n₁ n : ℝ) + (n₂ n : ℝ) := by exact_mod_cast hsum.symm
    have hn₂_le : (n₂ n : ℝ) ≤ c₁⁻¹ * (n₁ n : ℝ) := by
      have h1 : (n₂ n : ℝ) ≤ (n₁ n : ℝ) / c₁ := (le_div_iff₀ hc₁).mpr (by linarith [hrat.1])
      simpa [div_eq_mul_inv, mul_comm] using h1
    have hK_right : 1 + c₁⁻¹ ≤ K := (le_max_right (1 + c₂) (1 + c₁⁻¹)).trans hK_ge
    have hn₁_nn : 0 ≤ (n₁ n : ℝ) := Nat.cast_nonneg _
    have hn_le : (n : ℝ) ≤ K * (n₁ n : ℝ) := by
      calc (n : ℝ) = (n₁ n : ℝ) + (n₂ n : ℝ) := hsum_r
        _ ≤ (n₁ n : ℝ) + c₁⁻¹ * (n₁ n : ℝ) := by linarith
        _ = (1 + c₁⁻¹) * (n₁ n : ℝ) := by ring
        _ ≤ K * (n₁ n : ℝ) := mul_le_mul_of_nonneg_right hK_right hn₁_nn
    exact (div_le_iff₀ hK_pos).mpr (by linarith)
  · filter_upwards [hn_sum, hn_ratio] with n hsum hrat
    have hsum_r : (n : ℝ) = (n₁ n : ℝ) + (n₂ n : ℝ) := by exact_mod_cast hsum.symm
    have hK_left : 1 + c₂ ≤ K := (le_max_left (1 + c₂) (1 + c₁⁻¹)).trans hK_ge
    have hn₂_nn : 0 ≤ (n₂ n : ℝ) := Nat.cast_nonneg _
    have hn_le : (n : ℝ) ≤ K * (n₂ n : ℝ) := by
      calc (n : ℝ) = (n₁ n : ℝ) + (n₂ n : ℝ) := hsum_r
        _ ≤ c₂ * (n₂ n : ℝ) + (n₂ n : ℝ) := by linarith [hrat.2]
        _ = (1 + c₂) * (n₂ n : ℝ) := by ring
        _ ≤ K * (n₂ n : ℝ) := mul_le_mul_of_nonneg_right hK_left hn₂_nn
    exact (div_le_iff₀ hK_pos).mpr (by linarith)

/-! ### 1. Theorem 1, Part 1: Asymptotic Connectivity in Probability -/

/-- **Asymptotic connectivity in probability (fixed-parameter version)**:
on a connected bounded domain `D ⊆ EuclideanSpace ℝ (Fin d)` (`d > 0`) with
`HasLipschitzBoundary r₀ M D`, if `f` is a continuous bounded probability density uniformly bounded
below by `f_min > 0`, `n₁ n ≥ n / K`, `n₂ n ≥ n / K`, `r n → 0` positively, `w n → ∞`, and
`n * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥ log n - log (log n) + w n`, then under
`randomGeomHypergraphLaw (n₁ n) (n₂ n) (densityMeasure D f)` the probabilities of simultaneous
connectedness of the bipartite graph and induced hypergraph at threshold `2 * r n`, as well as each
individually, converge to `1` as `n → ∞`. -/
theorem asymptotic_connectivity_of_hasLipschitzBoundary {d : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hconn : IsConnected D)
    (hL : HasLipschitzBoundary r₀ M D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K : ℝ}
    {n₁ n₂ : ℕ → ℕ} {r w : ℕ → ℝ} (hf_cont : ContinuousOn f D) (hf_bdd : BddAbove (f '' D))
    (hf_one : ∫ x in D, f x = 1) (hf_min_pos : 0 < f_min) (hf_min_le : ∀ x ∈ D, f_min ≤ f x)
    (hK_pos : 0 < K) (hn₁_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₁ n : ℝ))
    (hn₂_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₂ n : ℝ))
    (hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hw_lim : Tendsto w atTop atTop)
    (hr_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥
        Real.log n - Real.log (Real.log n) + w n) :
    Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
      {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
        (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r n)).Connected ∧
        (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r n)).IsConnected})
      atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
      {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
        (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r n)).Connected})
      atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
      {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
        (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r n)).IsConnected})
      atTop (𝓝 1) := by
  have hprob : IsProbabilityMeasure (densityMeasure D f) :=
    isProbabilityMeasure_densityMeasure_of_continuousOn_bdd
      hL.isOpen hDb hf_cont hf_bdd hf_min_pos hf_min_le hf_one
  have hm₁ : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (((n₁ n : ℕ) : ℝ≥0) : ℝ) := by
    simpa using hn₁_ge
  have hm₂ : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (((n₂ n : ℕ) : ℝ≥0) : ℝ) := by
    simpa using hn₂_ge
  have hcov₁ := (asymptotic_coverage_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd hf_one
    hf_min_pos hf_min_le hK_pos hm₁ hr_pos hr_lim hw_lim hr_lb).1
  have hcov₂ := (asymptotic_coverage_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd hf_one
    hf_min_pos hf_min_le hK_pos hm₂ hr_pos hr_lim hw_lim hr_lb).1
  let H : ℕ → Set (PointConfig (EuclideanSpace ℝ (Fin d))) := fun n ↦
    {ω | ∀ i ∈ interiorCubeFinset D (r n / lipCoverConst M d),
      (ω.pts ∩ repCell D (r n / lipCoverConst M d)
        (lipCellRadius M d (r n / lipCoverConst M d)) i).Nonempty}
  let A_sub : Set (PointConfig (EuclideanSpace ℝ (Fin d))) := {ω | ω.pts ⊆ D}
  let G : ℕ → Set (PointConfig (EuclideanSpace ℝ (Fin d))) := fun n ↦ H n ∩ A_sub
  have hprod_lim : Tendsto (fun n ↦
      (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
        (G n ×ˢ G n)) atTop (𝓝 1) := by
    have heq : (fun n ↦
        (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
          (G n ×ˢ G n)) =
        fun n ↦
          (poissonConfigMeasure (n₁ n) (densityMeasure D f)).real (H n) *
            (poissonConfigMeasure (n₂ n) (densityMeasure D f)).real (H n) := by
      funext n
      rw [randomGeomHypergraphLaw_def, measureReal_prod_prod]
      dsimp only [G]
      rw [poissonConfigMeasure_real_inter_subset_eq hd hL.isOpen.measurableSet (n₁ n) (H n),
        poissonConfigMeasure_real_inter_subset_eq hd hL.isOpen.measurableSet (n₂ n) (H n)]
    rw [heq]
    simpa using hcov₁.mul hcov₂
  have h_sub_ev : ∀ᶠ n in atTop,
      (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
        (G n ×ˢ G n) ≤
      (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
        {p | (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r n)).Connected ∧
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r n)).IsConnected} := by
    filter_upwards [hr_pos,
      eventually_r_div_le_lipCoverMaxWidth_of_hasLipschitzBoundary hL hr_lim] with n hrn hr_max
    refine measureReal_mono (fun p ⟨⟨h1_hit, h1_sub⟩, ⟨h2_hit, h2_sub⟩⟩ ↦ ?_)
      (measure_ne_top _ _)
    exact connected_and_isConnected_of_repCell_hit hd hDb hconn hL hrn hr_max
      h1_sub h2_sub h1_hit h2_hit
  have hboth : Tendsto (fun n ↦
      (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
        {p | (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r n)).Connected ∧
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r n)).IsConnected})
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_lim tendsto_const_nhds h_sub_ev
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
  have hG_lim : Tendsto (fun n ↦
      (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
        {p | (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r n)).Connected})
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hboth tendsto_const_nhds
      (Eventually.of_forall fun n ↦ measureReal_mono (fun _ h ↦ h.1) (measure_ne_top _ _))
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
  have hH_lim : Tendsto (fun n ↦
      (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)).real
        {p | (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r n)).IsConnected})
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hboth tendsto_const_nhds
      (Eventually.of_forall fun n ↦ measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _))
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
  exact ⟨hboth, hG_lim, hH_lim⟩

/-- **Asymptotic connectivity in probability (domain-level existential version)**:
for every connected bounded Lipschitz domain `D ⊆ EuclideanSpace ℝ (Fin d)` (`d > 0`),
there exists a constant `C > 0` depending only on `D` and `d` such that under the asymptotic
density and radius lower bound `n * (f_min / (K * C ^ d)) * r n ^ d ≥ log n - log (log n) + w n`
(`w n → ∞`), the bipartite graph and induced hypergraph at threshold `2 * r n` are connected with
probability tending to `1` as `n → ∞`. -/
theorem asymptotic_connectivity {d : ℕ} (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K : ℝ}
      {n₁ n₂ : ℕ → ℕ} {r w : ℕ → ℝ},
      ContinuousOn f D → (hf_bdd : BddAbove (f '' D)) → ∫ x in D, f x = 1 →
      0 < f_min → (∀ x ∈ D, f_min ≤ f x) → 0 < K →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₁ n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₂ n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, 0 < r n) → Tendsto r atTop (𝓝 0) → Tendsto w atTop atTop →
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (f_min / (K * C ^ d)) * r n ^ d ≥
          Real.log n - Real.log (Real.log n) + w n) →
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_of_bdd
            hD.isOpen.measurableSet (isBoundedLipschitzDomain_iff.mp hD).1 hf_bdd)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r n)).Connected ∧
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r n)).IsConnected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_of_bdd
            hD.isOpen.measurableSet (isBoundedLipschitzDomain_iff.mp hD).1 hf_bdd)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r n)).Connected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_of_bdd
            hD.isOpen.measurableSet (isBoundedLipschitzDomain_iff.mp hD).1 hf_bdd)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r n)).IsConnected})
        atTop (𝓝 1) := by
  rcases isBoundedLipschitzDomain_iff.mp hD with ⟨hDb, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, _, hM, _, _⟩
  refine ⟨lipCoverConst M d, lipCoverConst_pos hM.le d, ?_⟩
  intro f f_min K n₁ n₂ r w hf_cont hf_bdd hf_one hf_min_pos hf_min_le hK_pos hn₁_ge hn₂_ge
    hr_pos hr_lim hw_lim hr_lb
  exact asymptotic_connectivity_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd hf_one
    hf_min_pos hf_min_le hK_pos hn₁_ge hn₂_ge hr_pos hr_lim hw_lim hr_lb

/-- **Asymptotic connectivity in probability (ratio-bounded version)**:
formulation assuming `n₁ n + n₂ n = n` and the ratio bounds `c₁ * n₂ n ≤ n₁ n ≤ c₂ * n₂ n` with
`max (1 + c₂) (1 + c₁⁻¹) ≤ K`. -/
theorem asymptotic_connectivity_of_ratio {d : ℕ} (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min c₁ c₂ K : ℝ}
      {n₁ n₂ : ℕ → ℕ} {r w : ℕ → ℝ},
      ContinuousOn f D → (hf_bdd : BddAbove (f '' D)) → ∫ x in D, f x = 1 →
      0 < f_min → (∀ x ∈ D, f_min ≤ f x) →
      0 < c₁ → 0 < c₂ → max (1 + c₂) (1 + c₁⁻¹) ≤ K →
      (∀ᶠ n : ℕ in atTop, n₁ n + n₂ n = n) →
      (∀ᶠ n : ℕ in atTop,
        c₁ * (n₂ n : ℝ) ≤ (n₁ n : ℝ) ∧ (n₁ n : ℝ) ≤ c₂ * (n₂ n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, 0 < r n) → Tendsto r atTop (𝓝 0) → Tendsto w atTop atTop →
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (f_min / (K * C ^ d)) * r n ^ d ≥
          Real.log n - Real.log (Real.log n) + w n) →
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_of_bdd
            hD.isOpen.measurableSet (isBoundedLipschitzDomain_iff.mp hD).1 hf_bdd)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r n)).Connected ∧
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r n)).IsConnected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_of_bdd
            hD.isOpen.measurableSet (isBoundedLipschitzDomain_iff.mp hD).1 hf_bdd)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r n)).Connected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_of_bdd
            hD.isOpen.measurableSet (isBoundedLipschitzDomain_iff.mp hD).1 hf_bdd)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r n)).IsConnected})
        atTop (𝓝 1) := by
  obtain ⟨C, hC_pos, hconn_thm⟩ := asymptotic_connectivity hd hD hconn
  refine ⟨C, hC_pos, ?_⟩
  intro f f_min c₁ c₂ K n₁ n₂ r w hf_cont hf_bdd hf_one hf_min_pos hf_min_le hc₁ hc₂ hK_ge
    hn_sum hn_ratio hr_pos hr_lim hw_lim hr_lb
  obtain ⟨hK_pos, hn₁_ge, hn₂_ge⟩ := eventually_ge_div_of_ratio hc₁ hc₂ hK_ge hn_sum hn_ratio
  exact hconn_thm hf_cont hf_bdd hf_one hf_min_pos hf_min_le hK_pos hn₁_ge hn₂_ge hr_pos hr_lim
    hw_lim hr_lb

/-! ### 2. Theorem 1, Part 2: Non-Asymptotic / Almost-Sure Eventual Connectivity -/

/-- **Non-asymptotic almost-sure connectivity (fixed-parameter version)**:
on a connected bounded domain `D ⊆ EuclideanSpace ℝ (Fin d)` (`d > 0`) with
`HasLipschitzBoundary r₀ M D`, under the stronger radius lower bound
`n * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥ 2 * log n + ε * log (log n)` (`ε > 0`),
on any probability space `(Ω, P)` carrying coupled configuration pairs `X n` with law
`randomGeomHypergraphLaw (n₁ n) (n₂ n) (densityMeasure D f)`, almost surely there exists `N` such
that for all `n ≥ N` both the bipartite graph `geomBipartiteGraph` and the induced hypergraph
`geomInducedHypergraph` at threshold `2 * r n` are connected. -/
theorem nonasymptotic_connectivity_of_hasLipschitzBoundary {d : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hconn : IsConnected D)
    (hL : HasLipschitzBoundary r₀ M D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K ε : ℝ}
    {n₁ n₂ : ℕ → ℕ} {r : ℕ → ℝ} (hf_cont : ContinuousOn f D) (hf_bdd : BddAbove (f '' D))
    (hf_one : ∫ x in D, f x = 1) (hf_min_pos : 0 < f_min) (hf_min_le : ∀ x ∈ D, f_min ≤ f x)
    (hK_pos : 0 < K) (hε_pos : 0 < ε)
    (hn₁_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₁ n : ℝ))
    (hn₂_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₂ n : ℝ))
    (hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hr_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥
        2 * Real.log n + ε * Real.log (Real.log n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → PointConfig (EuclideanSpace ℝ (Fin d)) ×
      PointConfig (EuclideanSpace ℝ (Fin d))}
    (hX : ∀ n, HasLaw (X n) (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
      (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)) P) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
      (SimpleGraph.geomBipartiteGraph (X n ω).1.pts (X n ω).2.pts (2 * r n)).Connected ∧
      (Hypergraph.geomInducedHypergraph (X n ω).1.pts (X n ω).2.pts (2 * r n)).IsConnected := by
  have hprob : IsProbabilityMeasure (densityMeasure D f) :=
    isProbabilityMeasure_densityMeasure_of_continuousOn_bdd
      hL.isOpen hDb hf_cont hf_bdd hf_min_pos hf_min_le hf_one
  have hloc : IsLocallyFiniteMeasure (densityMeasure D f) :=
    isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd
  have hnull : NullSingletonClass (densityMeasure D f) := nullSingletonClass_densityMeasure hd D f
  have hm₁ : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (((n₁ n : ℕ) : ℝ≥0) : ℝ) := by
    simpa using hn₁_ge
  have hm₂ : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (((n₂ n : ℕ) : ℝ≥0) : ℝ) := by
    simpa using hn₂_ge
  have hX₁ : ∀ n, HasLaw (fun ω ↦ (X n ω).1)
      (poissonConfigMeasure (n₁ n) (densityMeasure D f)) P := fun n ↦ by
    have hfst : HasLaw Prod.fst (poissonConfigMeasure (n₁ n) (densityMeasure D f))
        (randomGeomHypergraphLaw (n₁ n) (n₂ n) (densityMeasure D f)) :=
      { aemeasurable := measurable_fst.aemeasurable
        map_eq := by
          rw [randomGeomHypergraphLaw_def]
          exact Measure.fst_prod }
    exact hfst.fun_comp (hX n)
  have hX₂ : ∀ n, HasLaw (fun ω ↦ (X n ω).2)
      (poissonConfigMeasure (n₂ n) (densityMeasure D f)) P := fun n ↦ by
    have hsnd : HasLaw Prod.snd (poissonConfigMeasure (n₂ n) (densityMeasure D f))
        (randomGeomHypergraphLaw (n₁ n) (n₂ n) (densityMeasure D f)) :=
      { aemeasurable := measurable_snd.aemeasurable
        map_eq := by
          rw [randomGeomHypergraphLaw_def]
          exact Measure.snd_prod }
    exact hsnd.fun_comp (hX n)
  have hae₁ := nonasymptotic_coverage_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd hf_one
    hf_min_pos hf_min_le hK_pos hε_pos hm₁ hr_pos hr_lim hr_lb hX₁
  have hae₂ := nonasymptotic_coverage_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd hf_one
    hf_min_pos hf_min_le hK_pos hε_pos hm₂ hr_pos hr_lim hr_lb hX₂
  have hpred_meas : Measurable
      (fun p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) ↦
        p.1.pts ⊆ D ∧ p.2.pts ⊆ D) :=
    measurableSet_setOfPred.mp
      ((measurable_fst (measurableSet_pts_subset_of_isOpen hL.isOpen)).inter
        (measurable_snd (measurableSet_pts_subset_of_isOpen hL.isOpen)))
  have hae_sub : ∀ᵐ ω ∂P, ∀ n : ℕ, (X n ω).1.pts ⊆ D ∧ (X n ω).2.pts ⊆ D := by
    rw [ae_all_iff]
    intro n
    rw [(hX n).ae_iff hpred_meas]
    exact ae_pts_subset_randomGeomHypergraphLaw (n₁ n) (n₂ n) (densityMeasure D f)
      hL.isOpen.measurableSet (densityMeasure_compl_eq_zero hL.isOpen.measurableSet f)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hr_pos.and (eventually_r_div_le_lipCoverMaxWidth_of_hasLipschitzBoundary hL hr_lim))
  filter_upwards [hae₁, hae₂, hae_sub] with ω hω₁ hω₂ hω_sub
  rcases hω₁ with ⟨N₁, hN₁⟩
  rcases hω₂ with ⟨N₂, hN₂⟩
  refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  obtain ⟨hrn, hr_max⟩ := hN₀ n ((le_max_left N₀ (max N₁ N₂)).trans hn)
  have h1_hit := (hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right N₀ _).trans hn))).1
  have h2_hit := (hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right N₀ _).trans hn))).1
  exact connected_and_isConnected_of_repCell_hit hd hDb hconn hL hrn hr_max
    (hω_sub n).1 (hω_sub n).2 h1_hit h2_hit

/-- **Non-asymptotic almost-sure connectivity (domain-level existential version)**:
for every connected bounded Lipschitz domain `D ⊆ EuclideanSpace ℝ (Fin d)` (`d > 0`), there
exists `C > 0` depending only on `D` and `d` such that on any probability space `(Ω, P)` carrying
coupled configurations `X n` with law `randomGeomHypergraphLaw (n₁ n) (n₂ n) (densityMeasure D f)`
satisfying `n * (f_min / (K * C ^ d)) * r n ^ d ≥ 2 * log n + ε * log (log n)` (`ε > 0`), almost
surely the bipartite graph and induced hypergraph at threshold `2 * r n` are eventually
connected. -/
theorem nonasymptotic_connectivity {d : ℕ} (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K ε : ℝ}
      {n₁ n₂ : ℕ → ℕ} {r : ℕ → ℝ}
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → PointConfig (EuclideanSpace ℝ (Fin d)) ×
        PointConfig (EuclideanSpace ℝ (Fin d))},
      ContinuousOn f D → (hf_bdd : BddAbove (f '' D)) → ∫ x in D, f x = 1 →
      0 < f_min → (∀ x ∈ D, f_min ≤ f x) → 0 < K → 0 < ε →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₁ n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₂ n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, 0 < r n) → Tendsto r atTop (𝓝 0) →
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (f_min / (K * C ^ d)) * r n ^ d ≥
          2 * Real.log n + ε * Real.log (Real.log n)) →
      (∀ n, HasLaw (X n) (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd
          hD.isOpen.measurableSet (isBoundedLipschitzDomain_iff.mp hD).1 hf_bdd)) P) →
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
        (SimpleGraph.geomBipartiteGraph (X n ω).1.pts (X n ω).2.pts (2 * r n)).Connected ∧
        (Hypergraph.geomInducedHypergraph (X n ω).1.pts (X n ω).2.pts (2 * r n)).IsConnected := by
  rcases isBoundedLipschitzDomain_iff.mp hD with ⟨hDb, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, _, hM, _, _⟩
  refine ⟨lipCoverConst M d, lipCoverConst_pos hM.le d, ?_⟩
  intro f f_min K ε n₁ n₂ r Ω _ P _ X hf_cont hf_bdd hf_one hf_min_pos hf_min_le hK_pos hε_pos
    hn₁_ge hn₂_ge hr_pos hr_lim hr_lb hX
  exact nonasymptotic_connectivity_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd hf_one
    hf_min_pos hf_min_le hK_pos hε_pos hn₁_ge hn₂_ge hr_pos hr_lim hr_lb hX

/-- **Non-asymptotic almost-sure connectivity (ratio-bounded version)**:
formulation assuming `n₁ n + n₂ n = n` and the ratio bounds `c₁ * n₂ n ≤ n₁ n ≤ c₂ * n₂ n` with
`max (1 + c₂) (1 + c₁⁻¹) ≤ K`. -/
theorem nonasymptotic_connectivity_of_ratio {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsBoundedLipschitzDomain D) (hconn : IsConnected D) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min c₁ c₂ K ε : ℝ}
      {n₁ n₂ : ℕ → ℕ} {r : ℕ → ℝ}
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → PointConfig (EuclideanSpace ℝ (Fin d)) ×
        PointConfig (EuclideanSpace ℝ (Fin d))},
      ContinuousOn f D → (hf_bdd : BddAbove (f '' D)) → ∫ x in D, f x = 1 →
      0 < f_min → (∀ x ∈ D, f_min ≤ f x) →
      0 < c₁ → 0 < c₂ → max (1 + c₂) (1 + c₁⁻¹) ≤ K → 0 < ε →
      (∀ᶠ n : ℕ in atTop, n₁ n + n₂ n = n) →
      (∀ᶠ n : ℕ in atTop,
        c₁ * (n₂ n : ℝ) ≤ (n₁ n : ℝ) ∧ (n₁ n : ℝ) ≤ c₂ * (n₂ n : ℝ)) →
      (∀ᶠ n : ℕ in atTop, 0 < r n) → Tendsto r atTop (𝓝 0) →
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (f_min / (K * C ^ d)) * r n ^ d ≥
          2 * Real.log n + ε * Real.log (Real.log n)) →
      (∀ n, HasLaw (X n) (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd
          hD.isOpen.measurableSet (isBoundedLipschitzDomain_iff.mp hD).1 hf_bdd)) P) →
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
        (SimpleGraph.geomBipartiteGraph (X n ω).1.pts (X n ω).2.pts (2 * r n)).Connected ∧
        (Hypergraph.geomInducedHypergraph (X n ω).1.pts (X n ω).2.pts (2 * r n)).IsConnected := by
  obtain ⟨C, hC_pos, hconn_thm⟩ := nonasymptotic_connectivity hd hD hconn
  refine ⟨C, hC_pos, ?_⟩
  intro f f_min c₁ c₂ K ε n₁ n₂ r Ω _ P _ X hf_cont hf_bdd hf_one hf_min_pos hf_min_le hc₁ hc₂
    hK_ge hε_pos hn_sum hn_ratio hr_pos hr_lim hr_lb hX
  obtain ⟨hK_pos, hn₁_ge, hn₂_ge⟩ := eventually_ge_div_of_ratio hc₁ hc₂ hK_ge hn_sum hn_ratio
  exact hconn_thm hf_cont hf_bdd hf_one hf_min_pos hf_min_le hK_pos hε_pos hn₁_ge hn₂_ge hr_pos
    hr_lim hr_lb hX

/-- Canonical product-space specialization of
`ProbabilityTheory.nonasymptotic_connectivity_of_hasLipschitzBoundary` on the infinite product space
`Measure.infinitePi (fun n ↦ randomGeomHypergraphLaw (n₁ n) (n₂ n) (densityMeasure D f))`. -/
theorem nonasymptotic_connectivity_infinitePi {d : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hconn : IsConnected D)
    (hL : HasLipschitzBoundary r₀ M D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min K ε : ℝ}
    {n₁ n₂ : ℕ → ℕ} {r : ℕ → ℝ} (hf_cont : ContinuousOn f D) (hf_bdd : BddAbove (f '' D))
    (hf_one : ∫ x in D, f x = 1) (hf_min_pos : 0 < f_min) (hf_min_le : ∀ x ∈ D, f_min ≤ f x)
    (hK_pos : 0 < K) (hε_pos : 0 < ε)
    (hn₁_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₁ n : ℝ))
    (hn₂_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₂ n : ℝ))
    (hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hr_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * lipCoverConst M d ^ d)) * r n ^ d ≥
        2 * Real.log n + ε * Real.log (Real.log n)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun n ↦ @randomGeomHypergraphLaw d (n₁ n) (n₂ n)
        (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd)),
      ∃ N : ℕ, ∀ n ≥ N,
        (SimpleGraph.geomBipartiteGraph (ω n).1.pts (ω n).2.pts (2 * r n)).Connected ∧
        (Hypergraph.geomInducedHypergraph (ω n).1.pts (ω n).2.pts (2 * r n)).IsConnected := by
  have hloc : IsLocallyFiniteMeasure (densityMeasure D f) :=
    isLocallyFiniteMeasure_densityMeasure_of_bdd hL.isOpen.measurableSet hDb hf_bdd
  exact nonasymptotic_connectivity_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd hf_one
    hf_min_pos hf_min_le hK_pos hε_pos hn₁_ge hn₂_ge hr_pos hr_lim hr_lb
    (X := fun n ω ↦ Function.eval n ω)
    fun n ↦ (measurePreserving_eval_infinitePi
      (fun k ↦ randomGeomHypergraphLaw (n₁ k) (n₂ k) (densityMeasure D f)) n).hasLaw

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses (`d > 0`, and `d = 2, 4, 10`) -/

/-- The uniform density `(volume.real (Metric.ball 0 1))⁻¹` on the open unit ball in
`EuclideanSpace ℝ (Fin d)` induces a locally finite density measure. -/
theorem isLocallyFiniteMeasure_densityMeasure_ball_const (d : ℕ) :
    IsLocallyFiniteMeasure
      (densityMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
        (fun _ ↦ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹)) :=
  isLocallyFiniteMeasure_densityMeasure_of_bdd
    Metric.isOpen_ball.measurableSet Metric.isBounded_ball
    ⟨(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹,
      fun _ ⟨_, _, hy⟩ ↦ hy.symm.le⟩

private lemma ball_volume_real_pos {d : ℕ} :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hlt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    measure_ball_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma tendsto_log_div_natCast_nhds_zero :
    Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma log_pos_and_log_log_pos_of_three_le {n : ℕ} (hn3 : 3 ≤ n) :
    (0 : ℝ) < (n : ℝ) ∧ 0 < Real.log n ∧ 0 < Real.log (Real.log n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog3 : (1 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog_gt1 : 1 < Real.log n := hlog3.trans_le (Real.log_le_log (by norm_num) hn3_r)
  exact ⟨hn_pos, zero_lt_one.trans hlog_gt1, Real.log_pos hlog_gt1⟩

private lemma tendsto_log_log_div_natCast_nhds_zero :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / (n : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have h_le : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (Real.log n) / (n : ℝ) ∧
      Real.log (Real.log n) / (n : ℝ) ≤ Real.log n / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with n hn3
    obtain ⟨hn_pos, hlog_pos, hlog_log_pos⟩ := log_pos_and_log_log_pos_of_three_le hn3
    have hlog_log_le : Real.log (Real.log n) ≤ Real.log n :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    exact ⟨div_nonneg hlog_log_pos.le hn_pos.le,
      div_le_div_of_nonneg_right hlog_log_le hn_pos.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_log_div_natCast_nhds_zero
    (h_le.mono fun _ h ↦ h.1) (h_le.mono fun _ h ↦ h.2)

private lemma rpow_inv_nat_pow_nat {x : ℝ} {d : ℕ} (hd : 0 < d) (hx : 0 ≤ x) :
    (x ^ ((d : ℝ)⁻¹)) ^ d = x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← Real.rpow_natCast (x ^ ((d : ℝ)⁻¹)) d, ← Real.rpow_mul hx, inv_mul_cancel₀ hd_ne,
    Real.rpow_one]

private lemma tendsto_rpow_inv_nat_nhds_zero {d : ℕ} (hd : 0 < d) {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ g n ^ ((d : ℝ)⁻¹)) atTop (𝓝 0) := by
  have h_rpow : Continuous (fun t : ℝ ↦ t ^ ((d : ℝ)⁻¹)) :=
    Real.continuous_rpow_const (by positivity)
  have h0_rpow : (0 : ℝ) ^ ((d : ℝ)⁻¹) = 0 :=
    Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))
  simpa [Function.comp_def, h0_rpow] using (h_rpow.tendsto 0).comp hg

/-- **Joint intended-domain non-vacuity witness (all dimensions `d > 0`)**:
on the open unit Euclidean ball $D = B(0, 1) \subset \mathbb{R}^d$ with uniform probability
density $f \equiv (\mathrm{vol}(D))^{-1}$, constant $K = 6$, node/hyperedge split
$n_1(n) = \lfloor 4n / 5 \rfloor$, $n_2(n) = n - n_1(n)$, growth rate $w(n) = \log \log n$,
and $\varepsilon = 1$, every hypothesis of both
`ProbabilityTheory.asymptotic_connectivity_of_hasLipschitzBoundary` and
`ProbabilityTheory.nonasymptotic_connectivity_infinitePi` is jointly inhabited, yielding both
asymptotic connectivity in probability and almost-sure eventual connectivity on
`Measure.infinitePi`. -/
theorem exists_joint_connectivity_ball {d : ℕ} (hd : 0 < d) :
    (let D : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
    let r₀ : ℝ := 1 / 16
    let M : ℝ := 1
    let C : ℝ := lipCoverConst M d
    let f_min : ℝ := (volume.real D)⁻¹
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ f_min
    let K : ℝ := 6
    let n₁ : ℕ → ℕ := fun n ↦ 4 * n / 5
    let n₂ : ℕ → ℕ := fun n ↦ n - 4 * n / 5
    let w : ℕ → ℝ := fun n ↦ Real.log (Real.log n)
    let ε : ℝ := 1
    let r_weak : ℕ → ℝ := fun n ↦ ((Real.log n - Real.log (Real.log n) + w n) /
      ((n : ℝ) * (f_min / (K * C ^ d)))) ^ ((d : ℝ)⁻¹)
    let r_strong : ℕ → ℝ := fun n ↦ ((2 * Real.log n + ε * Real.log (Real.log n)) /
      ((n : ℝ) * (f_min / (K * C ^ d)))) ^ ((d : ℝ)⁻¹)
    Bornology.IsBounded D ∧ IsConnected D ∧ IsBoundedLipschitzDomain D ∧
    HasLipschitzBoundary r₀ M D ∧
    ContinuousOn f D ∧ BddAbove (f '' D) ∧ ∫ x in D, f x = 1 ∧
    0 < f_min ∧ (∀ x ∈ D, f_min ≤ f x) ∧ 0 < K ∧ 0 < ε ∧
    (∀ n : ℕ, n₁ n + n₂ n = n) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) / K ≤ (n₁ n : ℝ) ∧ (n : ℝ) / K ≤ (n₂ n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, 0 < r_weak n) ∧ Tendsto r_weak atTop (𝓝 0) ∧
    Tendsto w atTop atTop ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ d)) * r_weak n ^ d ≥
        Real.log n - Real.log (Real.log n) + w n) ∧
    (∀ᶠ n : ℕ in atTop, 0 < r_strong n) ∧ Tendsto r_strong atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ d)) * r_strong n ^ d ≥
        2 * Real.log n + ε * Real.log (Real.log n)) ∧
    IsLocallyFiniteMeasure (densityMeasure D f) ∧
    (Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const d)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r_weak n)).Connected ∧
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r_weak n)).IsConnected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const d)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r_weak n)).Connected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const d)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r_weak n)).IsConnected})
        atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun n ↦
        @randomGeomHypergraphLaw d (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_ball_const d)),
      ∃ N : ℕ, ∀ n ≥ N,
        (SimpleGraph.geomBipartiteGraph (ω n).1.pts (ω n).2.pts (2 * r_strong n)).Connected ∧
        (Hypergraph.geomInducedHypergraph (ω n).1.pts
          (ω n).2.pts (2 * r_strong n)).IsConnected)) := by
  intro D r₀ M C f_min f K n₁ n₂ w ε r_weak r_strong
  have hDb : Bornology.IsBounded D := Metric.isBounded_ball
  have hconn : IsConnected D := isConnected_ball hd 0 zero_lt_one
  have hD : IsBoundedLipschitzDomain D := isBoundedLipschitzDomain_ball hd 0 zero_lt_one
  have hL : HasLipschitzBoundary r₀ M D := hasLipschitzBoundary_ball hd 0 zero_lt_one
  have hvol_pos : 0 < volume.real D := ball_volume_real_pos
  have hf_min_pos : 0 < f_min := inv_pos.mpr hvol_pos
  have hf_cont : ContinuousOn f D := continuousOn_const
  have hf_bdd : BddAbove (f '' D) := ⟨f_min, fun _ ⟨_, _, hy⟩ ↦ hy.symm.le⟩
  have hf_min_le : ∀ x ∈ D, f_min ≤ f x := fun _ _ ↦ le_rfl
  have hf_one : ∫ x in D, f x = 1 := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hvol_pos.ne'
  have hK_pos : 0 < K := by norm_num
  have hε_pos : 0 < ε := by norm_num
  have hC_pos : 0 < C := lipCoverConst_pos (by norm_num : (0 : ℝ) ≤ M) d
  have hα_pos : 0 < f_min / (K * C ^ d) := by positivity
  have hn_sum : ∀ n : ℕ, n₁ n + n₂ n = n := fun n ↦ by dsimp only [n₁, n₂]; omega
  have hn_ratio_ge : ∀ n : ℕ, 2 ≤ n → (n : ℝ) / K ≤ (n₁ n : ℝ) ∧ (n : ℝ) / K ≤ (n₂ n : ℝ) := by
    intro n hn2
    have h1 : n ≤ 6 * (4 * n / 5) := by omega
    have h2 : n ≤ 6 * (n - 4 * n / 5) := by omega
    have h1_r : (n : ℝ) ≤ K * (n₁ n : ℝ) := by dsimp only [K, n₁]; exact_mod_cast h1
    have h2_r : (n : ℝ) ≤ K * (n₂ n : ℝ) := by dsimp only [K, n₂]; exact_mod_cast h2
    exact ⟨(div_le_iff₀ hK_pos).mpr (by linarith), (div_le_iff₀ hK_pos).mpr (by linarith)⟩
  have hn₁_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₁ n : ℝ) :=
    eventually_atTop.mpr ⟨2, fun n hn ↦ (hn_ratio_ge n hn).1⟩
  have hn₂_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / K ≤ (n₂ n : ℝ) :=
    eventually_atTop.mpr ⟨2, fun n hn ↦ (hn_ratio_ge n hn).2⟩
  have hw_lim : Tendsto w atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hr_weak_pos : ∀ᶠ n : ℕ in atTop, 0 < r_weak n := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    have hnum_eq : Real.log n - Real.log (Real.log n) + w n = Real.log n := by
      dsimp only [w]; ring
    dsimp only [r_weak]
    rw [hnum_eq]
    exact Real.rpow_pos_of_pos (div_pos hlog_pos (mul_pos hn_pos hα_pos)) _
  have hr_weak_lim : Tendsto r_weak atTop (𝓝 0) := by
    refine tendsto_rpow_inv_nat_nhds_zero hd ?_
    have heq : (fun n : ℕ ↦ (Real.log n - Real.log (Real.log n) + w n) /
          ((n : ℝ) * (f_min / (K * C ^ d)))) =
        fun n : ℕ ↦ (f_min / (K * C ^ d))⁻¹ * (Real.log (n : ℝ) / (n : ℝ)) := by
      funext n
      have hnum_eq : Real.log n - Real.log (Real.log n) + w n = Real.log n := by
        dsimp only [w]; ring
      rw [hnum_eq, div_mul_eq_div_div, div_eq_mul_inv (Real.log n / (n : ℝ)), mul_comm]
    rw [heq]
    simpa using tendsto_const_nhds.mul tendsto_log_div_natCast_nhds_zero
  have hr_weak_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ d)) * r_weak n ^ d ≥
        Real.log n - Real.log (Real.log n) + w n := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    have hnum_eq : Real.log n - Real.log (Real.log n) + w n = Real.log n := by
      dsimp only [w]; ring
    have hbase_nn : 0 ≤ (Real.log n - Real.log (Real.log n) + w n) /
        ((n : ℝ) * (f_min / (K * C ^ d))) := by
      rw [hnum_eq]; positivity
    dsimp only [r_weak]
    rw [rpow_inv_nat_pow_nat hd hbase_nn, mul_div_cancel₀ _ (mul_pos hn_pos hα_pos).ne']
  have hr_strong_pos : ∀ᶠ n : ℕ in atTop, 0 < r_strong n := by
    filter_upwards [eventually_ge_atTop 3] with n hn3
    obtain ⟨hn_pos, hlog_pos, hlog_log_pos⟩ := log_pos_and_log_log_pos_of_three_le hn3
    dsimp only [r_strong]
    exact Real.rpow_pos_of_pos (div_pos (by positivity) (mul_pos hn_pos hα_pos)) _
  have hr_strong_lim : Tendsto r_strong atTop (𝓝 0) := by
    refine tendsto_rpow_inv_nat_nhds_zero hd ?_
    have heq : (fun n : ℕ ↦ (2 * Real.log n + ε * Real.log (Real.log n)) /
          ((n : ℝ) * (f_min / (K * C ^ d)))) =
        fun n : ℕ ↦ (f_min / (K * C ^ d))⁻¹ *
          (2 * (Real.log (n : ℝ) / (n : ℝ)) + ε * (Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by
      funext n; dsimp only [ε]; ring
    rw [heq]
    have hsum : Tendsto (fun n : ℕ ↦
        2 * (Real.log n / (n : ℝ)) + ε * (Real.log (Real.log n) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul tendsto_log_div_natCast_nhds_zero).add
        (tendsto_const_nhds.mul tendsto_log_log_div_natCast_nhds_zero)
    simpa using tendsto_const_nhds.mul hsum
  have hr_strong_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ d)) * r_strong n ^ d ≥
        2 * Real.log n + ε * Real.log (Real.log n) := by
    filter_upwards [eventually_ge_atTop 3] with n hn3
    obtain ⟨hn_pos, hlog_pos, hlog_log_pos⟩ := log_pos_and_log_log_pos_of_three_le hn3
    have hbase_nn : 0 ≤ (2 * Real.log n + ε * Real.log (Real.log n)) /
        ((n : ℝ) * (f_min / (K * C ^ d))) := by positivity
    dsimp only [r_strong]
    rw [rpow_inv_nat_pow_nat hd hbase_nn, mul_div_cancel₀ _ (mul_pos hn_pos hα_pos).ne']
  have hloc : IsLocallyFiniteMeasure (densityMeasure D f) :=
    isLocallyFiniteMeasure_densityMeasure_ball_const d
  have hasymp := asymptotic_connectivity_of_hasLipschitzBoundary hd hDb hconn hL hf_cont hf_bdd
    hf_one hf_min_pos hf_min_le hK_pos hn₁_ge hn₂_ge hr_weak_pos hr_weak_lim hw_lim hr_weak_lb
  have hnonasymp := nonasymptotic_connectivity_infinitePi hd hDb hconn hL hf_cont hf_bdd hf_one
    hf_min_pos hf_min_le hK_pos hε_pos hn₁_ge hn₂_ge hr_strong_pos hr_strong_lim hr_strong_lb
  exact ⟨hDb, hconn, hD, hL, hf_cont, hf_bdd, hf_one, hf_min_pos, hf_min_le, hK_pos, hε_pos,
    hn_sum, hn_ratio_ge, hr_weak_pos, hr_weak_lim, hw_lim, hr_weak_lb,
    hr_strong_pos, hr_strong_lim, hr_strong_lb, hloc, hasymp, hnonasymp⟩

/-- Specialization of `ProbabilityTheory.exists_joint_connectivity_ball` to dimension `d = 2`
with the `4n/5` and `n - 4n/5` node/hyperedge split. -/
theorem joint_connectivity_ball_2d :
    (let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let r₀ : ℝ := 1 / 16
    let M : ℝ := 1
    let C : ℝ := lipCoverConst M 2
    let f_min : ℝ := (volume.real D)⁻¹
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ f_min
    let K : ℝ := 6
    let n₁ : ℕ → ℕ := fun n ↦ 4 * n / 5
    let n₂ : ℕ → ℕ := fun n ↦ n - 4 * n / 5
    let w : ℕ → ℝ := fun n ↦ Real.log (Real.log n)
    let ε : ℝ := 1
    let r_weak : ℕ → ℝ := fun n ↦ ((Real.log n - Real.log (Real.log n) + w n) /
      ((n : ℝ) * (f_min / (K * C ^ 2)))) ^ ((2 : ℝ)⁻¹)
    let r_strong : ℕ → ℝ := fun n ↦ ((2 * Real.log n + ε * Real.log (Real.log n)) /
      ((n : ℝ) * (f_min / (K * C ^ 2)))) ^ ((2 : ℝ)⁻¹)
    Bornology.IsBounded D ∧ IsConnected D ∧ IsBoundedLipschitzDomain D ∧
    HasLipschitzBoundary r₀ M D ∧
    ContinuousOn f D ∧ BddAbove (f '' D) ∧ ∫ x in D, f x = 1 ∧
    0 < f_min ∧ (∀ x ∈ D, f_min ≤ f x) ∧ 0 < K ∧ 0 < ε ∧
    (∀ n : ℕ, n₁ n + n₂ n = n) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) / K ≤ (n₁ n : ℝ) ∧ (n : ℝ) / K ≤ (n₂ n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, 0 < r_weak n) ∧ Tendsto r_weak atTop (𝓝 0) ∧
    Tendsto w atTop atTop ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ 2)) * r_weak n ^ 2 ≥
        Real.log n - Real.log (Real.log n) + w n) ∧
    (∀ᶠ n : ℕ in atTop, 0 < r_strong n) ∧ Tendsto r_strong atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ 2)) * r_strong n ^ 2 ≥
        2 * Real.log n + ε * Real.log (Real.log n)) ∧
    IsLocallyFiniteMeasure (densityMeasure D f) ∧
    (Tendsto (fun n ↦ (@randomGeomHypergraphLaw 2 (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const 2)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin 2)) × PointConfig (EuclideanSpace ℝ (Fin 2)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r_weak n)).Connected ∧
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r_weak n)).IsConnected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw 2 (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const 2)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin 2)) × PointConfig (EuclideanSpace ℝ (Fin 2)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r_weak n)).Connected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw 2 (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const 2)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin 2)) × PointConfig (EuclideanSpace ℝ (Fin 2)) |
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r_weak n)).IsConnected})
        atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun n ↦
        @randomGeomHypergraphLaw 2 (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_ball_const 2)),
      ∃ N : ℕ, ∀ n ≥ N,
        (SimpleGraph.geomBipartiteGraph (ω n).1.pts (ω n).2.pts (2 * r_strong n)).Connected ∧
        (Hypergraph.geomInducedHypergraph (ω n).1.pts
          (ω n).2.pts (2 * r_strong n)).IsConnected)) :=
  exists_joint_connectivity_ball (by decide : 0 < 2)

/-- Specialization of `ProbabilityTheory.exists_joint_connectivity_ball` to dimension `d = 4`
with the `4n/5` and `n - 4n/5` node/hyperedge split. -/
theorem joint_connectivity_ball_4d :
    (let D : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball 0 1
    let r₀ : ℝ := 1 / 16
    let M : ℝ := 1
    let C : ℝ := lipCoverConst M 4
    let f_min : ℝ := (volume.real D)⁻¹
    let f : EuclideanSpace ℝ (Fin 4) → ℝ := fun _ ↦ f_min
    let K : ℝ := 6
    let n₁ : ℕ → ℕ := fun n ↦ 4 * n / 5
    let n₂ : ℕ → ℕ := fun n ↦ n - 4 * n / 5
    let w : ℕ → ℝ := fun n ↦ Real.log (Real.log n)
    let ε : ℝ := 1
    let r_weak : ℕ → ℝ := fun n ↦ ((Real.log n - Real.log (Real.log n) + w n) /
      ((n : ℝ) * (f_min / (K * C ^ 4)))) ^ ((4 : ℝ)⁻¹)
    let r_strong : ℕ → ℝ := fun n ↦ ((2 * Real.log n + ε * Real.log (Real.log n)) /
      ((n : ℝ) * (f_min / (K * C ^ 4)))) ^ ((4 : ℝ)⁻¹)
    Bornology.IsBounded D ∧ IsConnected D ∧ IsBoundedLipschitzDomain D ∧
    HasLipschitzBoundary r₀ M D ∧
    ContinuousOn f D ∧ BddAbove (f '' D) ∧ ∫ x in D, f x = 1 ∧
    0 < f_min ∧ (∀ x ∈ D, f_min ≤ f x) ∧ 0 < K ∧ 0 < ε ∧
    (∀ n : ℕ, n₁ n + n₂ n = n) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) / K ≤ (n₁ n : ℝ) ∧ (n : ℝ) / K ≤ (n₂ n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, 0 < r_weak n) ∧ Tendsto r_weak atTop (𝓝 0) ∧
    Tendsto w atTop atTop ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ 4)) * r_weak n ^ 4 ≥
        Real.log n - Real.log (Real.log n) + w n) ∧
    (∀ᶠ n : ℕ in atTop, 0 < r_strong n) ∧ Tendsto r_strong atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ 4)) * r_strong n ^ 4 ≥
        2 * Real.log n + ε * Real.log (Real.log n)) ∧
    IsLocallyFiniteMeasure (densityMeasure D f) ∧
    (Tendsto (fun n ↦ (@randomGeomHypergraphLaw 4 (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const 4)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin 4)) × PointConfig (EuclideanSpace ℝ (Fin 4)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r_weak n)).Connected ∧
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r_weak n)).IsConnected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw 4 (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const 4)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin 4)) × PointConfig (EuclideanSpace ℝ (Fin 4)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r_weak n)).Connected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw 4 (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const 4)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin 4)) × PointConfig (EuclideanSpace ℝ (Fin 4)) |
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r_weak n)).IsConnected})
        atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun n ↦
        @randomGeomHypergraphLaw 4 (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_ball_const 4)),
      ∃ N : ℕ, ∀ n ≥ N,
        (SimpleGraph.geomBipartiteGraph (ω n).1.pts (ω n).2.pts (2 * r_strong n)).Connected ∧
        (Hypergraph.geomInducedHypergraph (ω n).1.pts
          (ω n).2.pts (2 * r_strong n)).IsConnected)) :=
  exists_joint_connectivity_ball (by decide : 0 < 4)

/-- Specialization of `ProbabilityTheory.exists_joint_connectivity_ball` to dimension `d = 10`
with the `4n/5` and `n - 4n/5` node/hyperedge split. -/
theorem joint_connectivity_ball_10d :
    (let D : Set (EuclideanSpace ℝ (Fin 10)) := Metric.ball 0 1
    let r₀ : ℝ := 1 / 16
    let M : ℝ := 1
    let C : ℝ := lipCoverConst M 10
    let f_min : ℝ := (volume.real D)⁻¹
    let f : EuclideanSpace ℝ (Fin 10) → ℝ := fun _ ↦ f_min
    let K : ℝ := 6
    let n₁ : ℕ → ℕ := fun n ↦ 4 * n / 5
    let n₂ : ℕ → ℕ := fun n ↦ n - 4 * n / 5
    let w : ℕ → ℝ := fun n ↦ Real.log (Real.log n)
    let ε : ℝ := 1
    let r_weak : ℕ → ℝ := fun n ↦ ((Real.log n - Real.log (Real.log n) + w n) /
      ((n : ℝ) * (f_min / (K * C ^ 10)))) ^ ((10 : ℝ)⁻¹)
    let r_strong : ℕ → ℝ := fun n ↦ ((2 * Real.log n + ε * Real.log (Real.log n)) /
      ((n : ℝ) * (f_min / (K * C ^ 10)))) ^ ((10 : ℝ)⁻¹)
    Bornology.IsBounded D ∧ IsConnected D ∧ IsBoundedLipschitzDomain D ∧
    HasLipschitzBoundary r₀ M D ∧
    ContinuousOn f D ∧ BddAbove (f '' D) ∧ ∫ x in D, f x = 1 ∧
    0 < f_min ∧ (∀ x ∈ D, f_min ≤ f x) ∧ 0 < K ∧ 0 < ε ∧
    (∀ n : ℕ, n₁ n + n₂ n = n) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) / K ≤ (n₁ n : ℝ) ∧ (n : ℝ) / K ≤ (n₂ n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, 0 < r_weak n) ∧ Tendsto r_weak atTop (𝓝 0) ∧
    Tendsto w atTop atTop ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ 10)) * r_weak n ^ 10 ≥
        Real.log n - Real.log (Real.log n) + w n) ∧
    (∀ᶠ n : ℕ in atTop, 0 < r_strong n) ∧ Tendsto r_strong atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (f_min / (K * C ^ 10)) * r_strong n ^ 10 ≥
        2 * Real.log n + ε * Real.log (Real.log n)) ∧
    IsLocallyFiniteMeasure (densityMeasure D f) ∧
    (Tendsto (fun n ↦ (@randomGeomHypergraphLaw 10 (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const 10)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin 10)) × PointConfig (EuclideanSpace ℝ (Fin 10)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r_weak n)).Connected ∧
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r_weak n)).IsConnected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw 10 (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const 10)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin 10)) × PointConfig (EuclideanSpace ℝ (Fin 10)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts (2 * r_weak n)).Connected})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (@randomGeomHypergraphLaw 10 (n₁ n) (n₂ n) (densityMeasure D f)
        (isLocallyFiniteMeasure_densityMeasure_ball_const 10)).real
        {p : PointConfig (EuclideanSpace ℝ (Fin 10)) × PointConfig (EuclideanSpace ℝ (Fin 10)) |
          (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts (2 * r_weak n)).IsConnected})
        atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun n ↦
        @randomGeomHypergraphLaw 10 (n₁ n) (n₂ n) (densityMeasure D f)
          (isLocallyFiniteMeasure_densityMeasure_ball_const 10)),
      ∃ N : ℕ, ∀ n ≥ N,
        (SimpleGraph.geomBipartiteGraph (ω n).1.pts (ω n).2.pts (2 * r_strong n)).Connected ∧
        (Hypergraph.geomInducedHypergraph (ω n).1.pts
          (ω n).2.pts (2 * r_strong n)).IsConnected)) :=
  exists_joint_connectivity_ball (by decide : 0 < 10)

end ProbabilityTheory

end Papers.arxiv_2309_09305

end
