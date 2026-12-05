module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich,
   Maximilian Katzmann, Janosch Ruff, Ziena Zeif, "On the Giant Component of Geometric
   Inhomogeneous Random Graphs", arXiv:2306.09506, https://arxiv.org/abs/2306.09506. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09506.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2306_09506.CellNiceness
import Papers.arxiv_2306_09506.LayerPaths
import Papers.arxiv_2306_09506.PoissonThinning
import Papers.arxiv_2306_09506.SubgraphCell

/-!
# Giant Component Existence and Partial Giants (Theorem 4 & Corollaries 5, 7, `arXiv:2306.09506`)

This module formalizes Section 3.3 (`sec:giant-lower`, lines 769–855) of Bläsius, Friedrich,
Katzmann, Ruff, and Zeif, *On the Giant Component of Geometric Inhomogeneous Random Graphs*
(`arXiv:2306.09506`).

## Main results

* `Papers.arxiv_2306_09506.theorem_giant_likely_to_exist`: **Theorem 4**
  (`thm:giant-likely-to-exist`) — a threshold GIRG
  $G \sim \mathcal{G}(n, \mathbb{B}^d, \tau, \lambda)$ has a connected component of size
  $\Theta(n)$ with probability $1 - \exp(-\Omega(n^{(3 - \tau) / 2}))$.
* `Papers.arxiv_2306_09506.corollary_giant_likely_to_exist_torus`: **Corollary 5** —
  Theorem 4 also holds with the torus $\mathbb{T}^d$ as ground space.
* `Papers.arxiv_2306_09506.corollary_partial_giant`: **Corollary 7**
  (`corollary::partial_giant`) — the induced subgraph of
  $H \sim \mathcal{G}(n, \mathbb{B}^d, \tau, \lambda)$ on a cell of side length
  $\Delta = (f(n) / n)^{1/d}$ ($f(n) \to \infty$) has a connected component of size
  $\Theta(f(n))$ with probability $1 - \exp(-\Omega(f(n)^{(3 - \tau) / 2}))$.
* `Papers.arxiv_2306_09506.corollary_partial_giant_torus`: the torus analogue of Corollary 7
  (`main.tex:844-845`).
* `Papers.arxiv_2306_09506.nonvacuity_girg_parameters`: concrete witness verifying joint
  inhabitation of all standing parameter hypotheses across the paper.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_09506

/-! ### Regular grid cells on `[0, 1]^d` and deterministic core-clique merge -/

/-- The `j`-th regular grid cell of side length `1 / m` in `[0, 1]^d`. -/
private noncomputable def unitGridCell {d : ℕ} (m : ℕ) (hm : 0 < m) (j : Fin d → Fin m) :
    Cell d where
  corner i := ((j i).1 : ℝ) / (m : ℝ)
  width := 1 / (m : ℝ)
  width_pos := by positivity
  corner_nonneg i := by positivity
  corner_add_le_one i := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hj : ((j i).1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (j i).2
    rw [← add_div, div_le_one hm_pos]
    exact hj

/-- Distinct regular half-open grid cells are pairwise disjoint. -/
private theorem pairwise_disjoint_unitGridCell {d : ℕ} (m : ℕ) (hm : 0 < m) :
    Pairwise fun j₁ j₂ : Fin d → Fin m ↦
      Disjoint (unitGridCell m hm j₁).toHalfOpenSet (unitGridCell m hm j₂).toHalfOpenSet := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro x h1 h2
  apply hne
  funext i
  rw [Cell.toHalfOpenSet_eq_pi] at h1 h2
  have hi1 := h1 i (Set.mem_univ i)
  have hi2 := h2 i (Set.mem_univ i)
  dsimp [unitGridCell] at hi1 hi2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1a : ((j₁ i).1 : ℝ) ≤ x i * (m : ℝ) := (div_le_iff₀ hm_pos).mp hi1.1
  have h1b : x i * (m : ℝ) < ((j₁ i).1 : ℝ) + 1 := by
    have := hi1.2
    rw [← add_div, lt_div_iff₀ hm_pos] at this
    exact this
  have h2a : ((j₂ i).1 : ℝ) ≤ x i * (m : ℝ) := (div_le_iff₀ hm_pos).mp hi2.1
  have h2b : x i * (m : ℝ) < ((j₂ i).1 : ℝ) + 1 := by
    have := hi2.2
    rw [← add_div, lt_div_iff₀ hm_pos] at this
    exact this
  have hlt1 : (j₁ i).1 < (j₂ i).1 + 1 := by exact_mod_cast (h1a.trans_lt h2b)
  have hlt2 : (j₂ i).1 < (j₁ i).1 + 1 := by exact_mod_cast (h2a.trans_lt h1b)
  exact Fin.ext (by omega)

/-- Every filtered threshold graph embeds as a subgraph into the full threshold graph via
`filterIndexEmb`. -/
private noncomputable def filterThresholdHom {d : ℕ} (n lam : ℝ) (P : VertexState d → Prop)
    (pts : PointList (VertexState d)) :
    (mkThresholdGraph n d lam (filterPointList P pts)).graph →g
      (mkThresholdGraph n d lam pts).graph where
  toFun a := filterIndexEmb P pts a
  map_rel' {a b} hab := by
    change filterIndexEmb P pts a ≠ filterIndexEmb P pts b ∧
      dist (pts.2 (filterIndexEmb P pts a)).1 (pts.2 (filterIndexEmb P pts b)).1 ≤
        thresholdRadius n d lam (pts.2 (filterIndexEmb P pts a)).2
          (pts.2 (filterIndexEmb P pts b)).2
    rw [← filterPointList_apply P pts a, ← filterPointList_apply P pts b]
    exact ⟨(filterIndexEmb P pts).injective.ne hab.1, hab.2⟩

/-- Two core vertices (weights `≥ √(n / λ)`) in `unitBox d` are always reachable (adjacent if
distinct) in `mkThresholdGraph n d lam pts`. -/
private theorem core_vertices_reachable {d : ℕ} {n lam : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hlam : 0 < lam) (pts : PointList (VertexState d)) {a b : Fin pts.1}
    (ha_box : (pts.2 a).1 ∈ unitBox d) (hb_box : (pts.2 b).1 ∈ unitBox d)
    (ha_w : Real.sqrt (n / lam) ≤ (pts.2 a).2) (hb_w : Real.sqrt (n / lam) ≤ (pts.2 b).2) :
    (mkThresholdGraph n d lam pts).graph.Reachable a b := by
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl a
  · refine SimpleGraph.Adj.reachable ⟨hab, ?_⟩
    have hdist_le : dist (pts.2 a).1 (pts.2 b).1 ≤ 1 := by
      rw [dist_pi_le_iff zero_le_one]
      intro i
      have ha_i := mem_unitBox_iff.mp ha_box i
      have hb_i := mem_unitBox_iff.mp hb_box i
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    have hrad_ge : 1 ≤ thresholdRadius n d lam (pts.2 a).2 (pts.2 b).2 := by
      rw [thresholdRadius_eq]
      have hsq_pos : 0 ≤ Real.sqrt (n / lam) := Real.sqrt_nonneg _
      have hmul : n / lam ≤ (pts.2 a).2 * (pts.2 b).2 := by
        calc n / lam
            = Real.sqrt (n / lam) * Real.sqrt (n / lam) :=
              (Real.mul_self_sqrt (div_pos hn hlam).le).symm
          _ ≤ (pts.2 a).2 * (pts.2 b).2 :=
              mul_le_mul ha_w hb_w hsq_pos (hsq_pos.trans ha_w)
      have hfrac : 1 ≤ lam * (pts.2 a).2 * (pts.2 b).2 / n := by
        rw [le_div_iff₀ hn, one_mul, mul_assoc]
        have := (div_le_iff₀ hlam).mp hmul
        linarith
      calc (1 : ℝ) = 1 ^ (1 / (d : ℝ)) := (Real.one_rpow _).symm
        _ ≤ (lam * (pts.2 a).2 * (pts.2 b).2 / n) ^ (1 / (d : ℝ)) :=
            Real.rpow_le_rpow zero_le_one hfrac (by positivity)
    exact hdist_le.trans hrad_ge

/-- Deterministic core-clique merging lemma: if all points lie in `unitBox d`, total vertex count
is at most `2 * n`, and a set `Nice` of grid cells are nice at core weight `√(n / λ)` with cell
component lower bound `lo_cell`, then `mkThresholdGraph n d lam pts` has a connected component of
size in `[Nice.card * lo_cell, 2 * n]`. -/
private theorem merge_nice_grid_cells {d m : ℕ} {n lam lo_cell hi_cell : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (hlam : 0 < lam)
    (pts : PointList (VertexState d))
    (hbox : ∀ i : Fin pts.1, (pts.2 i).1 ∈ unitBox d)
    (hupper : (pts.1 : ℝ) ≤ 2 * n)
    (Nice : Finset (Fin d → Fin m)) (hNice_nonempty : Nice.Nonempty)
    (hNice : ∀ j ∈ Nice,
      IsNiceCell n d lam (Real.sqrt (n / lam)) lo_cell hi_cell
        (unitGridCell m hm j).toHalfOpenSet pts) :
    (mkThresholdGraph n d lam pts).HasComponentOfSizeIn
      ((Nice.card : ℝ) * lo_cell) (2 * n) := by
  classical
  let G := mkThresholdGraph n d lam pts
  let cellPred (j : Fin d → Fin m) : VertexState d → Prop :=
    fun v ↦ v.1 ∈ (unitGridCell m hm j).toHalfOpenSet
  have hcell_data (j : Fin d → Fin m) (hj : j ∈ Nice) :
      ∃ v : Fin pts.1, Real.sqrt (n / lam) ≤ (pts.2 v).2 ∧
        ∃ S : Finset (Fin pts.1),
          (∀ u ∈ S, G.graph.Reachable v u ∧ cellPred j (pts.2 u)) ∧
          lo_cell ≤ (S.card : ℝ) := by
    obtain ⟨v_loc, hv_w, hv_lo, _⟩ :=
      (isNicePointList_iff ..).mp ((isNiceCell_iff ..).mp (hNice j hj))
    let emb := filterIndexEmb (cellPred j) pts
    let hom := filterThresholdHom n lam (cellPred j) pts
    obtain ⟨S_loc, hS_reach, hS_card⟩ :=
      (mkThresholdGraph n d lam (filterPointList (cellPred j) pts)).exists_reachable_finset_card
        v_loc
    refine ⟨emb v_loc, ?_, S_loc.image emb, ?_, ?_⟩
    · rwa [← filterPointList_apply (cellPred j) pts v_loc]
    · intro u hu
      obtain ⟨u_loc, hu_loc, rfl⟩ := Finset.mem_image.mp hu
      refine ⟨(hS_reach u_loc hu_loc).map hom, ?_⟩
      rw [← filterPointList_apply (cellPred j) pts u_loc]
      exact filterPointList_mem (cellPred j) pts u_loc
    · have hcard : (S_loc.image (⇑emb)).card = S_loc.card :=
        Finset.card_image_of_injective _ emb.injective
      rw [hcard, hS_card]
      exact hv_lo
  obtain ⟨j₀, hj₀⟩ := hNice_nonempty
  obtain ⟨v₀, hv₀_w, _, _, _⟩ := hcell_data j₀ hj₀
  let compOf (j : Fin d → Fin m) : Finset (Fin pts.1) :=
    if hj : j ∈ Nice then
      Classical.choose (Classical.choose_spec (hcell_data j hj)).2
    else ∅
  have hcomp_spec (j : Fin d → Fin m) (hj : j ∈ Nice) :
      (∀ u ∈ compOf j, G.graph.Reachable v₀ u ∧ cellPred j (pts.2 u)) ∧
        lo_cell ≤ ((compOf j).card : ℝ) := by
    simp only [compOf, hj, ↓reduceDIte]
    set v_j := Classical.choose (hcell_data j hj)
    have hvj_w : Real.sqrt (n / lam) ≤ (pts.2 v_j).2 :=
      (Classical.choose_spec (hcell_data j hj)).1
    have hSspec := Classical.choose_spec (Classical.choose_spec (hcell_data j hj)).2
    refine ⟨fun u hu ↦ ⟨?_, (hSspec.1 u hu).2⟩, hSspec.2⟩
    exact (core_vertices_reachable hd hn hlam pts (hbox v₀) (hbox v_j) hv₀_w hvj_w).trans
      (hSspec.1 u hu).1
  have hdisj : Set.PairwiseDisjoint (↑Nice : Set (Fin d → Fin m)) compOf := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (compOf j₁) (compOf j₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := ((hcomp_spec j₁ hj₁).1 u hu₁).2
    have h2 := ((hcomp_spec j₂ hj₂).1 u hu₂).2
    exact Set.disjoint_left.mp (pairwise_disjoint_unitGridCell m hm hne) h1 h2
  let U : Finset (Fin pts.1) := Nice.biUnion compOf
  have hU_reach : ∀ u ∈ U, G.graph.Reachable v₀ u := by
    intro u hu
    obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hu
    exact ((hcomp_spec j hj).1 u huj).1
  have hU_card : (Nice.card : ℝ) * lo_cell ≤ (U.card : ℝ) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    calc (Nice.card : ℝ) * lo_cell
        = ∑ _j ∈ Nice, lo_cell := by simp [Finset.sum_const]
      _ ≤ ∑ j ∈ Nice, ((compOf j).card : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ (hcomp_spec j hj).2
  rw [FiniteGraph.hasComponentOfSizeIn_iff]
  refine ⟨v₀, ?_, ?_⟩
  · have hle : (U.card : ℝ) ≤ (G.componentSize v₀ : ℝ) := by
      exact_mod_cast G.card_le_componentSize v₀ U hU_reach
    exact hU_card.trans hle
  · have hle : (G.componentSize v₀ : ℝ) ≤ (pts.1 : ℝ) := by
      exact_mod_cast G.componentSize_le_numVertices v₀
    exact hle.trans hupper

/-! ### Independence pullback and asymptotic helpers for Theorem 4 -/

/-- Pulling back `iIndepFun` along a `MeasurePreserving` map. -/
private theorem iIndepFun_pullback_mp {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν)
    {X : ∀ i, Ω' → β i} (hX_meas : ∀ i, Measurable (X i)) (hind : iIndepFun X ν) :
    iIndepFun (fun i ω ↦ X i (φ ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, X i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hX_meas i) (hsets i hi)
  have hpre_inter : (⋂ i ∈ S, (fun ω ↦ X i (φ ω)) ⁻¹' sets i) =
      φ ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) := by ext ω; simp
  rw [hpre_inter, hφ.measure_preimage hmeas_inter.nullMeasurableSet, hind S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpre_i : (fun ω ↦ X i (φ ω)) ⁻¹' sets i = φ ⁻¹' (X i ⁻¹' sets i) := rfl
  rw [hpre_i, hφ.measure_preimage ((hX_meas i) (hsets i hi)).nullMeasurableSet]

/-- For `r > 0`, eventually `Real.log n ≤ n ^ r`. -/
private theorem eventually_log_le_rpow {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℝ in atTop, Real.log n ≤ n ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  filter_upwards [h.eventually (Iic_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)] with
      n hle hn
  have hpos : 0 < n ^ r := Real.rpow_pos_of_pos hn r
  have := (div_le_iff₀ hpos).mp hle
  linarith

/-- Almost surely under `poissonListLaw r (vertexLaw d τ)`, every vertex position lies in
`unitBox d`. -/
private theorem poissonListLaw_ae_all_in_unitBox {d : ℕ} {τ : ℝ} (hτ : 1 < τ) (r : ℝ≥0) :
    poissonListLaw r (vertexLaw d τ)
        {pts : PointList (VertexState d) | ¬∀ i : Fin pts.1, (pts.2 i).1 ∈ unitBox d} = 0 := by
  let _ := isProbabilityMeasure_weightMeasure hτ
  let _ := isProbabilityMeasure_vertexLaw d hτ
  have hQ_zero : vertexLaw d τ {v : VertexState d | v.1 ∉ unitBox d} = 0 := by
    have hset : {v : VertexState d | v.1 ∉ unitBox d} = (unitBox d)ᶜ ×ˢ Set.univ := by ext v; simp
    have hbox0 : boxUniform d (unitBox d)ᶜ = 0 := by
      have h := boxUniform_ae_mem_unitBox d
      rwa [ae_iff] at h
    rw [hset, vertexLaw_eq_prod, Measure.prod_prod, hbox0, zero_mul]
  have hmeas_good : MeasurableSet {pts : PointList (VertexState d) |
      ∀ i : Fin pts.1, (pts.2 i).1 ∈ unitBox d} := by
    rw [measurableSet_pointList_iff]
    intro m
    change MeasurableSet {x : Fin m → VertexState d | ∀ i : Fin m, (x i).1 ∈ unitBox d}
    have heq : {x : Fin m → VertexState d | ∀ i : Fin m, (x i).1 ∈ unitBox d} =
        ⋂ i : Fin m, (fun x : Fin m → VertexState d ↦ (x i).1) ⁻¹' unitBox d := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_unitBox d)
  change poissonListLaw r (vertexLaw d τ)
      ({pts : PointList (VertexState d) | ∀ i : Fin pts.1, (pts.2 i).1 ∈ unitBox d}ᶜ) = 0
  rw [poissonListLaw_apply r (vertexLaw d τ) hmeas_good.compl, tsum_eq_zero_iff]
  intro m
  have hpi0 : (Measure.pi fun _ : Fin m ↦ vertexLaw d τ)
      {x : Fin m → VertexState d | ¬∀ i : Fin m, (x i).1 ∈ unitBox d} = 0 := by
    have hsub : {x : Fin m → VertexState d | ¬∀ i : Fin m, (x i).1 ∈ unitBox d} ⊆
        ⋃ i : Fin m, (fun x : Fin m → VertexState d ↦ x i) ⁻¹'
          {v : VertexState d | v.1 ∉ unitBox d} := by
      intro x hx; push Not at hx; obtain ⟨i, hi⟩ := hx; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    rw [← Measure.map_apply (measurable_pi_apply i)
        ((measurable_fst (measurableSet_unitBox d)).compl),
      (measurePreserving_eval (fun _ : Fin m ↦ vertexLaw d τ) i).map_eq]
    exact hQ_zero
  change Po(r) {m} *
      (Measure.pi fun _ : Fin m ↦ vertexLaw d τ)
        {x : Fin m → VertexState d | ¬∀ i : Fin m, (x i).1 ∈ unitBox d} = 0
  rw [hpi0, mul_zero]

/-- Elementary helper `0 < 2 * log 2 - 1`. -/
private theorem two_log_two_sub_one_pos' : 0 < 2 * Real.log 2 - 1 := by
  have h13 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hmul : Real.exp (1 / 3 : ℝ) * Real.exp (-1 / 3 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 3 : ℝ)]
  have hexp : Real.exp 1 < 4 := by
    have hcube : Real.exp 1 = Real.exp (1 / 3 : ℝ) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hcube]
    have hle : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp13 3
    linarith [show (3 / 2 : ℝ) ^ 3 < 4 by norm_num]
  have hlog : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-! ### Strengthened giant-component event (for Theorem 4, Corollary 5, and Corollary 7) -/

/-- Strengthened Theorem 4 simultaneously recording the upper bound `G.numVertices ≤ 2 * n`,
so Corollary 5 and the torus partial-giant remark follow immediately by edge monotonicity. -/
private theorem threshold_giant_with_size_bound {d : ℕ} {τ lam : ℝ}
    (hd : 0 < d) (hτ : 2 < τ) (hτ3 : τ < 3) (hlam : 0 < lam) :
    ∃ c₁ > 0, ∃ c₃ > 0,
      ∀ᶠ n : ℝ in atTop,
        1 - Real.exp (-c₃ * n ^ ((3 - τ) / 2)) ≤
          (thresholdGirgLaw n d τ lam).real
            {G : FiniteGraph |
              G.HasComponentOfSizeIn (c₁ * n) (2 * n) ∧ (G.numVertices : ℝ) ≤ 2 * n} := by
  classical
  have hτ1 : 1 < τ := by linarith
  let _ := isProbabilityMeasure_weightMeasure hτ1
  let _ := isProbabilityMeasure_vertexLaw d hτ1
  let wHat : ℝ → ℝ := fun n ↦ Real.sqrt (n / lam)
  let targetCells : ℝ → ℝ := fun n ↦ lam ^ ((τ - 1) / 2) * n ^ ((3 - τ) / 2)
  let m : ℝ → ℕ := fun n ↦ Nat.floor ((targetCells n) ^ (1 / (d : ℝ)))
  let Δ : ℝ → ℝ := fun n ↦ 1 / (m n : ℝ)
  have htarget_eq : ∀ᶠ n : ℝ in atTop,
      n / (wHat n) ^ (τ - 1) = targetCells n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    dsimp [wHat, targetCells]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hn hlam).le,
      Real.div_rpow hn.le hlam.le]
    have hmul : (1 / 2 : ℝ) * (τ - 1) = (τ - 1) / 2 := by ring
    rw [hmul, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    have hdiv : n / n ^ ((τ - 1) / 2) = n ^ ((3 - τ) / 2) := by
      calc n / n ^ ((τ - 1) / 2)
          = n ^ (1 : ℝ) / n ^ ((τ - 1) / 2) := by rw [Real.rpow_one]
        _ = n ^ (1 - (τ - 1) / 2) := (Real.rpow_sub hn _ _).symm
        _ = n ^ ((3 - τ) / 2) := by congr 1; ring
    rw [hdiv]
  have htarget_atTop : Tendsto targetCells atTop atTop :=
    Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hlam _)
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < (3 - τ) / 2))
  have hm_real_atTop : Tendsto (fun n : ℝ ↦ (targetCells n) ^ (1 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp htarget_atTop
  have hm_ge2 : ∀ᶠ n : ℝ in atTop, 2 ≤ m n := by
    filter_upwards [hm_real_atTop.eventually_ge_atTop 2] with n hn
    exact Nat.le_floor hn
  have hμ_ge : ∀ᶠ n : ℝ in atTop, (wHat n) ^ (τ - 1) ≤ (Δ n) ^ d * n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hm_ge2, htarget_eq] with n hn hm2 hteq
    have hm_pos : 0 < m n := by omega
    have htc_pos : 0 < targetCells n := by dsimp [targetCells]; positivity
    have hm_le : (m n : ℝ) ≤ (targetCells n) ^ (1 / (d : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg htc_pos.le _)
    have hmd_le : (m n : ℝ) ^ d ≤ targetCells n := by
      calc (m n : ℝ) ^ d
          ≤ ((targetCells n) ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le d
        _ = targetCells n := by
            rw [← Real.rpow_natCast ((targetCells n) ^ (1 / (d : ℝ))) d,
              ← Real.rpow_mul htc_pos.le]
            have hdne : (d : ℝ) ≠ 0 := by positivity
            rw [one_div_mul_cancel hdne, Real.rpow_one]
    have hmd_pos : (0 : ℝ) < (m n : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hm_pos) d
    have hw_pos : 0 < (wHat n) ^ (τ - 1) :=
      Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (div_pos hn hlam)) _
    dsimp [Δ]
    rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ hmd_pos]
    rw [← hteq, le_div_iff₀ hw_pos] at hmd_le
    linarith
  have hwHat_omega : Tendsto (fun n : ℝ ↦ wHat n / Real.log n ^ (1 / (3 - τ))) atTop atTop := by
    have hα : 0 < (3 - τ) / 4 := by linarith
    have hbase : Tendsto (fun n : ℝ ↦ lam ^ (-(1 / 2 : ℝ)) * n ^ (1 / 4 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hlam _) (tendsto_rpow_atTop (by norm_num))
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_log_le_rpow hα, Real.tendsto_log_atTop.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with n hlog hlogpos hn
    have hden_le : Real.log n ^ (1 / (3 - τ)) ≤ n ^ (1 / 4 : ℝ) := by
      calc Real.log n ^ (1 / (3 - τ))
          ≤ (n ^ ((3 - τ) / 4)) ^ (1 / (3 - τ)) :=
            Real.rpow_le_rpow hlogpos.le hlog (by positivity)
        _ = n ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hn.le]
            congr 1; have h3t : (3 - τ) ≠ 0 := by linarith
            field_simp [h3t]
    have hden_pos : 0 < Real.log n ^ (1 / (3 - τ)) := Real.rpow_pos_of_pos hlogpos _
    have hw_eq : wHat n = lam ^ (-(1 / 2 : ℝ)) * n ^ (1 / 2 : ℝ) := by
      dsimp [wHat]
      rw [Real.sqrt_eq_rpow, Real.div_rpow hn.le hlam.le, div_eq_mul_inv,
        ← Real.rpow_neg hlam.le, mul_comm]
    have hnum : lam ^ (-(1 / 2 : ℝ)) * n ^ (1 / 4 : ℝ) * n ^ (1 / 4 : ℝ) = wHat n := by
      rw [hw_eq, mul_assoc, ← Real.rpow_add hn]
      congr 2; norm_num
    rw [le_div_iff₀ hden_pos]
    calc lam ^ (-(1 / 2 : ℝ)) * n ^ (1 / 4 : ℝ) * Real.log n ^ (1 / (3 - τ))
        ≤ lam ^ (-(1 / 2 : ℝ)) * n ^ (1 / 4 : ℝ) * n ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = wHat n := hnum
  have hμ_omega : Tendsto
      (fun n : ℝ ↦ ((Δ n) ^ d * n) /
        (Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d)) atTop atTop := by
    let E : ℝ := 2 / (3 - τ) + (d : ℝ)
    have hE : 0 < E := by dsimp [E]; positivity
    let α' : ℝ := ((τ - 1) / 4) / E
    have hα' : 0 < α' := by dsimp [α']; positivity
    have hbase : Tendsto (fun n : ℝ ↦ lam ^ (-((τ - 1) / 2)) * n ^ ((τ - 1) / 4)) atTop atTop :=
      Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hlam _)
        (tendsto_rpow_atTop (by linarith))
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [hμ_ge, eventually_log_le_rpow hα',
      Real.tendsto_log_atTop.eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with n hμn hlog hlog1 hll0 hn
    have hlogpos : 0 < Real.log n := by linarith
    have hll_le : Real.log (Real.log n) ≤ Real.log n := by
      linarith [Real.log_le_sub_one_of_pos hlogpos]
    have hden_pos : 0 < Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d :=
      mul_pos (Real.rpow_pos_of_pos hlogpos _) (pow_pos hll0 d)
    have hden_le : Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d ≤
        n ^ ((τ - 1) / 4) := by
      calc Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d
          ≤ Real.log n ^ (2 / (3 - τ)) * (Real.log n) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hll0.le hll_le d)
              (Real.rpow_nonneg hlogpos.le _)
        _ = Real.log n ^ E := by
            rw [← Real.rpow_natCast (Real.log n) d, ← Real.rpow_add hlogpos]
        _ ≤ (n ^ α') ^ E := Real.rpow_le_rpow hlogpos.le hlog hE.le
        _ = n ^ ((τ - 1) / 4) := by
            rw [← Real.rpow_mul hn.le]
            congr 1; dsimp [α']; field_simp [hE.ne']
    have hw_pow : (wHat n) ^ (τ - 1) = lam ^ (-((τ - 1) / 2)) * n ^ ((τ - 1) / 2) := by
      dsimp [wHat]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hn hlam).le,
        Real.div_rpow hn.le hlam.le, div_eq_mul_inv, ← Real.rpow_neg hlam.le, mul_comm]
      congr 2 <;> ring
    rw [le_div_iff₀ hden_pos]
    calc lam ^ (-((τ - 1) / 2)) * n ^ ((τ - 1) / 4) *
          (Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d)
        ≤ lam ^ (-((τ - 1) / 2)) * n ^ ((τ - 1) / 4) * n ^ ((τ - 1) / 4) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (wHat n) ^ (τ - 1) := by
          rw [hw_pow, mul_assoc, ← Real.rpow_add hn]
          congr 2; ring
      _ ≤ (Δ n) ^ d * n := hμn
  -- Apply Lemma 3 (half-open version)
  obtain ⟨p₀, hp₀, c₁', hc₁', c₂', _, hlem3⟩ :=
    lemma_coinflip_for_each_cell_halfOpen hd hτ hτ3 hlam hμ_ge hμ_omega hwHat_omega
  let Kcells : ℝ := lam ^ ((τ - 1) / 2) / (2 : ℝ) ^ d
  have hKcells : 0 < Kcells := by dsimp [Kcells]; positivity
  let ctmp : ℝ := p₀ * Kcells / 8
  have hctmp : 0 < ctmp := by dsimp [ctmp]; positivity
  let c₁ : ℝ := p₀ * c₁' / 2
  let c₃ : ℝ := ctmp / 2
  refine ⟨c₁, by dsimp [c₁]; positivity, c₃, by dsimp [c₃]; positivity, ?_⟩
  -- Asymptotic comparison for combining Chernoff and upper-size tails
  have hev_exp_cmp : ∀ᶠ n : ℝ in atTop,
      ctmp * n ^ ((3 - τ) / 2) ≤ (2 * Real.log 2 - 1) * n := by
    have hc2 : 0 < 2 * Real.log 2 - 1 := two_log_two_sub_one_pos'
    have hpow : Tendsto (fun n : ℝ ↦ n ^ ((τ - 1) / 2)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    filter_upwards [hpow.eventually_ge_atTop (ctmp / (2 * Real.log 2 - 1)),
      eventually_gt_atTop (0 : ℝ)] with n hge hn
    have h1 : ctmp ≤ (2 * Real.log 2 - 1) * n ^ ((τ - 1) / 2) := by
      have := (div_le_iff₀ hc2).mp hge
      linarith
    have hmul : n ^ ((3 - τ) / 2) * n ^ ((τ - 1) / 2) = n := by
      rw [← Real.rpow_add hn, show (3 - τ) / 2 + (τ - 1) / 2 = 1 by ring, Real.rpow_one]
    calc ctmp * n ^ ((3 - τ) / 2)
        ≤ ((2 * Real.log 2 - 1) * n ^ ((τ - 1) / 2)) * n ^ ((3 - τ) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn.le _)
      _ = (2 * Real.log 2 - 1) * (n ^ ((3 - τ) / 2) * n ^ ((τ - 1) / 2)) := by ring
      _ = (2 * Real.log 2 - 1) * n := by rw [hmul]
  have hev_log2 : ∀ᶠ n : ℝ in atTop,
      Real.log 2 ≤ c₃ * n ^ ((3 - τ) / 2) := by
    have h := Tendsto.const_mul_atTop (show 0 < c₃ by dsimp [c₃]; positivity)
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < (3 - τ) / 2))
    exact h.eventually_ge_atTop (Real.log 2)
  filter_upwards [hlem3, hm_ge2, eventually_gt_atTop (0 : ℝ), hev_exp_cmp, hev_log2] with
      n hlem3_n hm2 hn hexp_cmp hlog2
  have hm_pos : 0 < m n := by omega
  have htc_pos : 0 < targetCells n := by dsimp [targetCells]; positivity
  -- Lower bound on the number of grid cells `(m n) ^ d ≥ Kcells * n ^ ((3 - τ) / 2)`
  have hmd_ge : Kcells * n ^ ((3 - τ) / 2) ≤ ((m n : ℝ) ^ d) := by
    have h1 : (targetCells n) ^ (1 / (d : ℝ)) / 2 ≤ (m n : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((targetCells n) ^ (1 / (d : ℝ)))
      have hm1 : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by omega : 1 ≤ m n)
      linarith
    calc Kcells * n ^ ((3 - τ) / 2)
        = targetCells n / (2 : ℝ) ^ d := by dsimp [Kcells, targetCells]; ring
      _ = ((targetCells n) ^ (1 / (d : ℝ)) / 2) ^ d := by
          rw [div_pow, ← Real.rpow_natCast ((targetCells n) ^ (1 / (d : ℝ))) d,
            ← Real.rpow_mul htc_pos.le]
          have hdne : (d : ℝ) ≠ 0 := by positivity
          rw [one_div_mul_cancel hdne, Real.rpow_one]
      _ ≤ (m n : ℝ) ^ d := pow_le_pow_left₀ (by positivity) h1 d
  -- Build the grid classifier into `Fin (Fintype.card (Fin d → Fin (m n)) + 1)`
  let I := Fin d → Fin (m n)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let gridCls : VertexState d → Fin (Fintype.card I + 1) := fun v ↦
    if h : ∃ j : I, v.1 ∈ (unitGridCell (m n) hm_pos j).toHalfOpenSet then
      (e (Classical.choose h)).castSucc
    else Fin.last (Fintype.card I)
  have hpre_cell (j : I) :
      gridCls ⁻¹' {(e j).castSucc} =
        {v : VertexState d | v.1 ∈ (unitGridCell (m n) hm_pos j).toHalfOpenSet} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, gridCls]
    constructor
    · intro hv
      split_ifs at hv with h
      · have heq : Classical.choose h = j := e.injective (Fin.castSucc_injective _ hv)
        rw [← heq]
        exact Classical.choose_spec h
      · exact absurd hv (Fin.castSucc_ne_last _).symm
    · intro hv
      have hex : ∃ j' : I, v.1 ∈ (unitGridCell (m n) hm_pos j').toHalfOpenSet := ⟨j, hv⟩
      simp only [hex, ↓reduceDIte]
      congr 1; congr 1
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_unitGridCell (m n) hm_pos hne)
        (Classical.choose_spec hex) hv
  have hgridCls_meas : Measurable gridCls := by
    refine measurable_to_countable' fun o ↦ ?_
    refine Fin.lastCases ?_ ?_ o
    · have hpre_last : gridCls ⁻¹' {Fin.last (Fintype.card I)} =
          (⋃ j : I, {v : VertexState d | v.1 ∈ (unitGridCell (m n) hm_pos j).toHalfOpenSet})ᶜ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq, gridCls]
        split_ifs with h
        · simp [h, Fin.castSucc_ne_last]
        · simp [h]
      rw [hpre_last]
      exact (MeasurableSet.iUnion fun j ↦
        measurable_fst (unitGridCell (m n) hm_pos j).measurableSet_toHalfOpenSet).compl
    · intro k
      have hk : k = e (e.symm k) := (e.apply_symm_apply k).symm
      rw [hk, hpre_cell (e.symm k)]
      exact measurable_fst (unitGridCell (m n) hm_pos (e.symm k)).measurableSet_toHalfOpenSet
  -- Independent Boolean indicators for each grid cell being nice
  let μAll := poissonListLaw n.toNNReal (vertexLaw d τ)
  let lo_cell := c₁' * ((Δ n) ^ d * n)
  let hi_cell := c₂' * ((Δ n) ^ d * n)
  let isNiceBool : PointList (VertexState d) → Bool :=
    fun L ↦ decide (IsNicePointList n d lam (wHat n) lo_cell hi_cell L)
  have hisNiceBool_meas : Measurable isNiceBool := by
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · have : isNiceBool ⁻¹' {false} =
          {L | IsNicePointList n d lam (wHat n) lo_cell hi_cell L}ᶜ := by ext L; simp [isNiceBool]
      rw [this]; exact (measurableSet_isNicePointList n d lam (wHat n) lo_cell hi_cell).compl
    · have : isNiceBool ⁻¹' {true} =
          {L | IsNicePointList n d lam (wHat n) lo_cell hi_cell L} := by ext L; simp [isNiceBool]
      rw [this]; exact measurableSet_isNicePointList n d lam (wHat n) lo_cell hi_cell
  let X (j : I) (pts : PointList (VertexState d)) : Bool :=
    isNiceBool (splitPointList gridCls pts (e j).castSucc)
  have hX_meas (j : I) : Measurable (X j) :=
    hisNiceBool_meas.comp ((measurable_pi_apply _).comp (measurable_splitPointList hgridCls_meas))
  have hX_true (j : I) (pts : PointList (VertexState d)) :
      X j pts = true ↔
        IsNiceCell n d lam (wHat n) lo_cell hi_cell
          (unitGridCell (m n) hm_pos j).toHalfOpenSet pts := by
    rw [isNiceCell_iff]
    have hsplit : splitPointList gridCls pts (e j).castSucc =
        filterPointList (fun v : VertexState d ↦
          v.1 ∈ (unitGridCell (m n) hm_pos j).toHalfOpenSet) pts := by
      rw [splitPointList_apply]
      exact filterPointList_congr fun i ↦ by
        have : pts.2 i ∈ gridCls ⁻¹' {(e j).castSucc} ↔
            (pts.2 i).1 ∈ (unitGridCell (m n) hm_pos j).toHalfOpenSet := by rw [hpre_cell j]; rfl
        exact this
    simp [X, isNiceBool, hsplit]
  have hX_indep : iIndepFun X μAll := by
    let μGrid (o : Fin (Fintype.card I + 1)) : Measure (PointList (VertexState d)) :=
      poissonListLaw (n.toNNReal * (vertexLaw d τ (gridCls ⁻¹' {o})).toNNReal)
        (condProbOr (vertexLaw d τ) (gridCls ⁻¹' {o}))
    have hprobGrid (o : Fin (Fintype.card I + 1)) : IsProbabilityMeasure (μGrid o) := by
      dsimp [μGrid]; infer_instance
    have hmp : MeasurePreserving (splitPointList gridCls) μAll (Measure.pi μGrid) :=
      ⟨measurable_splitPointList hgridCls_meas,
        map_splitPointList_poissonListLaw n.toNNReal (vertexLaw d τ) hgridCls_meas⟩
    have hind_all : iIndepFun (fun (o : Fin (Fintype.card I + 1))
        (F : Fin (Fintype.card I + 1) → PointList (VertexState d)) ↦ isNiceBool (F o))
        (Measure.pi μGrid) :=
      iIndepFun_pi fun _ ↦ hisNiceBool_meas.aemeasurable
    have hind_sub : iIndepFun (fun (j : I)
        (F : Fin (Fintype.card I + 1) → PointList (VertexState d)) ↦ isNiceBool (F (e j).castSucc))
        (Measure.pi μGrid) :=
      hind_all.precomp (fun j₁ j₂ h ↦ e.injective (Fin.castSucc_injective _ h))
    exact iIndepFun_pullback_mp hmp
      (fun j ↦ hisNiceBool_meas.comp (measurable_pi_apply (e j).castSucc)) hind_sub
  have hX_prob (j : I) : p₀ ≤ μAll.real {pts | X j pts = true} := by
    have heq : {pts | X j pts = true} =
        {pts | IsNiceCell n d lam (wHat n) lo_cell hi_cell
          (unitGridCell (m n) hm_pos j).toHalfOpenSet pts} := by ext pts; exact hX_true j pts
    rw [heq]
    exact hlem3_n (unitGridCell (m n) hm_pos j) rfl
  -- Apply Chernoff lower tail from `PoissonThinning` / `CslibFrontier.Probability.Chernoff`
  have hcardI : (Fintype.card I : ℝ) = (m n : ℝ) ^ d := by
    simp [I, Fintype.card_fin]
  let BadChernoff : Set (PointList (VertexState d)) :=
    {pts | ((Finset.univ.filter fun j : I ↦ X j pts = true).card : ℝ) ≤
      (1 - 1 / 2) * ((Fintype.card I : ℝ) * p₀)}
  have hChernoff : μAll.real BadChernoff ≤ Real.exp (-ctmp * n ^ ((3 - τ) / 2)) := by
    have h1 := iIndepFun_bool_chernoff_lower hX_meas hX_indep hX_prob (δ := 1 / 2) (by norm_num)
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [hcardI]
    have hbound : ctmp * n ^ ((3 - τ) / 2) ≤ (1 / 2 : ℝ) ^ 2 * ((m n : ℝ) ^ d * p₀) / 2 := by
      have := mul_le_mul_of_nonneg_left hmd_ge (show 0 ≤ p₀ / 8 by positivity)
      dsimp [ctmp]
      linarith
    linarith
  -- Upper vertex-count tail `Pr[|V| > 2n] ≤ exp(-(2 log 2 - 1) n)`
  let BadUpper : Set (PointList (VertexState d)) := {pts | ¬((pts.1 : ℝ) ≤ 2 * n)}
  have hUpper : μAll.real BadUpper ≤ Real.exp (-ctmp * n ^ ((3 - τ) / 2)) := by
    have hsub : BadUpper ⊆ (fun pts : PointList (VertexState d) ↦ pts.1) ⁻¹'
        {k : ℕ | 2 * (n.toNNReal : ℝ) ≤ (k : ℝ)} := by
      intro pts hpts
      simp only [BadUpper, Set.mem_ofPred_eq, not_le] at hpts
      simpa [Real.coe_toNNReal n hn.le] using hpts.le
    have hm_len : Measurable (fun pts : PointList (VertexState d) ↦ pts.1) :=
      measurable_from_pointList fun _ ↦ measurable_const
    calc μAll.real BadUpper
        ≤ μAll.real ((fun pts : PointList (VertexState d) ↦ pts.1) ⁻¹'
            {k : ℕ | 2 * (n.toNNReal : ℝ) ≤ (k : ℝ)}) := measureReal_mono hsub
      _ = Po(n.toNNReal).real {k : ℕ | 2 * (n.toNNReal : ℝ) ≤ (k : ℝ)} := by
          rw [measureReal_def, ← Measure.map_apply hm_len .of_discrete, map_fst_poissonListLaw,
            ← measureReal_def]
      _ ≤ Real.exp (-(2 * Real.log 2 - 1) * (n.toNNReal : ℝ)) :=
          poissonMeasure_real_ge_two_mul n.toNNReal
      _ ≤ Real.exp (-ctmp * n ^ ((3 - τ) / 2)) := by
          rw [Real.coe_toNNReal n hn.le]
          exact Real.exp_le_exp.mpr (by linarith)
  -- Null event that some vertex lies outside `unitBox d`
  let BadBox : Set (PointList (VertexState d)) :=
    {pts | ¬∀ i : Fin pts.1, (pts.2 i).1 ∈ unitBox d}
  have hBadBox : μAll.real BadBox = 0 := by
    rw [measureReal_def, poissonListLaw_ae_all_in_unitBox hτ1 n.toNNReal, ENNReal.toReal_zero]
  -- Combine into the target graph event
  let TargetG : Set FiniteGraph :=
    {G : FiniteGraph | G.HasComponentOfSizeIn (c₁ * n) (2 * n) ∧ (G.numVertices : ℝ) ≤ 2 * n}
  have hcompl_sub : (mkThresholdGraph n d lam ⁻¹' TargetG)ᶜ ⊆ BadChernoff ∪ BadUpper ∪ BadBox := by
    intro pts hpts
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hgoodC, hgoodU⟩, hgoodB⟩
    apply hpts
    simp only [BadChernoff, BadUpper, BadBox, Set.mem_ofPred_eq, not_le, not_not]
      at hgoodC hgoodU hgoodB
    replace hgoodU : (pts.1 : ℝ) ≤ 2 * n := not_lt.mp hgoodU
    let Nice : Finset I := Finset.univ.filter fun j : I ↦ X j pts = true
    have hNice_gt : (1 / 2) * ((m n : ℝ) ^ d * p₀) < (Nice.card : ℝ) := by
      rw [hcardI] at hgoodC
      dsimp [Nice]
      linarith
    have hNice_pos : 0 < Nice.card := by
      have hpos : (0 : ℝ) < (1 / 2) * ((m n : ℝ) ^ d * p₀) := by positivity
      exact_mod_cast hpos.trans hNice_gt
    have hmerge := merge_nice_grid_cells hd hm_pos hn hlam pts hgoodB hgoodU Nice
      (Finset.card_pos.mp hNice_pos) (fun j hj ↦ (hX_true j pts).mp (Finset.mem_filter.mp hj).2)
    refine ⟨?_, hgoodU⟩
    rw [FiniteGraph.hasComponentOfSizeIn_iff] at hmerge ⊢
    rcases hmerge with ⟨v, hvlo, hvhi⟩
    refine ⟨v, ?_, hvhi⟩
    have hc1_le : c₁ * n ≤ (Nice.card : ℝ) * lo_cell := by
      have hcancel : (m n : ℝ) ^ d * ((Δ n) ^ d * n) = n := by
        dsimp [Δ]
        have hmd_ne : ((m n : ℝ) ^ d) ≠ 0 := by positivity
        rw [one_div_pow]
        field_simp [hmd_ne]
      have hstep : c₁ * n = ((1 / 2) * ((m n : ℝ) ^ d * p₀)) * lo_cell := by
        dsimp [c₁, lo_cell]
        calc p₀ * c₁' / 2 * n
            = p₀ * c₁' / 2 * ((m n : ℝ) ^ d * ((Δ n) ^ d * n)) := by rw [hcancel]
          _ = 1 / 2 * ((m n : ℝ) ^ d * p₀) * (c₁' * ((Δ n) ^ d * n)) := by ring
      rw [hstep]
      have hlo_nn : 0 ≤ lo_cell := by dsimp [lo_cell, Δ]; positivity
      exact mul_le_mul_of_nonneg_right hNice_gt.le hlo_nn
    exact hc1_le.trans hvlo
  have hmeas_pre : MeasurableSet (mkThresholdGraph n d lam ⁻¹' TargetG) :=
    (measurable_mkThresholdGraph n d lam) .of_discrete
  have hfail_le : μAll.real (mkThresholdGraph n d lam ⁻¹' TargetG)ᶜ ≤
      Real.exp (-c₃ * n ^ ((3 - τ) / 2)) := by
    have h1 := measureReal_mono (μ := μAll) hcompl_sub
    have h2 := measureReal_union_le (μ := μAll) (BadChernoff ∪ BadUpper) BadBox
    have h3 := measureReal_union_le (μ := μAll) BadChernoff BadUpper
    have hsum : μAll.real (mkThresholdGraph n d lam ⁻¹' TargetG)ᶜ ≤
        2 * Real.exp (-ctmp * n ^ ((3 - τ) / 2)) := by linarith
    refine hsum.trans ?_
    calc 2 * Real.exp (-ctmp * n ^ ((3 - τ) / 2))
        = Real.exp (Real.log 2) * Real.exp (-ctmp * n ^ ((3 - τ) / 2)) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 2 + -ctmp * n ^ ((3 - τ) / 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-c₃ * n ^ ((3 - τ) / 2)) :=
          Real.exp_le_exp.mpr (by dsimp [c₃] at hlog2 ⊢; linarith)
  rw [thresholdGirgLaw_eq_map, measureReal_def,
    Measure.map_apply (measurable_mkThresholdGraph n d lam) .of_discrete, ← measureReal_def]
  have hcompl := probReal_compl_eq_one_sub (μ := μAll) hmeas_pre
  linarith

/-- Transfer a box-threshold giant-component lower bound (with total vertex cap `≤ 2 * m`) to the
torus-threshold graph on the same filtered/ambient point configuration via edge monotonicity. -/
private theorem torus_giant_prob_of_box {n lam m c₁ bound : ℝ} {d : ℕ}
    {μ : Measure (PointList (VertexState d))} [IsProbabilityMeasure μ]
    {g : PointList (VertexState d) → PointList (VertexState d)} (hg : Measurable g)
    (hm : 0 < m)
    (h : bound ≤ (μ.map (fun pts ↦ mkThresholdGraph n d lam (g pts))).real
      {G : FiniteGraph |
        G.HasComponentOfSizeIn (c₁ * m) (2 * m) ∧ (G.numVertices : ℝ) ≤ 2 * m}) :
    bound ≤ (μ.map (fun pts ↦ mkTorusThresholdGraph n d lam (g pts))).real
      {G : FiniteGraph | G.HasComponentOfSizeIn (min c₁ 2 * m) (2 * m)} := by
  have hm_box : Measurable (fun pts ↦ mkThresholdGraph n d lam (g pts)) :=
    (measurable_mkThresholdGraph n d lam).comp hg
  have hm_tor : Measurable (fun pts ↦ mkTorusThresholdGraph n d lam (g pts)) :=
    (measurable_mkTorusThresholdGraph n d lam).comp hg
  rw [measureReal_def, Measure.map_apply hm_box .of_discrete, ← measureReal_def] at h
  rw [measureReal_def, Measure.map_apply hm_tor .of_discrete, ← measureReal_def]
  refine h.trans (measureReal_mono fun pts hpts ↦ ?_)
  rcases hpts with ⟨hcomp, hnum⟩
  change (mkTorusThresholdGraph n d lam (g pts)).HasComponentOfSizeIn (min c₁ 2 * m) (2 * m)
  rw [FiniteGraph.hasComponentOfSizeIn_iff]
  rcases (FiniteGraph.hasComponentOfSizeIn_iff ..).mp hcomp with ⟨v, hvlo, _⟩
  have hmono := FiniteGraph.componentSize_mono
    (G := mkThresholdGraph n d lam (g pts)) (H := mkTorusThresholdGraph n d lam (g pts)) rfl
    (fun i j hij ↦ mkThresholdGraph_adj_imp_torus n d lam (g pts) i j hij) v
  refine ⟨v, ?_, ?_⟩
  · have h1 : min c₁ 2 * m ≤ c₁ * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le
    have h2 : ((mkThresholdGraph n d lam (g pts)).componentSize v : ℝ) ≤
        ((mkTorusThresholdGraph n d lam (g pts)).componentSize v : ℝ) := by exact_mod_cast hmono
    exact (h1.trans hvlo).trans h2
  · have hle : ((mkTorusThresholdGraph n d lam (g pts)).componentSize v : ℝ) ≤ ((g pts).1 : ℝ) := by
      exact_mod_cast (mkTorusThresholdGraph n d lam (g pts)).componentSize_le_numVertices v
    exact hle.trans hnum

/-! ### Main Theorems: Theorem 4, Corollary 5, Corollary 7, and Non-Vacuity -/

/-- **Theorem 4** (, `main.tex:776-818`):
Let $G \sim \mathcal{G}(n, \mathbb{B}^d, \tau, \lambda)$ be a threshold GIRG with $\tau \in (2, 3)$,
$\lambda > 0$, $d \ge 1$. Then $G$ has a connected component of size $\Theta(n)$ with probability
$1 - \exp(-\Omega(n^{(3 - \tau) / 2}))$. -/
theorem theorem_giant_likely_to_exist {d : ℕ} {τ lam : ℝ}
    (hd : 0 < d) (hτ : 2 < τ) (hτ3 : τ < 3) (hlam : 0 < lam) :
    ∃ c₁ > 0, ∃ c₂ ≥ c₁, ∃ c₃ > 0,
      ∀ᶠ n : ℝ in atTop,
        1 - Real.exp (-c₃ * n ^ ((3 - τ) / 2)) ≤
          (thresholdGirgLaw n d τ lam).real
            {G : FiniteGraph | G.HasComponentOfSizeIn (c₁ * n) (c₂ * n)} := by
  obtain ⟨c₁, hc₁, c₃, hc₃, hev⟩ := threshold_giant_with_size_bound hd hτ hτ3 hlam
  refine ⟨min c₁ 2, lt_min hc₁ (by norm_num), 2, min_le_right _ _, c₃, hc₃, ?_⟩
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with n hn hnpos
  let _ := isProbabilityMeasure_weightMeasure (by linarith : 1 < τ)
  let _ := isProbabilityMeasure_vertexLaw d (by linarith : 1 < τ)
  have hprob : IsProbabilityMeasure (thresholdGirgLaw n d τ lam) := by
    rw [thresholdGirgLaw_eq_map]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_mkThresholdGraph n d lam).aemeasurable).mpr inferInstance
  refine hn.trans (measureReal_mono fun G hG ↦ ?_)
  change G.HasComponentOfSizeIn (min c₁ 2 * n) (2 * n)
  rw [FiniteGraph.hasComponentOfSizeIn_iff]
  rcases (FiniteGraph.hasComponentOfSizeIn_iff ..).mp hG.1 with ⟨v, hvlo, hvhi⟩
  exact ⟨v, (mul_le_mul_of_nonneg_right (min_le_left _ _) hnpos.le).trans hvlo, hvhi⟩

/-- **Corollary 5** (`main.tex:823-826`):
Theorem 4 also holds with the torus $\mathbb{T}^d$ as ground space. -/
theorem corollary_giant_likely_to_exist_torus {d : ℕ} {τ lam : ℝ}
    (hd : 0 < d) (hτ : 2 < τ) (hτ3 : τ < 3) (hlam : 0 < lam) :
    ∃ c₁ > 0, ∃ c₂ ≥ c₁, ∃ c₃ > 0,
      ∀ᶠ n : ℝ in atTop,
        1 - Real.exp (-c₃ * n ^ ((3 - τ) / 2)) ≤
          (torusThresholdGirgLaw n d τ lam).real
            {G : FiniteGraph | G.HasComponentOfSizeIn (c₁ * n) (c₂ * n)} := by
  obtain ⟨c₁, hc₁, c₃, hc₃, hev⟩ := threshold_giant_with_size_bound hd hτ hτ3 hlam
  refine ⟨min c₁ 2, lt_min hc₁ (by norm_num), 2, min_le_right _ _, c₃, hc₃, ?_⟩
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with n hn hnpos
  let _ := isProbabilityMeasure_weightMeasure (by linarith : 1 < τ)
  let _ := isProbabilityMeasure_vertexLaw d (by linarith : 1 < τ)
  rw [thresholdGirgLaw_eq_map] at hn
  rw [torusThresholdGirgLaw_eq_map]
  exact torus_giant_prob_of_box measurable_id hnpos hn

/-- **Corollary 7** (, `main.tex:847-854`):
Let $H \sim \mathcal{G}(n, \mathbb{B}^d, \tau, \lambda)$ be a threshold GIRG and let $G$ be the
subgraph induced by the vertices within a cell $C \subseteq \mathbb{B}^d$ of side length
$\Delta = (f(n) / n)^{1/d}$, where $f(n) \to \infty$. Then $G$ has a connected component of size
$\Theta(f(n))$ with probability $1 - \exp(-\Omega(f(n)^{(3 - \tau) / 2}))$. -/
theorem corollary_partial_giant {d : ℕ} {τ lam : ℝ}
    (hd : 0 < d) (hτ : 2 < τ) (hτ3 : τ < 3) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf_atTop : Tendsto f atTop atTop) :
    ∃ c₁ > 0, ∃ c₂ ≥ c₁, ∃ c₃ > 0,
      ∀ᶠ n : ℝ in atTop, ∀ C : Cell d, C.width = (f n / n) ^ (1 / (d : ℝ)) →
        1 - Real.exp (-c₃ * (f n) ^ ((3 - τ) / 2)) ≤
          ((girgSampleLaw n d τ).map (inducedSubgraphOnSet C.toSet n lam 0)).real
            {G : FiniteGraph | G.HasComponentOfSizeIn (c₁ * f n) (c₂ * f n)} := by
  have hτ1 : 1 < τ := by linarith
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hev⟩ := theorem_giant_likely_to_exist hd hτ hτ3 hlam
  refine ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, ?_⟩
  filter_upwards [hf_atTop.eventually hev, eventually_gt_atTop (0 : ℝ),
    hf_atTop.eventually_gt_atTop 0] with n hfn_thm hn hfn_pos C hwidth
  rw [lemma_subgraph_in_cell_is_girg hd hn hfn_pos hτ1 hlam C hwidth,
    girgGraphLaw_zero (f n) d hτ1 lam]
  exact hfn_thm

/-- Torus analogue of Corollary 7 (`main.tex:844-845`): the induced subgraph of a torus threshold
GIRG on any cell $C \subseteq \mathbb{B}^d$ of side length $(f(n) / n)^{1/d}$ ($f(n) \to \infty$)
has a connected component of size $\Theta(f(n))$ with probability
$1 - \exp(-\Omega(f(n)^{(3 - \tau) / 2}))$. -/
theorem corollary_partial_giant_torus {d : ℕ} {τ lam : ℝ}
    (hd : 0 < d) (hτ : 2 < τ) (hτ3 : τ < 3) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf_atTop : Tendsto f atTop atTop) :
    ∃ c₁ > 0, ∃ c₂ ≥ c₁, ∃ c₃ > 0,
      ∀ᶠ n : ℝ in atTop, ∀ C : Cell d, C.width = (f n / n) ^ (1 / (d : ℝ)) →
        1 - Real.exp (-c₃ * (f n) ^ ((3 - τ) / 2)) ≤
          ((poissonListLaw n.toNNReal (vertexLaw d τ)).map
            (fun pts ↦ mkTorusThresholdGraph n d lam
              (filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts))).real
            {G : FiniteGraph | G.HasComponentOfSizeIn (c₁ * f n) (c₂ * f n)} := by
  obtain ⟨c₁, hc₁, c₃, hc₃, hev⟩ := threshold_giant_with_size_bound hd hτ hτ3 hlam
  refine ⟨min c₁ 2, lt_min hc₁ (by norm_num), 2, min_le_right _ _, c₃, hc₃, ?_⟩
  filter_upwards [hf_atTop.eventually hev, eventually_gt_atTop (0 : ℝ),
    hf_atTop.eventually_gt_atTop 0] with n hfn_thm hn hfn_pos C hwidth
  have hτ1 : 1 < τ := by linarith
  let _ := isProbabilityMeasure_weightMeasure hτ1
  let _ := isProbabilityMeasure_vertexLaw d hτ1
  have hfilt_meas : Measurable (filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet)) :=
    measurable_filterPointList (measurable_fst C.measurableSet_toSet)
  have hsub_law :
      (poissonListLaw n.toNNReal (vertexLaw d τ)).map
          (fun pts ↦ mkThresholdGraph n d lam
            (filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts)) =
        thresholdGirgLaw (f n) d τ lam := by
    have h6 := lemma_subgraph_in_cell_is_girg hd hn hfn_pos hτ1 hlam (T := 0) C hwidth
    rw [girgGraphLaw_zero (f n) d hτ1 lam] at h6
    rw [← h6, girgSampleLaw_eq_prod]
    have hfn_eq : inducedSubgraphOnSet C.toSet n lam 0 =
        (fun pts : PointList (VertexState d) ↦
          mkThresholdGraph n d lam
            (filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts)) ∘ Prod.fst := by
      funext ω
      exact inducedSubgraphOnPred_zero (fun v : VertexState d ↦ v.1 ∈ C.toSet) n lam ω
    have hm_sub : Measurable (fun pts : PointList (VertexState d) ↦
        mkThresholdGraph n d lam (filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts)) :=
      (measurable_mkThresholdGraph n d lam).comp hfilt_meas
    rw [hfn_eq, ← Measure.map_map hm_sub measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  rw [← hsub_law] at hfn_thm
  exact torus_giant_prob_of_box hfilt_meas hfn_pos hfn_thm

/-- **Joint non-vacuity witness** on an intended-domain GIRG configuration
($d = 2$, $\tau = 5/2$, $\lambda = 1$, $T = 1/2$, cell $C = [0, 1/2]^2$, $f(n) = n / 4$),
confirming that the hypotheses of Lemmas 1–3, Theorem 4, Corollaries 5 & 7, and Lemma 6 are
jointly inhabited with non-degenerate objects. -/
theorem nonvacuity_girg_parameters :
    ∃ (d : ℕ) (τ lam T : ℝ) (C : Cell d) (f : ℝ → ℝ),
      0 < d ∧ 2 < τ ∧ τ < 3 ∧ 0 < lam ∧ 0 ≤ T ∧ T < 1 ∧
      Tendsto f atTop atTop ∧
      ∀ n : ℝ, 0 < n → C.width = (f n / n) ^ (1 / (d : ℝ)) := by
  let C : Cell 2 :=
    { corner := fun _ ↦ 0
      width := 1 / 2
      width_pos := by norm_num
      corner_nonneg := fun _ ↦ le_rfl
      corner_add_le_one := fun _ ↦ by norm_num }
  refine ⟨2, 5 / 2, 1, 1 / 2, C, fun n ↦ n / 4, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) tendsto_id
  · intro n hn
    change (1 / 2 : ℝ) = (n / 4 / n) ^ (1 / (2 : ℝ))
    have hdiv : n / 4 / n = (1 / 2 : ℝ) ^ (2 : ℕ) := by field_simp [hn.ne']; norm_num
    rw [hdiv, ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num

end Papers.arxiv_2306_09506
