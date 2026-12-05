module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorota Kepa-Maksymowicz, Yuri Kozitsky,
   "Uniqueness of Markov random fields with higher-order dependencies", arXiv:2304.11369,
   https://arxiv.org/abs/2304.11369, DOI: https://doi.org/10.1214/23-aihp1423. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.PreModification.Existence
public import Papers.arxiv_2304_11369.TemperedLineGraph

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong Uniqueness via Hypergraph Cluster Expansion (Sections 4.1–4.2)

Formalizes Sections 4.1–4.2 of Kępa-Maksymowicz–Kozitsky (`arXiv:2304.11369`):

1. **Hypergraph ball and boundary geometry (Section 4.1 `(Gc1)`, `(Gc3)`)**:
   - Vertex union `edgeUnion` (`⟨C⟩`) of a family of hyperedges.
   - Hypergraph vertex ball `vertexBall` (`Λ_{x, r} = ⟨B_r(e_x)⟩`), its finiteness under
     finite edges and locally finite line graph (`finite_vertexBall`), and the exact
     boundary-sphere identity `vertexBoundary_vertexBall_eq` (`(Gc3)`).
2. **Master cluster-expansion inequality (Section 4.2 `(Gc6)`–`(Gc21)`)**:
   - Path oscillation weight sum `pathOscWeightSum` over `H.lineGraph.ballSimplePaths e₀ r`.
   - Master cluster-expansion estimate `abs_boundarySpecKernel_real_sub_le_sum_pathOscWeightSum`,
     proving directly for every finite cylinder event `B` supported on `Γ : Finset ↥Δ` that there
     exists a finite volume `Λ ⊇ Γ` on which the boundary-conditioned specification
     `boundarySpecKernel` varies by at most
     `∑ e₀ ∈ E_Γ, pathOscWeightSum H δ e₀ (r e₀)` as the exterior boundary condition varies.
3. **Strong uniqueness (Lemma `1lm`)**:
   - General strong uniqueness criterion
     `eq_of_isVolDLRCompatible_boundarySpecKernel_of_tendsto_pathOscWeightSum` whenever
     `pathOscWeightSum` vanishes along some positive radius sequence at every hyperedge (reusable
     for both deterministic Theorem `1tm` and random-interaction Theorem `2tm`).
   - Exponential tail bound `pathOscWeightSum_le_exp_div` (`(Gc19)`) and vanishing along tempered
     sequences.
   - Lemma `1lm`: `strongUniqueness_of_tempered_pathLogOscBound` (uniqueness of DLR measures for
     every `γ^{Δ, ω}` without countability or Borel hypotheses) and
     `existsUnique_dlr_boundarySpecKernel_of_tempered_pathLogOscBound` (singleton `𝒢(γ^{Δ, ω})`
     on countable `V` and standard Borel `S`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2304_11369`:
- `edgeUnion`, `edgeUnion_def`, `mem_edgeUnion_iff`
- `vertexBall`, `vertexBall_def`, `mem_vertexBall_iff`, `finite_vertexBall`,
  `vertexBoundary_vertexBall_eq`
- `pathOscWeightSum`, `pathOscWeightSum_def`, `pathOscWeightSum_nonneg`
- `abs_boundarySpecKernel_real_sub_le_sum_pathOscWeightSum`
- `eq_of_isVolDLRCompatible_boundarySpecKernel_of_tendsto_pathOscWeightSum`
- `pathOscWeightSum_le_exp_div`, `tendsto_pathOscWeightSum_zero_of_tempered`
- `strongUniqueness_of_tempered_pathLogOscBound`,
  `existsUnique_dlr_boundarySpecKernel_of_tempered_pathLogOscBound`

## Source correspondence

In `main.tex` (Sections 4.1–4.2):
- `\label{Gc1}`: `Papers.arxiv_2304_11369.edgeUnion`,
  `Papers.arxiv_2304_11369.vertexBall`, `Papers.arxiv_2304_11369.finite_vertexBall`.
- `\label{Gc3}`: `Papers.arxiv_2304_11369.vertexBoundary_vertexBall_eq`.
- `\label{A}`, `\label{A2}`: `ProbabilityTheory.boundarySpecKernel`,
  `ProbabilityTheory.IsVolDLRCompatible` (from
  `PaperLib.Probability.StatisticalMechanics.PreModification.Existence`).
- `\label{1lm}`: `Papers.arxiv_2304_11369.strongUniqueness_of_tempered_pathLogOscBound`,
  `Papers.arxiv_2304_11369.existsUnique_dlr_boundarySpecKernel_of_tempered_pathLogOscBound`.
- `\label{Gc5}`, `\label{Gc20}`: internal steps and conclusion of
  `Papers.arxiv_2304_11369.abs_boundarySpecKernel_real_sub_le_sum_pathOscWeightSum`.
- `\label{Gc19}`: `Papers.arxiv_2304_11369.pathOscWeightSum_le_exp_div`,
  `Papers.arxiv_2304_11369.tendsto_pathOscWeightSum_zero_of_tempered`.

## Formalization Notes

Two discrepancies in Section 4 of `main.tex` are bypassed cleanly:

1. **False Proposition `1pn`**: Equality of single-site marginals does not imply
   equality of DLR measures even for strictly positive bounded pre-modification specifications.
   Here `Lemma 1lm` is proved directly for all finite cylinder events via the full `D_+` cluster
   expansion (`abs_boundarySpecKernel_real_sub_le_sum_pathOscWeightSum`) and `π`-system
   uniqueness (`ext_of_generate_finite`), completely avoiding Proposition `1pn`.
2. **Slip `e_x ∉ Ď_k` in `(Gc15)`**: In the source, `e_x` is removed from `Ď_k`
   before expanding `∏ (1 + Γ_e)` while `(Gc15)` pulls out `Γ_{A_ϑ}` including `e_x`. Expanding
   over the full interior-plus-exterior-fixed edge set `D_+` (including all edges touching `Γ`)
   makes every edge of every extracted path `ϑ` belong to `C ⊆ D_+`, yielding a completely
   rigorous bound (and even saving the factor of `2` in `(Gc16)` since `|1_B(ξ) - 1_B(η)| ≤ 1`).
-/

@[expose] public section

open Hypergraph MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology MeasureTheory Hypergraph

namespace Papers.arxiv_2304_11369

/-! ### Section 1: Hypergraph ball and boundary geometry -/

section BallGeometry

variable {V : Type*}

/-- Vertex union `⟨C⟩ = ⋃ e ∈ C, e` of a collection `C` of hyperedges of `H`. -/
def edgeUnion (H : Hypergraph V) (C : Set ↥E(H)) : Set V :=
  ⋃ e ∈ C, e.1

/-- Definitional expansion of `edgeUnion`. -/
lemma edgeUnion_def (H : Hypergraph V) (C : Set ↥E(H)) :
    edgeUnion H C = ⋃ e ∈ C, e.1 := rfl

/-- Membership characterization for `edgeUnion`. -/
@[simp, grind =]
theorem mem_edgeUnion_iff {H : Hypergraph V} {C : Set ↥E(H)} {v : V} :
    v ∈ edgeUnion H C ↔ ∃ e ∈ C, v ∈ e.1 := by
  simp [edgeUnion]

/-- Hypergraph vertex ball `Λ_{x, r} = ⟨B_r(e₀)⟩` of radius `r` around a hyperedge `e₀`
(`(Gc1)`). -/
def vertexBall (H : Hypergraph V) (e₀ : ↥E(H)) (r : ℕ) : Set V :=
  edgeUnion H (H.lineGraph.metricBall e₀ r)

/-- Definitional expansion of `vertexBall`. -/
lemma vertexBall_def (H : Hypergraph V) (e₀ : ↥E(H)) (r : ℕ) :
    vertexBall H e₀ r = edgeUnion H (H.lineGraph.metricBall e₀ r) := rfl

/-- Membership characterization for `vertexBall`. -/
@[simp, grind =]
theorem mem_vertexBall_iff {H : Hypergraph V} {e₀ : ↥E(H)} {r : ℕ} {v : V} :
    v ∈ vertexBall H e₀ r ↔ ∃ e : ↥E(H), H.lineGraph.edist e₀ e ≤ r ∧ v ∈ e.1 := by
  simp [vertexBall]

/-- Every hypergraph vertex ball `vertexBall H e₀ r` is finite when `H` has finite edges and a
locally finite line graph. -/
theorem finite_vertexBall (H : Hypergraph V) (hfin : ∀ e ∈ E(H), e.Finite)
    [H.lineGraph.LocallyFinite] (e₀ : ↥E(H)) (r : ℕ) :
    (vertexBall H e₀ r).Finite :=
  (H.lineGraph.finite_metricBall e₀ r).biUnion fun e _ ↦ hfin e.1 e.2

/-- Exact exterior vertex boundary of a hypergraph vertex ball `(Gc3)`:
`∂(vertexBall H e₀ r) = ⟨S_{r + 1}(e₀)⟩ \ vertexBall H e₀ r`. -/
theorem vertexBoundary_vertexBall_eq (H : Hypergraph V) (e₀ : ↥E(H)) (r : ℕ) :
    H.vertexBoundary (vertexBall H e₀ r) =
      edgeUnion H {e : ↥E(H) | H.lineGraph.edist e₀ e = ((r + 1 : ℕ) : ℕ∞)} \
        vertexBall H e₀ r := by
  ext y
  simp only [mem_vertexBoundary_iff, mem_compl_iff, Set.mem_sdiff, mem_edgeUnion_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hy_not, x, hx_ball, e, he, hxe, hye⟩
    refine ⟨⟨⟨e, he⟩, ?_, hye⟩, hy_not⟩
    obtain ⟨f, hfd, hxf⟩ := mem_vertexBall_iff.mp hx_ball
    have hgt : (r : ℕ∞) < H.lineGraph.edist e₀ ⟨e, he⟩ := by
      by_contra hle
      exact hy_not (mem_vertexBall_iff.mpr ⟨⟨e, he⟩, le_of_not_gt hle, hye⟩)
    have hne : f ≠ ⟨e, he⟩ := fun heq ↦ by
      subst heq
      exact (not_le_of_gt hgt) hfd
    have hadj : H.lineGraph.Adj f ⟨e, he⟩ :=
      H.lineGraph_adj.mpr ⟨hne, ⟨x, hxf, hxe⟩⟩
    have hle_succ : H.lineGraph.edist e₀ ⟨e, he⟩ ≤ ((r + 1 : ℕ) : ℕ∞) :=
      H.lineGraph.adj_mem_metricBall_succ hfd hadj
    have hge_succ : ((r + 1 : ℕ) : ℕ∞) ≤ H.lineGraph.edist e₀ ⟨e, he⟩ := by
      cases h : H.lineGraph.edist e₀ ⟨e, he⟩ with
      | top => exact le_top
      | coe n =>
        rw [h] at hgt
        exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
    exact le_antisymm hle_succ hge_succ
  · rintro ⟨⟨e, hed, hye⟩, hy_not⟩
    refine ⟨hy_not, ?_⟩
    obtain ⟨p, hp⟩ := H.lineGraph.exists_walk_of_edist_eq_coe hed
    have hnp : ¬ p.Nil := fun hnil ↦ by
      have h0 : p.length = 0 := hnil.length_eq_zero
      omega
    let f : ↥E(H) := p.penultimate
    have hfd : H.lineGraph.edist e₀ f ≤ r := by
      have hlen : p.dropLast.length ≤ r := by
        have hdl := p.length_dropLast
        omega
      exact p.dropLast.edist_le.trans (Nat.cast_le.mpr hlen)
    have hadj : H.lineGraph.Adj f e := p.adj_penultimate hnp
    obtain ⟨x, hxf, hxe⟩ := (H.lineGraph_adj.mp hadj).2
    exact ⟨x, mem_vertexBall_iff.mpr ⟨f, hfd, hxf⟩, e.1, e.2, hxe, hye⟩

end BallGeometry

/-! ### Section 2: Master cluster-expansion inequality -/

section PathOscWeightSum

variable {V : Type*}

/-- Path oscillation weight sum over all ball-constrained simple paths
`ϑ ∈ H.lineGraph.ballSimplePaths e₀ r`:
`∑ ϑ ∈ Θ_r(e₀), ∏ e ∈ supp(ϑ), (exp (2 * δ e) - 1)`. -/
noncomputable def pathOscWeightSum (H : Hypergraph V) [H.lineGraph.LocallyFinite]
    (δ : ↥E(H) → ℝ) (e₀ : ↥E(H)) (r : ℕ) : ℝ := by
  classical
  exact ∑ ϑ ∈ (H.lineGraph.finite_ballSimplePaths e₀ r).toFinset,
    ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1)

/-- Definitional expansion of `pathOscWeightSum`. -/
lemma pathOscWeightSum_def (H : Hypergraph V) [H.lineGraph.LocallyFinite]
    (δ : ↥E(H) → ℝ) (e₀ : ↥E(H)) (r : ℕ) :
    pathOscWeightSum H δ e₀ r = by
      classical
      exact ∑ ϑ ∈ (H.lineGraph.finite_ballSimplePaths e₀ r).toFinset,
        ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1) := rfl

/-- When `∀ e, 0 ≤ δ e`, `pathOscWeightSum H δ e₀ r` is nonnegative. -/
theorem pathOscWeightSum_nonneg (H : Hypergraph V) [H.lineGraph.LocallyFinite]
    {δ : ↥E(H) → ℝ} (hδ : ∀ e : ↥E(H), 0 ≤ δ e) (e₀ : ↥E(H)) (r : ℕ) :
    0 ≤ pathOscWeightSum H δ e₀ r := by
  classical
  rw [pathOscWeightSum_def]
  refine Finset.sum_nonneg fun ϑ _ ↦ Finset.prod_nonneg fun e _ ↦ ?_
  have h1 : (1 : ℝ) ≤ Real.exp (2 * δ e) := Real.one_le_exp (by linarith [hδ e])
  linarith

end PathOscWeightSum

section ClusterExpansionHelpers

variable {V : Type*}

/-- First-hit extraction along a walk: if a walk `w` in `G` starts at `e₀` and ends at a vertex
`e` with `G.edist e₀ e ≥ r`, then `w` visits some vertex `f` at exact distance `r` from `e₀`
such that the prefix walk `q : G.Walk e₀ f` stays inside `G.metricBall e₀ r` and satisfies
`q.support ⊆ w.support`. -/
private lemma exists_prefix_walk_edist_eq {G : SimpleGraph V} {e₀ e : V} {r : ℕ}
    (w : G.Walk e₀ e) (hge : (r : ℕ∞) ≤ G.edist e₀ e) :
    ∃ (f : V) (q : G.Walk e₀ f),
      G.edist e₀ f = r ∧
      (∀ v ∈ q.support, v ∈ G.metricBall e₀ r) ∧
      (∀ v ∈ q.support, v ∈ w.support) := by
  classical
  have haux : ∀ n : ℕ, ∀ (y : V) (p : G.Walk e₀ y), p.length = n → (r : ℕ∞) ≤ G.edist e₀ y →
      ∃ (f : V) (q : G.Walk e₀ f),
        G.edist e₀ f = r ∧
        (∀ v ∈ q.support, v ∈ G.metricBall e₀ r) ∧
        (∀ v ∈ q.support, v ∈ p.support) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y p hlen hy
      by_cases heq : G.edist e₀ y = r
      · by_cases hall : ∀ v ∈ p.support, v ∈ G.metricBall e₀ r
        · exact ⟨y, p, heq, hall, fun _ hv ↦ hv⟩
        · push Not at hall
          obtain ⟨v, hv_supp, hv_gt⟩ := hall
          have hv_not_ball : (r : ℕ∞) < G.edist e₀ v := lt_of_not_ge hv_gt
          have hvy : v ≠ y := fun h ↦ by subst h; exact (ne_of_gt hv_not_ball) heq
          have hlt_len : (p.takeUntil v hv_supp).length < n :=
            hlen ▸ p.length_takeUntil_lt_length hv_supp hvy
          obtain ⟨f, q, hfd, hq_ball, hq_sub⟩ :=
            ih _ hlt_len v (p.takeUntil v hv_supp) rfl hv_not_ball.le
          exact ⟨f, q, hfd, hq_ball, fun u hu ↦
            p.support_takeUntil_subset_support hv_supp (hq_sub u hu)⟩
      · have hgt : (r : ℕ∞) < G.edist e₀ y := lt_of_le_of_ne hy (Ne.symm heq)
        have hnp : ¬ p.Nil := fun hnil ↦ by
          have hy0 : e₀ = y := hnil.eq
          subst hy0
          simp at hgt
        let y' : V := p.penultimate
        have hadj : G.Adj y' y := p.adj_penultimate hnp
        have hlen_lt : p.dropLast.length < n := by
          have hdl := p.length_dropLast
          have hpos : 0 < p.length := by
            cases p with
            | nil => exact (hnp SimpleGraph.Walk.Nil.nil).elim
            | cons _ _ => simp
          omega
        have hy'_ge : (r : ℕ∞) ≤ G.edist e₀ y' := by
          by_contra hlt'
          have hle' : G.edist e₀ y' < r := lt_of_not_ge hlt'
          have hsucc_le : G.edist e₀ y ≤ (r : ℕ∞) := by
            cases hd : G.edist e₀ y' with
            | top => rw [hd] at hle'; exact (not_top_lt hle').elim
            | coe m =>
              rw [hd] at hle'
              have hm : m < r := Nat.cast_lt.mp hle'
              have h1 : G.edist y' y = 1 := G.edist_eq_one_iff_adj.mpr hadj
              calc G.edist e₀ y ≤ G.edist e₀ y' + G.edist y' y := G.edist_triangle
                _ = (m : ℕ∞) + 1 := by rw [hd, h1]
                _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
                _ ≤ (r : ℕ∞) := Nat.cast_le.mpr hm
          exact (not_le_of_gt hgt) hsucc_le
        obtain ⟨f, q, hfd, hq_ball, hq_sub⟩ := ih _ hlen_lt y' p.dropLast rfl hy'_ge
        have hdrop_sub : ∀ u ∈ p.dropLast.support, u ∈ p.support := by
          intro u hu
          have hpref : p.dropLast.support <+: p.support := by
            rw [SimpleGraph.Walk.support_dropLast hnp]
            exact List.dropLast_prefix p.support
          exact hpref.subset hu
        exact ⟨f, q, hfd, hq_ball, fun u hu ↦ hdrop_sub u (hq_sub u hu)⟩
  exact haux w.length e w rfl hge

/-- From a walk in `H.lineGraph` starting at `e₀` and reaching a vertex `e` with
`H.lineGraph.edist e₀ e ≥ r`, extract a simple path `ϑ ∈ H.lineGraph.ballSimplePaths e₀ r` whose
support is contained in `w.support`. -/
private lemma exists_ballSimplePath_subset_support {H : Hypergraph V} {e₀ e : ↥E(H)} {r : ℕ}
    (w : H.lineGraph.Walk e₀ e) (hge : (r : ℕ∞) ≤ H.lineGraph.edist e₀ e) :
    ∃ ϑ ∈ H.lineGraph.ballSimplePaths e₀ r, ∀ f ∈ ϑ.2.support, f ∈ w.support := by
  obtain ⟨f, q, hfd, hq_ball, hq_sub⟩ := exists_prefix_walk_edist_eq w hge
  let ϑ : Σ g : ↥E(H), H.lineGraph.Walk e₀ g := ⟨f, q.toPath⟩
  refine ⟨ϑ, ?_, fun g hg ↦ hq_sub g (q.support_toPath_subset_support hg)⟩
  rw [SimpleGraph.mem_ballSimplePaths_iff]
  refine ⟨q.toPath.2, ?_, fun g hg ↦ hq_ball g (q.support_toPath_subset_support hg)⟩
  have hle : (r : ℕ∞) ≤ (ϑ.2.length : ℕ∞) := hfd ▸ ϑ.2.edist_le
  exact Nat.cast_le.mp hle

/-- Lifting a nonempty walk in the vertex graph induced by `C : Finset ↥E(H)` to a walk in
`H.lineGraph` supported in `C`, starting at an edge containing the initial vertex and ending at
an edge containing the terminal vertex. -/
private lemma lift_vertex_walk_to_lineGraph {H : Hypergraph V} {ΛV : Finset V}
    {C : Finset ↥E(H)} {u v : ↥ΛV}
    (GC : SimpleGraph ↥ΛV)
    (hGC : ∀ a b : ↥ΛV, GC.Adj a b → ∃ e ∈ C, a.1 ∈ e.1 ∧ b.1 ∈ e.1)
    (p : GC.Walk u v) (hne : u ≠ v) :
    ∃ (e₁ e₂ : ↥E(H)) (w : H.lineGraph.Walk e₁ e₂),
      u.1 ∈ e₁.1 ∧ v.1 ∈ e₂.1 ∧ ∀ e ∈ w.support, e ∈ C := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c hab q ih =>
    obtain ⟨e_ab, he_abC, hae, hbe⟩ := hGC a b hab
    by_cases hbc : b = c
    · subst hbc
      exact ⟨e_ab, e_ab, SimpleGraph.Walk.nil, hae, hbe, fun e he ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at he
        rwa [he]⟩
    · obtain ⟨e₁, e₂, w, hbe₁, hce₂, hwC⟩ := ih hbc
      by_cases heq : e_ab = e₁
      · subst heq
        exact ⟨e_ab, e₂, w, hae, hce₂, hwC⟩
      · have hadj : H.lineGraph.Adj e_ab e₁ := H.lineGraph_adj.mpr ⟨heq, ⟨b.1, hbe, hbe₁⟩⟩
        refine ⟨e_ab, e₂, SimpleGraph.Walk.cons hadj w, hae, hce₂, fun e he ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at he
        rcases he with rfl | hew
        · exact he_abC
        · exact hwC e hew

/-- Involution on `ι ⊕ ι` swapping `Sum.inl i` and `Sum.inr i` for `i ∈ U`. -/
private noncomputable def coordSwapPerm {ι : Type*} (U : Set ι) : (ι ⊕ ι) ≃ (ι ⊕ ι) where
  toFun x := match x with
    | Sum.inl i => @ite (ι ⊕ ι) (i ∈ U) (Classical.propDecidable _) (Sum.inr i) (Sum.inl i)
    | Sum.inr i => @ite (ι ⊕ ι) (i ∈ U) (Classical.propDecidable _) (Sum.inl i) (Sum.inr i)
  invFun x := match x with
    | Sum.inl i => @ite (ι ⊕ ι) (i ∈ U) (Classical.propDecidable _) (Sum.inr i) (Sum.inl i)
    | Sum.inr i => @ite (ι ⊕ ι) (i ∈ U) (Classical.propDecidable _) (Sum.inl i) (Sum.inr i)
  left_inv x := by
    cases x with
    | inl i => by_cases hi : i ∈ U <;> simp [hi]
    | inr i => by_cases hi : i ∈ U <;> simp [hi]
  right_inv x := by
    cases x with
    | inl i => by_cases hi : i ∈ U <;> simp [hi]
    | inr i => by_cases hi : i ∈ U <;> simp [hi]

/-- Coordinate-swap measurable equivalence on `(ι → S) × (ι → S)` swapping coordinates `i ∈ U`
between the two factors, preserving `π.prod π` for any product probability measure
`π = Measure.pi (fun _ : ι ↦ χ)`. -/
private noncomputable def coordSwapEquiv {ι S : Type*} [MeasurableSpace S] (U : Set ι) :
    ((ι → S) × (ι → S)) ≃ᵐ ((ι → S) × (ι → S)) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ S)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι ↦ S) (coordSwapPerm U))).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ S))

private lemma coordSwapEquiv_apply_fst {ι S : Type*} [MeasurableSpace S] (U : Set ι)
    (ξ η : ι → S) (i : ι) :
    (coordSwapEquiv U (ξ, η)).1 i =
      @ite S (i ∈ U) (Classical.propDecidable _) (η i) (ξ i) := by
  change (Equiv.piCongrLeft (fun _ : ι ⊕ ι ↦ S) (coordSwapPerm U)
    ((Equiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ S)).symm (ξ, η))) (Sum.inl i) = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  change ((Equiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ S)).symm (ξ, η))
    ((coordSwapPerm U).symm (Sum.inl i)) = _
  by_cases hi : i ∈ U <;> simp [coordSwapPerm, hi]

private lemma coordSwapEquiv_apply_snd {ι S : Type*} [MeasurableSpace S] (U : Set ι)
    (ξ η : ι → S) (i : ι) :
    (coordSwapEquiv U (ξ, η)).2 i =
      @ite S (i ∈ U) (Classical.propDecidable _) (ξ i) (η i) := by
  change (Equiv.piCongrLeft (fun _ : ι ⊕ ι ↦ S) (coordSwapPerm U)
    ((Equiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ S)).symm (ξ, η))) (Sum.inr i) = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  change ((Equiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ S)).symm (ξ, η))
    ((coordSwapPerm U).symm (Sum.inr i)) = _
  by_cases hi : i ∈ U <;> simp [coordSwapPerm, hi]

private lemma measurePreserving_coordSwapEquiv {ι S : Type*} [Fintype ι] [MeasurableSpace S]
    (χ : Measure S) [IsProbabilityMeasure χ] (U : Set ι) :
    let π : Measure (ι → S) := Measure.pi fun _ : ι ↦ χ
    MeasurePreserving (coordSwapEquiv (S := S) U) (π.prod π) (π.prod π) := by
  intro π
  have h1 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ S)).symm
      (π.prod π) (Measure.pi fun _ : ι ⊕ ι ↦ χ) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι ↦ χ)
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι ↦ S) (coordSwapPerm U))
      (Measure.pi fun _ : ι ⊕ ι ↦ χ) (Measure.pi fun _ : ι ⊕ ι ↦ χ) :=
    measurePreserving_piCongrLeft (fun _ : ι ⊕ ι ↦ χ) (coordSwapPerm U)
  have h3 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ S))
      (Measure.pi fun _ : ι ⊕ ι ↦ χ) (π.prod π) :=
    measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ χ)
  exact h3.comp (h2.comp h1)

/-- Combinatorial inclusion-exclusion upper bound `(Gc15)` / `(Gc20)`: if every `C ∈ 𝒞`
(with `𝒞 ⊆ D.powerset`) contains some subset `A ∈ 𝒜` (where `𝒜` is a finite index family
mapped by `A : ι → Finset α`), and `g : α → ℝ` is nonnegative on `D` with `g e ≤ b e` on `D`,
then `∑ C ∈ 𝒞, ∏ e ∈ C, g e ≤ (∑ i ∈ 𝒜, ∏ e ∈ A i, b e) * ∏ e ∈ D, (1 + g e)`. -/
private lemma sum_prod_le_sum_witness_mul_prod_one_add {α ι : Type*}
    {D : Finset α} {𝒞 : Finset (Finset α)} (h𝒞 : ∀ C ∈ 𝒞, C ⊆ D)
    {𝒜 : Finset ι} {A : ι → Finset α}
    (hcover : ∀ C ∈ 𝒞, ∃ i ∈ 𝒜, A i ⊆ C)
    {g b : α → ℝ} (hg0 : ∀ e ∈ D, 0 ≤ g e) (hb0 : ∀ e : α, 0 ≤ b e)
    (hgb : ∀ e ∈ D, g e ≤ b e) :
    ∑ C ∈ 𝒞, ∏ e ∈ C, g e ≤
      (∑ i ∈ 𝒜, ∏ e ∈ A i, b e) * ∏ e ∈ D, (1 + g e) := by
  classical
  have hterm_nonneg : ∀ C ⊆ D, 0 ≤ ∏ e ∈ C, g e :=
    fun C hC ↦ Finset.prod_nonneg fun e he ↦ hg0 e (hC he)
  have h1 : ∑ C ∈ 𝒞, ∏ e ∈ C, g e ≤
      ∑ i ∈ 𝒜, ∑ C ∈ 𝒞.filter (fun C ↦ A i ⊆ C), ∏ e ∈ C, g e := by
    calc ∑ C ∈ 𝒞, ∏ e ∈ C, g e
        ≤ ∑ C ∈ 𝒞, ∑ i ∈ 𝒜.filter (fun i ↦ A i ⊆ C), ∏ e ∈ C, g e := by
          refine Finset.sum_le_sum fun C hC ↦ ?_
          obtain ⟨i₀, hi₀, hAi₀⟩ := hcover C hC
          have hi₀' : i₀ ∈ 𝒜.filter (fun i ↦ A i ⊆ C) := Finset.mem_filter.mpr ⟨hi₀, hAi₀⟩
          exact Finset.single_le_sum (fun _ _ ↦ hterm_nonneg C (h𝒞 C hC)) hi₀'
      _ = ∑ C ∈ 𝒞, ∑ i ∈ 𝒜, if A i ⊆ C then ∏ e ∈ C, g e else 0 := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          rw [Finset.sum_filter]
      _ = ∑ i ∈ 𝒜, ∑ C ∈ 𝒞, if A i ⊆ C then ∏ e ∈ C, g e else 0 := Finset.sum_comm
      _ = ∑ i ∈ 𝒜, ∑ C ∈ 𝒞.filter (fun C ↦ A i ⊆ C), ∏ e ∈ C, g e := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
  have h2 : ∀ i ∈ 𝒜,
      ∑ C ∈ 𝒞.filter (fun C ↦ A i ⊆ C), ∏ e ∈ C, g e ≤
        (∏ e ∈ A i, b e) * ∏ e ∈ D, (1 + g e) := by
    intro i _
    have hprod_nonneg : 0 ≤ ∏ e ∈ D, (1 + g e) :=
      Finset.prod_nonneg fun e he ↦ by linarith [hg0 e he]
    by_cases hAiD : A i ⊆ D
    · have hfact : ∀ C ∈ 𝒞.filter (fun C ↦ A i ⊆ C),
          ∏ e ∈ C, g e = (∏ e ∈ A i, g e) * ∏ e ∈ C \ A i, g e := fun C hC ↦ by
        rw [mul_comm, Finset.prod_sdiff (Finset.mem_filter.mp hC).2]
      rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum]
      have hsum_sdiff :
          ∑ C ∈ 𝒞.filter (fun C ↦ A i ⊆ C), ∏ e ∈ C \ A i, g e ≤
            ∑ R ∈ D.powerset, ∏ e ∈ R, g e := by
        let φ : Finset α → Finset α := fun C ↦ C \ A i
        have hinj : Set.InjOn φ (𝒞.filter (fun C ↦ A i ⊆ C) : Set (Finset α)) := by
          intro C₁ hC₁ C₂ hC₂ heq
          have h1s : A i ⊆ C₁ := (Finset.mem_filter.mp hC₁).2
          have h2s : A i ⊆ C₂ := (Finset.mem_filter.mp hC₂).2
          rw [← Finset.sdiff_union_of_subset h1s, ← Finset.sdiff_union_of_subset h2s]
          exact congrArg (· ∪ A i) heq
        have himg : (𝒞.filter (fun C ↦ A i ⊆ C)).image φ ⊆ D.powerset := by
          intro R hR
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hR
          exact Finset.mem_powerset.mpr
            (Finset.sdiff_subset.trans (h𝒞 C (Finset.mem_filter.mp hC).1))
        calc ∑ C ∈ 𝒞.filter (fun C ↦ A i ⊆ C), ∏ e ∈ C \ A i, g e
            = ∑ R ∈ (𝒞.filter (fun C ↦ A i ⊆ C)).image φ, ∏ e ∈ R, g e := by
              rw [Finset.sum_image (f := fun R ↦ ∏ e ∈ R, g e)
                (fun C₁ hC₁ C₂ hC₂ heq ↦ hinj hC₁ hC₂ heq)]
          _ ≤ ∑ R ∈ D.powerset, ∏ e ∈ R, g e :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun R hR _ ↦
                hterm_nonneg R (Finset.mem_powerset.mp hR)
      rw [← Finset.prod_one_add] at hsum_sdiff
      have hAi_le : ∏ e ∈ A i, g e ≤ ∏ e ∈ A i, b e :=
        Finset.prod_le_prod₀ (fun e he ↦ hg0 e (hAiD he)) (fun e he ↦ hgb e (hAiD he))
      calc (∏ e ∈ A i, g e) * ∑ C ∈ 𝒞.filter (fun C ↦ A i ⊆ C), ∏ e ∈ C \ A i, g e
          ≤ (∏ e ∈ A i, g e) * ∏ e ∈ D, (1 + g e) :=
            mul_le_mul_of_nonneg_left hsum_sdiff (hterm_nonneg (A i) hAiD)
        _ ≤ (∏ e ∈ A i, b e) * ∏ e ∈ D, (1 + g e) :=
            mul_le_mul_of_nonneg_right hAi_le hprod_nonneg
    · have hemp : 𝒞.filter (fun C ↦ A i ⊆ C) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro C hC hAiC
        exact hAiD (hAiC.trans (h𝒞 C hC))
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg (Finset.prod_nonneg fun e _ ↦ hb0 e) hprod_nonneg
  calc ∑ C ∈ 𝒞, ∏ e ∈ C, g e
      ≤ ∑ i ∈ 𝒜, ∑ C ∈ 𝒞.filter (fun C ↦ A i ⊆ C), ∏ e ∈ C, g e := h1
    _ ≤ ∑ i ∈ 𝒜, (∏ e ∈ A i, b e) * ∏ e ∈ D, (1 + g e) := Finset.sum_le_sum h2
    _ = (∑ i ∈ 𝒜, ∏ e ∈ A i, b e) * ∏ e ∈ D, (1 + g e) := (Finset.sum_mul _ _ _).symm

end ClusterExpansionHelpers

section MasterClusterInequality

variable {V S : Type*} [MeasurableSpace S]

/-- **Master cluster-expansion inequality (`(Gc6)`–`(Gc21)`)**:
For any locally finite hypergraph `H` with finite edges and locally finite line graph, any
pre-modification weight family `IsPreModWeights H h m M`, any reference probability measure `χ`,
any vertex subset `Δ`, exterior configuration `ω`, finite cylinder support `Γ : Finset ↥Δ`,
event `B` measurable with respect to `cylinderEvents (Γ : Set ↥Δ)`, and any radius assignment
`r : ↥E(H) → ℕ`, there exists a finite volume `Λ : Finset ↥Δ` containing `Γ` such that for all
exterior configurations `σΔ, σΔ' : ↥Δ → S`,
`|(γ^{Δ, ω}_Λ σΔ).real B - (γ^{Δ, ω}_Λ σΔ').real B|` is at most
`∑_{e₀ ∈ E_Γ} pathOscWeightSum H δ e₀ (r e₀)`. -/
theorem abs_boundarySpecKernel_real_sub_le_sum_pathOscWeightSum {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite]
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Δ : Set V) (ω : V → S) (Γ : Finset ↥Δ)
    {B : Set (↥Δ → S)}
    (hB : MeasurableSet[cylinderEvents (X := fun _ : ↥Δ ↦ S) (Γ : Set ↥Δ)] B)
    (r : ↥E(H) → ℕ) :
    ∃ Λ : Finset ↥Δ, Γ ⊆ Λ ∧ ∀ σΔ σΔ' : ↥Δ → S,
      |(boundarySpecKernel (preModKernel H hH h χ) Δ ω Λ σΔ).real B -
          (boundarySpecKernel (preModKernel H hH h χ) Δ ω Λ σΔ').real B| ≤
        ∑ e₀ ∈ H.edgesTouchingFinset hH (Γ.map ⟨Subtype.val, Subtype.val_injective⟩),
          pathOscWeightSum H (fun e ↦ preModLogOsc (m e) (M e)) e₀ (r e₀) := by
  classical
  have : Nonempty S := nonempty_of_isProbabilityMeasure χ
  let ΓV : Finset V := Γ.map ⟨Subtype.val, Subtype.val_injective⟩
  let E_Γ : Finset ↥E(H) := H.edgesTouchingFinset hH ΓV
  let ballUnion : Set V := ⋃ e₀ ∈ E_Γ, vertexBall H e₀ (r e₀)
  have hballUnion_fin : ballUnion.Finite :=
    E_Γ.finite_toSet.biUnion fun e₀ _ ↦ finite_vertexBall H hfin e₀ (r e₀)
  have hpre_fin : ((Subtype.val : ↥Δ → V) ⁻¹' ballUnion).Finite :=
    hballUnion_fin.preimage Subtype.val_injective.injOn
  let Λ : Finset ↥Δ := Γ ∪ hpre_fin.toFinset
  have hΓΛ : Γ ⊆ Λ := Finset.subset_union_left
  refine ⟨Λ, hΓΛ, fun σΔ σΔ' ↦ ?_⟩
  let ΛV : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
  have hΛV_sub_Δ : (ΛV : Set V) ⊆ Δ := by
    intro v hv
    obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    exact d.2
  have hΓV_sub_ΛV : ΓV ⊆ ΛV := Finset.map_subset_map.mpr hΓΛ
  have hball_sub_ΛV : ∀ e₀ ∈ E_Γ, vertexBall H e₀ (r e₀) ∩ Δ ⊆ (ΛV : Set V) := by
    intro e₀ he₀ v ⟨hv_ball, hvΔ⟩
    have hv_pre : (⟨v, hvΔ⟩ : ↥Δ) ∈ hpre_fin.toFinset := by
      rw [hpre_fin.mem_toFinset]
      exact Set.mem_biUnion he₀ hv_ball
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨v, hvΔ⟩, Finset.mem_union_right _ hv_pre, rfl⟩)
  let E_Λ : Finset ↥E(H) := H.edgesTouchingFinset hH ΛV
  let D₂ : Finset ↥E(H) := E_Λ.filter (fun e ↦ (e.1 ∩ (Δ \ (ΛV : Set V))).Nonempty)
  let D_plus : Finset ↥E(H) := E_Λ \ D₂
  have hD₂_sub : D₂ ⊆ E_Λ := Finset.filter_subset _ _
  have hD_plus_sub : D_plus ⊆ E_Λ := Finset.sdiff_subset
  have hD_disj : Disjoint D_plus D₂ := Finset.sdiff_disjoint
  have hD_union : D_plus ∪ D₂ = E_Λ := Finset.sdiff_union_of_subset hD₂_sub
  -- Normalized weights `(Gc6)`
  let hBar : ↥E(H) → (V → S) → ℝ := fun e ξ ↦ (h e ξ : ℝ) / (m e : ℝ)
  have hm_pos_r : ∀ e : ↥E(H), (0 : ℝ) < (m e : ℝ) := fun e ↦ NNReal.coe_pos.mpr (hw.m_pos e)
  have hM_pos_r : ∀ e : ↥E(H), (0 : ℝ) < (M e : ℝ) :=
    fun e ↦ NNReal.coe_pos.mpr ((hw.m_pos e).trans_le (hw.m_le_M e))
  have hhBar_ge_one : ∀ e ξ, 1 ≤ hBar e ξ := fun e ξ ↦
    (one_le_div (hm_pos_r e)).mpr (NNReal.coe_le_coe.mpr (hw.m_le e ξ))
  have hhBar_le_exp : ∀ e ξ, hBar e ξ ≤ Real.exp (preModLogOsc (m e) (M e)) := fun e ξ ↦ by
    rw [exp_preModLogOsc_eq (hw.m_pos e) ((hw.m_pos e).trans_le (hw.m_le_M e))]
    exact div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (hw.le_M e ξ)) (hm_pos_r e).le
  have hhBar_meas : ∀ e : ↥E(H), Measurable (hBar e) := fun e ↦
    (NNReal.continuous_coe.measurable.comp (hw.measurable e)).div_const (m e : ℝ)
  have hhBar_eqOn : ∀ e {ξ₁ ξ₂ : V → S}, (∀ v ∈ e.1, ξ₁ v = ξ₂ v) → hBar e ξ₁ = hBar e ξ₂ :=
    fun e _ _ heq ↦ by simp only [hBar, hw.eq_of_eqOn e heq]
  -- Measure and configuration definitions
  let πΛ : Measure (↥ΛV → S) := Measure.pi fun _ : ↥ΛV ↦ χ
  have hπΛ_prob : IsProbabilityMeasure πΛ := inferInstance
  let σ : V → S := spliceSet Δ σΔ ω
  let σ' : V → S := spliceSet Δ σΔ' ω
  have hB_pi : MeasurableSet B := cylinderEvents_le_pi B hB
  -- Cylinder event indicator `fB` on `↥ΛV → S` is independent of exterior `σΔ`
  have hmeas_dom : Measurable (Δ.domRestrict : (V → S) → (↥Δ → S)) :=
    measurable_pi_iff.mpr fun d ↦ measurable_pi_apply d.1
  let fB : (↥ΛV → S) → ℝ := fun ξ ↦
    B.indicator (1 : (↥Δ → S) → ℝ) (Δ.domRestrict (patchFinset ΛV ξ ω))
  have hfB_meas : Measurable fB :=
    (measurable_one.indicator hB_pi).comp
      (hmeas_dom.comp (measurable_patchFinset_left ΛV ω))
  have hfB_eq_of_splice : ∀ (τΔ : ↥Δ → S) (ξ : ↥ΛV → S),
      B.indicator (1 : (↥Δ → S) → ℝ) (Δ.domRestrict (patchFinset ΛV ξ (spliceSet Δ τΔ ω))) =
        fB ξ := by
    intro τΔ ξ
    obtain ⟨B₀, _, hB₀⟩ := (cylinderEvents_eq_comap_restrict (Ξ := fun _ : ↥Δ ↦ S) (Γ : Set ↥Δ) ▸
      hB : MeasurableSet[MeasurableSpace.comap (fun (x : ↥Δ → S) (k : ↥(Γ : Set ↥Δ)) ↦ x k.1)
        inferInstance] B)
    have hagree :
        (fun k : ↥(Γ : Set ↥Δ) ↦ Δ.domRestrict (patchFinset ΛV ξ (spliceSet Δ τΔ ω)) k.1) =
        fun k : ↥(Γ : Set ↥Δ) ↦ Δ.domRestrict (patchFinset ΛV ξ ω) k.1 := by
      ext k
      have hkΛV : k.1.1 ∈ ΛV := Finset.mem_map.mpr ⟨k.1, hΓΛ k.2, rfl⟩
      simp [Set.domRestrict_apply, hkΛV]
    have hiff : Δ.domRestrict (patchFinset ΛV ξ (spliceSet Δ τΔ ω)) ∈ B ↔
        Δ.domRestrict (patchFinset ΛV ξ ω) ∈ B := by
      rw [← hB₀, mem_preimage, mem_preimage, hagree]
    exact indicator_const_eq_indicator_const hiff
  have hfB_bdd : ∀ ξ, 0 ≤ fB ξ ∧ fB ξ ≤ 1 := fun ξ ↦ by
    dsimp only [fB]
    by_cases hmem : Δ.domRestrict (patchFinset ΛV ξ ω) ∈ B <;> simp [hmem]
  have hfB_sub_abs : ∀ ξ η, |fB ξ - fB η| ≤ 1 := fun ξ η ↦
    abs_le.mpr ⟨by linarith [(hfB_bdd ξ).1, (hfB_bdd η).2],
      by linarith [(hfB_bdd ξ).2, (hfB_bdd η).1]⟩
  -- For `e ∈ D_plus`, `patchFinset ΛV ξ (spliceSet Δ τΔ ω)` agrees with `patchFinset ΛV ξ ω` on `e`
  have hD_plus_eq_ω : ∀ e ∈ D_plus, ∀ (τΔ : ↥Δ → S) (ξ : ↥ΛV → S),
      hBar e (patchFinset ΛV ξ (spliceSet Δ τΔ ω)) = hBar e (patchFinset ΛV ξ ω) := by
    intro e he τΔ ξ
    refine hhBar_eqOn e fun v hv ↦ ?_
    by_cases hvΛ : v ∈ ΛV
    · simp [hvΛ]
    · have hv_notΔ : v ∉ Δ := by
        intro hvΔ
        have heD₂ : e ∈ D₂ := Finset.mem_filter.mpr
          ⟨hD_plus_sub he, ⟨v, hv, hvΔ, Finset.mem_coe.not.mpr hvΛ⟩⟩
        exact (Finset.mem_sdiff.mp he).2 heD₂
      simp [hvΛ, hv_notΔ]
  -- Normalized product weight and partition function `(Gc7)`, `(Gc8)`
  let W : (V → S) → (↥ΛV → S) → ℝ := fun τ ξ ↦ ∏ e ∈ E_Λ, hBar e (patchFinset ΛV ξ τ)
  let Z : (V → S) → ℝ := fun τ ↦ ∫ ξ, W τ ξ ∂πΛ
  have hW_meas : ∀ τ, Measurable (W τ) := fun τ ↦
    Finset.measurable_prod E_Λ fun e _ ↦ (hhBar_meas e).comp (measurable_patchFinset_left ΛV τ)
  have hW_ge_one : ∀ τ ξ, 1 ≤ W τ ξ := fun τ ξ ↦ by
    simpa [W] using Finset.prod_le_prod₀ (s := E_Λ) (f := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one) (fun e _ ↦ hhBar_ge_one e (patchFinset ΛV ξ τ))
  have hW_le_C : ∀ τ ξ, W τ ξ ≤ ∏ e ∈ E_Λ, Real.exp (preModLogOsc (m e) (M e)) := fun τ ξ ↦
    Finset.prod_le_prod₀ (fun e _ ↦ by linarith [hhBar_ge_one e (patchFinset ΛV ξ τ)])
      (fun e _ ↦ hhBar_le_exp e _)
  have hW_int : ∀ τ, Integrable (W τ) πΛ := fun τ ↦
    Integrable.of_bound (hW_meas τ).aestronglyMeasurable
      (∏ e ∈ E_Λ, Real.exp (preModLogOsc (m e) (M e)))
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by linarith [hW_ge_one τ ξ])]; exact hW_le_C τ ξ)
  have hZ_pos : ∀ τ, 0 < Z τ := fun τ ↦ by
    have h1 : (1 : ℝ) ≤ Z τ := by
      calc (1 : ℝ) = ∫ _ : ↥ΛV → S, (1 : ℝ) ∂πΛ := by simp
        _ ≤ ∫ ξ, W τ ξ ∂πΛ := integral_mono (integrable_const 1) (hW_int τ) (hW_ge_one τ)
    linarith
  -- Express `(boundarySpecKernel ... Δ ω Λ τΔ).real B` via normalized weights `W` and `Z`
  have hker_eq : ∀ τΔ : ↥Δ → S,
      (boundarySpecKernel (preModKernel H hH h χ) Δ ω Λ τΔ).real B =
        (∫ ξ, W (spliceSet Δ τΔ ω) ξ * fB ξ ∂πΛ) / Z (spliceSet Δ τΔ ω) := by
    intro τΔ
    let τ : V → S := spliceSet Δ τΔ ω
    let mProd : ℝ := ∏ e ∈ E_Λ, (m e : ℝ)
    have hmProd_pos : 0 < mProd := Finset.prod_pos fun e _ ↦ hm_pos_r e
    have hprod_eq : ∀ ξ : ↥ΛV → S,
        (preModProdWeight H hH h ΛV (patchFinset ΛV ξ τ) : ℝ) = mProd * W τ ξ := fun ξ ↦ by
      simp only [preModProdWeight_def, NNReal.coe_prod, W, hBar, mProd, E_Λ]
      rw [Finset.prod_div_distrib, mul_div_cancel₀ _ hmProd_pos.ne']
    have hZ_rel : (preModPartition H hH h χ ΛV τ).toReal = mProd * Z τ := by
      have hmeas_w : Measurable fun ξ : ↥ΛV → S ↦
          (preModProdWeight H hH h ΛV (patchFinset ΛV ξ τ) : ℝ≥0∞) :=
        (measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw ΛV)).comp
          (measurable_patchFinset_left ΛV τ)
      rw [preModPartition_def,
        ← integral_toReal hmeas_w.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
      simp_rw [ENNReal.coe_toReal, hprod_eq]
      exact integral_const_mul mProd (W τ)
    have hpre_B : MeasurableSet (Δ.domRestrict ⁻¹' B) := hmeas_dom hB_pi
    rw [boundarySpecKernel_apply, measureReal_def, Measure.map_apply hmeas_dom hB_pi,
      ← measureReal_def, ← integral_indicator_one hpre_B,
      integral_preModKernel hH hw χ ΛV τ (measurable_one.indicator hpre_B)]
    have hnum_eq :
        ∫ x, (preModProdWeight H hH h ΛV x : ℝ) * (Δ.domRestrict ⁻¹' B).indicator 1 x
            ∂(preModRefKernel χ ΛV τ) =
          mProd * ∫ ξ, W τ ξ * fB ξ ∂πΛ := by
      have hm_in : Measurable fun x : V → S ↦
          (preModProdWeight H hH h ΛV x : ℝ) * (Δ.domRestrict ⁻¹' B).indicator 1 x :=
        (NNReal.continuous_coe.measurable.comp (measurable_preModProdWeight hH hw ΛV)).mul
          (measurable_one.indicator hpre_B)
      rw [integral_preModRefKernel χ ΛV τ hm_in, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      have hind :
          (Δ.domRestrict ⁻¹' B).indicator (1 : (V → S) → ℝ) (patchFinset ΛV ξ τ) = fB ξ := by
        rw [← hfB_eq_of_splice τΔ ξ]
        by_cases hmem : patchFinset ΛV ξ τ ∈ Δ.domRestrict ⁻¹' B
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (mem_preimage.mp hmem)]; rfl
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt mem_preimage.mpr hmem)]
      rw [hprod_eq ξ, hind, mul_assoc]
    rw [hnum_eq, hZ_rel, mul_div_mul_left _ _ hmProd_pos.ne']
  -- Double integral representation `(Gc9)`
  let Γ_edge : ↥E(H) → (↥ΛV → S) → (↥ΛV → S) → ℝ := fun e ξ η ↦
    hBar e (patchFinset ΛV ξ ω) * hBar e (patchFinset ΛV η ω) - 1
  let Ψ : (↥ΛV → S) → (↥ΛV → S) → ℝ := fun ξ η ↦
    (∏ e ∈ D₂, hBar e (patchFinset ΛV ξ σ)) * (∏ e ∈ D₂, hBar e (patchFinset ΛV η σ'))
  have hΓ_nonneg : ∀ e ξ η, 0 ≤ Γ_edge e ξ η := fun e ξ η ↦ by
    have h1 : 1 ≤ hBar e (patchFinset ΛV ξ ω) := hhBar_ge_one e _
    have h2 : 1 ≤ hBar e (patchFinset ΛV η ω) := hhBar_ge_one e _
    dsimp only [Γ_edge]; nlinarith
  have hΓ_le : ∀ e ξ η, Γ_edge e ξ η ≤ Real.exp (2 * preModLogOsc (m e) (M e)) - 1 := fun e ξ η ↦ by
    have h1 : hBar e (patchFinset ΛV ξ ω) ≤ Real.exp (preModLogOsc (m e) (M e)) := hhBar_le_exp e _
    have h2 : hBar e (patchFinset ΛV η ω) ≤ Real.exp (preModLogOsc (m e) (M e)) := hhBar_le_exp e _
    have hp1 : 0 ≤ hBar e (patchFinset ΛV ξ ω) := by linarith [hhBar_ge_one e (patchFinset ΛV ξ ω)]
    have hprod : hBar e (patchFinset ΛV ξ ω) * hBar e (patchFinset ΛV η ω) ≤
        Real.exp (2 * preModLogOsc (m e) (M e)) := by
      calc hBar e (patchFinset ΛV ξ ω) * hBar e (patchFinset ΛV η ω)
          ≤ Real.exp (preModLogOsc (m e) (M e)) * Real.exp (preModLogOsc (m e) (M e)) :=
            mul_le_mul h1 h2 (by linarith [hhBar_ge_one e (patchFinset ΛV η ω)])
              (Real.exp_pos _).le
        _ = Real.exp (2 * preModLogOsc (m e) (M e)) := by rw [← Real.exp_add, two_mul]
    dsimp only [Γ_edge]; linarith
  have hΨ_nonneg : ∀ ξ η, 0 ≤ Ψ ξ η := fun ξ η ↦
    mul_nonneg (Finset.prod_nonneg fun e _ ↦ by linarith [hhBar_ge_one e (patchFinset ΛV ξ σ)])
      (Finset.prod_nonneg fun e _ ↦ by linarith [hhBar_ge_one e (patchFinset ΛV η σ')])
  have hW_prod_factor : ∀ ξ η,
      W σ ξ * W σ' η = (∏ e ∈ D_plus, (1 + Γ_edge e ξ η)) * Ψ ξ η := by
    intro ξ η
    have hσ : W σ ξ = (∏ e ∈ D_plus, hBar e (patchFinset ΛV ξ ω)) *
        (∏ e ∈ D₂, hBar e (patchFinset ΛV ξ σ)) := by
      dsimp only [W]
      rw [← hD_union, Finset.prod_union hD_disj]
      congr 1
      exact Finset.prod_congr rfl fun e he ↦ hD_plus_eq_ω e he σΔ ξ
    have hσ' : W σ' η = (∏ e ∈ D_plus, hBar e (patchFinset ΛV η ω)) *
        (∏ e ∈ D₂, hBar e (patchFinset ΛV η σ')) := by
      dsimp only [W]
      rw [← hD_union, Finset.prod_union hD_disj]
      congr 1
      exact Finset.prod_congr rfl fun e he ↦ hD_plus_eq_ω e he σΔ' η
    have hD_plus_eq : (∏ e ∈ D_plus, hBar e (patchFinset ΛV ξ ω)) *
        (∏ e ∈ D_plus, hBar e (patchFinset ΛV η ω)) = ∏ e ∈ D_plus, (1 + Γ_edge e ξ η) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e _ ↦ by dsimp only [Γ_edge]; ring
    rw [hσ, hσ']
    dsimp only [Ψ]
    calc ((∏ e ∈ D_plus, hBar e (patchFinset ΛV ξ ω)) * ∏ e ∈ D₂, hBar e (patchFinset ΛV ξ σ)) *
          ((∏ e ∈ D_plus, hBar e (patchFinset ΛV η ω)) * ∏ e ∈ D₂, hBar e (patchFinset ΛV η σ'))
        = ((∏ e ∈ D_plus, hBar e (patchFinset ΛV ξ ω)) *
            (∏ e ∈ D_plus, hBar e (patchFinset ΛV η ω))) *
          ((∏ e ∈ D₂, hBar e (patchFinset ΛV ξ σ)) * (∏ e ∈ D₂, hBar e (patchFinset ΛV η σ'))) :=
          by ring
      _ = (∏ e ∈ D_plus, (1 + Γ_edge e ξ η)) *
          ((∏ e ∈ D₂, hBar e (patchFinset ΛV ξ σ)) * (∏ e ∈ D₂, hBar e (patchFinset ΛV η σ'))) :=
          by rw [hD_plus_eq]
  -- Product integral formulas for numerator and denominator
  let π₂ : Measure ((↥ΛV → S) × (↥ΛV → S)) := πΛ.prod πΛ
  have hZ_prod_eq : Z σ * Z σ' = ∫ p, (∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2 ∂π₂ := by
    rw [show Z σ * Z σ' = ∫ p, W σ p.1 * W σ' p.2 ∂π₂ from (integral_prod_mul (W σ) (W σ')).symm]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ hW_prod_factor p.1 p.2)
  have hdiff_num :
      (∫ ξ, W σ ξ * fB ξ ∂πΛ) * Z σ' - (∫ η, W σ' η * fB η ∂πΛ) * Z σ =
        ∫ p, (fB p.1 - fB p.2) * (∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2 ∂π₂ := by
    have hWf_int : ∀ τ, Integrable (fun ξ ↦ W τ ξ * fB ξ) πΛ := fun τ ↦
      Integrable.of_bound ((hW_meas τ).mul hfB_meas).aestronglyMeasurable
        (∏ e ∈ E_Λ, Real.exp (preModLogOsc (m e) (M e)))
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hW_ge_one τ ξ]) (hfB_bdd ξ).1)]
          exact (mul_le_of_le_one_right (by linarith [hW_ge_one τ ξ]) (hfB_bdd ξ).2).trans
            (hW_le_C τ ξ))
    have h1 : (∫ ξ, W σ ξ * fB ξ ∂πΛ) * Z σ' =
        ∫ p, (W σ p.1 * fB p.1) * W σ' p.2 ∂π₂ := (integral_prod_mul _ _).symm
    have h2 : (∫ η, W σ' η * fB η ∂πΛ) * Z σ =
        ∫ p, W σ p.1 * (W σ' p.2 * fB p.2) ∂π₂ := by
      rw [mul_comm, ← integral_prod_mul]
    rw [h1, h2, ← integral_sub ((hWf_int σ).mul_prod (hW_int σ'))
      ((hW_int σ).mul_prod (hWf_int σ'))]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have hfac := hW_prod_factor p.1 p.2
    calc (W σ p.1 * fB p.1) * W σ' p.2 - W σ p.1 * (W σ' p.2 * fB p.2)
        = (fB p.1 - fB p.2) * (W σ p.1 * W σ' p.2) := by ring
      _ = (fB p.1 - fB p.2) * (∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2 := by
          rw [hfac]; ring
  -- Cluster expansion `(Gc12)`: expand `∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)`
  let term : Finset ↥E(H) → (↥ΛV → S) × (↥ΛV → S) → ℝ := fun C p ↦
    (fB p.1 - fB p.2) * (∏ e ∈ C, Γ_edge e p.1 p.2) * Ψ p.1 p.2
  have hΓ_meas : ∀ e, Measurable (fun p : (↥ΛV → S) × (↥ΛV → S) ↦ Γ_edge e p.1 p.2) := fun e ↦
    (((hhBar_meas e).comp ((measurable_patchFinset_left ΛV ω).comp measurable_fst)).mul
      ((hhBar_meas e).comp ((measurable_patchFinset_left ΛV ω).comp measurable_snd))).sub
      measurable_const
  have hΨ_meas : Measurable (fun p : (↥ΛV → S) × (↥ΛV → S) ↦ Ψ p.1 p.2) :=
    (Finset.measurable_prod D₂ fun e _ ↦
      (hhBar_meas e).comp ((measurable_patchFinset_left ΛV σ).comp measurable_fst)).mul
      (Finset.measurable_prod D₂ fun e _ ↦
        (hhBar_meas e).comp ((measurable_patchFinset_left ΛV σ').comp measurable_snd))
  have hterm_int : ∀ C ∈ D_plus.powerset, Integrable (term C) π₂ := fun C _ ↦ by
    have hm : Measurable (term C) :=
      (((hfB_meas.comp measurable_fst).sub (hfB_meas.comp measurable_snd)).mul
        (Finset.measurable_prod C fun e _ ↦ hΓ_meas e)).mul hΨ_meas
    let M₁ : ℝ := (∏ e ∈ C, (Real.exp (2 * preModLogOsc (m e) (M e)) - 1)) *
      (∏ e ∈ D₂, Real.exp (preModLogOsc (m e) (M e))) *
      (∏ e ∈ D₂, Real.exp (preModLogOsc (m e) (M e)))
    refine Integrable.of_bound hm.aestronglyMeasurable M₁ (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun e _ ↦ hΓ_nonneg e p.1 p.2),
      abs_of_nonneg (hΨ_nonneg p.1 p.2)]
    have hprodΓ : ∏ e ∈ C, Γ_edge e p.1 p.2 ≤
        ∏ e ∈ C, (Real.exp (2 * preModLogOsc (m e) (M e)) - 1) :=
      Finset.prod_le_prod₀ (fun e _ ↦ hΓ_nonneg e p.1 p.2) (fun e _ ↦ hΓ_le e p.1 p.2)
    have hΨ_le : Ψ p.1 p.2 ≤
        (∏ e ∈ D₂, Real.exp (preModLogOsc (m e) (M e))) *
          (∏ e ∈ D₂, Real.exp (preModLogOsc (m e) (M e))) :=
      mul_le_mul
        (Finset.prod_le_prod₀ (fun e _ ↦ by linarith [hhBar_ge_one e (patchFinset ΛV p.1 σ)])
          (fun e _ ↦ hhBar_le_exp e _))
        (Finset.prod_le_prod₀ (fun e _ ↦ by linarith [hhBar_ge_one e (patchFinset ΛV p.2 σ')])
          (fun e _ ↦ hhBar_le_exp e _))
        (Finset.prod_nonneg fun e _ ↦ by linarith [hhBar_ge_one e (patchFinset ΛV p.2 σ')])
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    have h1 : |fB p.1 - fB p.2| * (∏ e ∈ C, Γ_edge e p.1 p.2) ≤
        ∏ e ∈ C, (Real.exp (2 * preModLogOsc (m e) (M e)) - 1) := by
      calc |fB p.1 - fB p.2| * (∏ e ∈ C, Γ_edge e p.1 p.2)
          ≤ 1 * (∏ e ∈ C, Γ_edge e p.1 p.2) :=
            mul_le_mul_of_nonneg_right (hfB_sub_abs p.1 p.2)
              (Finset.prod_nonneg fun e _ ↦ hΓ_nonneg e p.1 p.2)
        _ = ∏ e ∈ C, Γ_edge e p.1 p.2 := one_mul _
        _ ≤ ∏ e ∈ C, (Real.exp (2 * preModLogOsc (m e) (M e)) - 1) := hprodΓ
    calc |fB p.1 - fB p.2| * (∏ e ∈ C, Γ_edge e p.1 p.2) * Ψ p.1 p.2
        ≤ (∏ e ∈ C, (Real.exp (2 * preModLogOsc (m e) (M e)) - 1)) *
          ((∏ e ∈ D₂, Real.exp (preModLogOsc (m e) (M e))) *
            (∏ e ∈ D₂, Real.exp (preModLogOsc (m e) (M e)))) :=
          mul_le_mul h1 hΨ_le (hΨ_nonneg p.1 p.2)
            (Finset.prod_nonneg fun e _ ↦ by
              have hle := hΓ_le e p.1 p.2; linarith [hΓ_nonneg e p.1 p.2])
      _ = M₁ := by ring
  have hexpand :
      ∫ p, (fB p.1 - fB p.2) * (∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2 ∂π₂ =
        ∑ C ∈ D_plus.powerset, ∫ p, term C p ∂π₂ := by
    have hpt : (fun p : (↥ΛV → S) × (↥ΛV → S) ↦
        (fB p.1 - fB p.2) * (∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2) =
        fun p ↦ ∑ C ∈ D_plus.powerset, term C p := funext fun p ↦ by
      rw [Finset.prod_one_add, Finset.mul_sum, Finset.sum_mul]
    rw [hpt, integral_finsetSum _ hterm_int]
  -- Connectivity predicate `IsConnecting` via the simple graph `G_C` on `↥ΛV`
  let GC : Finset ↥E(H) → SimpleGraph ↥ΛV := fun C ↦
    { Adj := fun u v ↦ u ≠ v ∧ ∃ e ∈ C, u.1 ∈ e.1 ∧ v.1 ∈ e.1
      symm := ⟨fun _ _ ⟨hne, e, heC, hu, hv⟩ ↦ ⟨hne.symm, e, heC, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let IsConnecting : Finset ↥E(H) → Prop := fun C ↦
    ∃ u v : ↥ΛV, u.1 ∈ ΓV ∧ (∃ e' ∈ D₂, v.1 ∈ e'.1) ∧ (GC C).Reachable u v
  -- Antisymmetry cancellation: if `¬ IsConnecting C`, then `∫ p, term C p ∂π₂ = 0`
  have hcancel : ∀ C ∈ D_plus.powerset, ¬ IsConnecting C → ∫ p, term C p ∂π₂ = 0 := by
    intro C _ hnot
    let U : Set ↥ΛV := {w : ↥ΛV | ∃ u : ↥ΛV, u.1 ∈ ΓV ∧ (GC C).Reachable u w}
    let Φ := coordSwapEquiv (S := S) U
    have hmp : MeasurePreserving Φ π₂ π₂ := measurePreserving_coordSwapEquiv χ U
    have hΓ_sub_U : ∀ u : ↥ΛV, u.1 ∈ ΓV → u ∈ U := fun u hu ↦
      ⟨u, hu, SimpleGraph.Reachable.refl u⟩
    have hD₂_disj_U : ∀ e' ∈ D₂, ∀ w : ↥ΛV, w.1 ∈ e'.1 → w ∉ U := by
      intro e' he' w hw hwU
      rcases hwU with ⟨u, huΓ, hreach⟩
      exact hnot ⟨u, w, huΓ, ⟨e', he', hw⟩, hreach⟩
    have hC_closed : ∀ e ∈ C, (∀ w : ↥ΛV, w.1 ∈ e.1 → w ∈ U) ∨ (∀ w : ↥ΛV, w.1 ∈ e.1 → w ∉ U) := by
      intro e heC
      by_cases hex : ∃ w₀ : ↥ΛV, w₀.1 ∈ e.1 ∧ w₀ ∈ U
      · left
        obtain ⟨w₀, hw₀e, u, huΓ, hreach⟩ := hex
        intro w hwe
        by_cases heq : w₀ = w
        · exact heq ▸ ⟨u, huΓ, hreach⟩
        · have hadj : (GC C).Adj w₀ w := ⟨heq, e, heC, hw₀e, hwe⟩
          exact ⟨u, huΓ, hreach.trans hadj.reachable⟩
      · right
        push Not at hex
        exact hex
    have hneg : ∀ p : (↥ΛV → S) × (↥ΛV → S), term C (Φ p) = -term C p := by
      rintro ⟨ξ, η⟩
      dsimp only [term]
      have hfB_swap : fB (Φ (ξ, η)).1 = fB η ∧ fB (Φ (ξ, η)).2 = fB ξ := by
        obtain ⟨B₀, _, hB₀⟩ := (cylinderEvents_eq_comap_restrict (Ξ := fun _ : ↥Δ ↦ S)
          (Γ : Set ↥Δ) ▸ hB : MeasurableSet[MeasurableSpace.comap
            (fun (x : ↥Δ → S) (k : ↥(Γ : Set ↥Δ)) ↦ x k.1) inferInstance] B)
        have h1 : (fun k : ↥(Γ : Set ↥Δ) ↦ Δ.domRestrict (patchFinset ΛV (Φ (ξ, η)).1 ω) k.1) =
            fun k : ↥(Γ : Set ↥Δ) ↦ Δ.domRestrict (patchFinset ΛV η ω) k.1 := by
          ext k
          have hkΓV : k.1.1 ∈ ΓV := Finset.mem_map.mpr ⟨k.1, k.2, rfl⟩
          have hkΛV : k.1.1 ∈ ΛV := hΓV_sub_ΛV hkΓV
          have hkU : (⟨k.1.1, hkΛV⟩ : ↥ΛV) ∈ U := hΓ_sub_U ⟨k.1.1, hkΛV⟩ hkΓV
          simp only [Set.domRestrict_apply, patchFinset_of_mem _ _ hkΛV,
            coordSwapEquiv_apply_fst, Φ]
          rw [ite_eq_left hkU]
        have h2 : (fun k : ↥(Γ : Set ↥Δ) ↦ Δ.domRestrict (patchFinset ΛV (Φ (ξ, η)).2 ω) k.1) =
            fun k : ↥(Γ : Set ↥Δ) ↦ Δ.domRestrict (patchFinset ΛV ξ ω) k.1 := by
          ext k
          have hkΓV : k.1.1 ∈ ΓV := Finset.mem_map.mpr ⟨k.1, k.2, rfl⟩
          have hkΛV : k.1.1 ∈ ΛV := hΓV_sub_ΛV hkΓV
          have hkU : (⟨k.1.1, hkΛV⟩ : ↥ΛV) ∈ U := hΓ_sub_U ⟨k.1.1, hkΛV⟩ hkΓV
          simp only [Set.domRestrict_apply, patchFinset_of_mem _ _ hkΛV,
            coordSwapEquiv_apply_snd, Φ]
          rw [ite_eq_left hkU]
        exact ⟨indicator_const_eq_indicator_const (by rw [← hB₀, mem_preimage, mem_preimage, h1]),
          indicator_const_eq_indicator_const (by rw [← hB₀, mem_preimage, mem_preimage, h2])⟩
      have hΓ_swap : ∀ e ∈ C, Γ_edge e (Φ (ξ, η)).1 (Φ (ξ, η)).2 = Γ_edge e ξ η := by
        intro e heC
        rcases hC_closed e heC with hallU | hnoneU
        · have heq1 : hBar e (patchFinset ΛV (Φ (ξ, η)).1 ω) = hBar e (patchFinset ΛV η ω) :=
            hhBar_eqOn e fun v hv ↦ by
              by_cases hvΛ : v ∈ ΛV
              · simp only [patchFinset_of_mem _ _ hvΛ, coordSwapEquiv_apply_fst, Φ]
                rw [ite_eq_left (hallU ⟨v, hvΛ⟩ hv)]
              · simp [hvΛ]
          have heq2 : hBar e (patchFinset ΛV (Φ (ξ, η)).2 ω) = hBar e (patchFinset ΛV ξ ω) :=
            hhBar_eqOn e fun v hv ↦ by
              by_cases hvΛ : v ∈ ΛV
              · simp only [patchFinset_of_mem _ _ hvΛ, coordSwapEquiv_apply_snd, Φ]
                rw [ite_eq_left (hallU ⟨v, hvΛ⟩ hv)]
              · simp [hvΛ]
          dsimp only [Γ_edge]
          rw [heq1, heq2, mul_comm]
        · have heq1 : hBar e (patchFinset ΛV (Φ (ξ, η)).1 ω) = hBar e (patchFinset ΛV ξ ω) :=
            hhBar_eqOn e fun v hv ↦ by
              by_cases hvΛ : v ∈ ΛV
              · simp only [patchFinset_of_mem _ _ hvΛ, coordSwapEquiv_apply_fst, Φ]
                rw [ite_eq_right (hnoneU ⟨v, hvΛ⟩ hv)]
              · simp [hvΛ]
          have heq2 : hBar e (patchFinset ΛV (Φ (ξ, η)).2 ω) = hBar e (patchFinset ΛV η ω) :=
            hhBar_eqOn e fun v hv ↦ by
              by_cases hvΛ : v ∈ ΛV
              · simp only [patchFinset_of_mem _ _ hvΛ, coordSwapEquiv_apply_snd, Φ]
                rw [ite_eq_right (hnoneU ⟨v, hvΛ⟩ hv)]
              · simp [hvΛ]
          dsimp only [Γ_edge]
          rw [heq1, heq2]
      have hΨ_swap : Ψ (Φ (ξ, η)).1 (Φ (ξ, η)).2 = Ψ ξ η := by
        dsimp only [Ψ]
        congr 1
        · refine Finset.prod_congr rfl fun e' he' ↦ hhBar_eqOn e' fun v hv ↦ ?_
          by_cases hvΛ : v ∈ ΛV
          · simp only [patchFinset_of_mem _ _ hvΛ, coordSwapEquiv_apply_fst, Φ]
            rw [ite_eq_right (hD₂_disj_U e' he' ⟨v, hvΛ⟩ hv)]
          · simp [hvΛ]
        · refine Finset.prod_congr rfl fun e' he' ↦ hhBar_eqOn e' fun v hv ↦ ?_
          by_cases hvΛ : v ∈ ΛV
          · simp only [patchFinset_of_mem _ _ hvΛ, coordSwapEquiv_apply_snd, Φ]
            rw [ite_eq_right (hD₂_disj_U e' he' ⟨v, hvΛ⟩ hv)]
          · simp [hvΛ]
      rw [hfB_swap.1, hfB_swap.2, Finset.prod_congr rfl hΓ_swap, hΨ_swap]
      ring
    have heq_int : ∫ p, term C p ∂π₂ = -∫ p, term C p ∂π₂ := by
      calc ∫ p, term C p ∂π₂
          = ∫ p, term C (Φ p) ∂π₂ := (hmp.integral_comp' (g := term C)).symm
        _ = ∫ p, -term C p ∂π₂ := integral_congr_ae (Eventually.of_forall hneg)
        _ = -∫ p, term C p ∂π₂ := integral_neg _
    linarith
  -- Restrict sum to connecting clusters `𝒞 := D_plus.powerset.filter IsConnecting`
  let 𝒞 : Finset (Finset ↥E(H)) := D_plus.powerset.filter IsConnecting
  have hsum_eq_𝒞 : ∑ C ∈ D_plus.powerset, ∫ p, term C p ∂π₂ = ∑ C ∈ 𝒞, ∫ p, term C p ∂π₂ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    by_cases hconn : IsConnecting C
    · rw [ite_eq_left hconn]
    · rw [ite_eq_right hconn, hcancel C hC hconn]
  -- Path extraction for every `C ∈ 𝒞`
  let pathIdx : Finset (Σ e₀ : ↥E(H), Σ f : ↥E(H), H.lineGraph.Walk e₀ f) :=
    E_Γ.sigma fun e₀ ↦ (H.lineGraph.finite_ballSimplePaths e₀ (r e₀)).toFinset
  have hcover : ∀ C ∈ 𝒞, ∃ i ∈ pathIdx, i.2.2.support.toFinset ⊆ C := by
    intro C hC
    have hCD_plus : C ⊆ D_plus := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    obtain ⟨u, v, huΓ, ⟨e', he'D₂, hve'⟩, ⟨p⟩⟩ := (Finset.mem_filter.mp hC).2
    have huv : u ≠ v := by
      intro heq
      subst heq
      have he'EΓ : e' ∈ E_Γ := H.mem_edgesTouchingFinset_iff_exists.mpr ⟨u.1, huΓ, hve'⟩
      obtain ⟨z, hze', hzΔ, hznotΛ⟩ := (Finset.mem_filter.mp he'D₂).2
      have hzball : z ∈ vertexBall H e' (r e') :=
        mem_vertexBall_iff.mpr ⟨e', by simp, hze'⟩
      exact hznotΛ (hball_sub_ΛV e' he'EΓ ⟨hzball, hzΔ⟩)
    obtain ⟨e₁, e_m, w, hue₁, hve_m, hwC⟩ :=
      lift_vertex_walk_to_lineGraph (GC C) (fun _ _ h ↦ h.2) p huv
    have he₁EΓ : e₁ ∈ E_Γ := H.mem_edgesTouchingFinset_iff_exists.mpr ⟨u.1, huΓ, hue₁⟩
    have he_m_ne_e' : e_m ≠ e' := by
      intro heq
      have he_mC : e_m ∈ C := hwC e_m w.end_mem_support
      exact (Finset.mem_sdiff.mp (hCD_plus he_mC)).2 (heq ▸ he'D₂)
    have hadj_m_e' : H.lineGraph.Adj e_m e' :=
      H.lineGraph_adj.mpr ⟨he_m_ne_e', ⟨v.1, hve_m, hve'⟩⟩
    have he'_not_ball : ¬ H.lineGraph.edist e₁ e' ≤ (r e₁ : ℕ∞) := by
      intro hle
      obtain ⟨z, hze', hzΔ, hznotΛ⟩ := (Finset.mem_filter.mp he'D₂).2
      have hzball : z ∈ vertexBall H e₁ (r e₁) :=
        mem_vertexBall_iff.mpr ⟨e', hle, hze'⟩
      exact hznotΛ (hball_sub_ΛV e₁ he₁EΓ ⟨hzball, hzΔ⟩)
    have hdist_m : (r e₁ : ℕ∞) ≤ H.lineGraph.edist e₁ e_m := by
      by_contra hlt
      have hlt' : H.lineGraph.edist e₁ e_m < (r e₁ : ℕ∞) := lt_of_not_ge hlt
      cases hd : H.lineGraph.edist e₁ e_m with
      | top => rw [hd] at hlt'; exact (not_top_lt hlt').elim
      | coe d =>
        rw [hd] at hlt'
        have hd_lt : d < r e₁ := Nat.cast_lt.mp hlt'
        have hle' : H.lineGraph.edist e₁ e' ≤ (r e₁ : ℕ∞) := by
          calc H.lineGraph.edist e₁ e'
              ≤ H.lineGraph.edist e₁ e_m + H.lineGraph.edist e_m e' := H.lineGraph.edist_triangle
            _ = (d : ℕ∞) + 1 := by rw [hd, H.lineGraph.edist_eq_one_iff_adj.mpr hadj_m_e']
            _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl
            _ ≤ (r e₁ : ℕ∞) := Nat.cast_le.mpr hd_lt
        exact he'_not_ball hle'
    obtain ⟨ϑ, hϑ_mem, hϑ_sub⟩ := exists_ballSimplePath_subset_support w hdist_m
    refine ⟨⟨e₁, ϑ⟩, Finset.mem_sigma.mpr
      ⟨he₁EΓ, (H.lineGraph.finite_ballSimplePaths e₁ (r e₁)).mem_toFinset.mpr hϑ_mem⟩, ?_⟩
    intro f hf
    exact hwC f (hϑ_sub f (List.mem_toFinset.mp hf))
  -- Pointwise cluster bound and final cancellation of `Z σ * Z σ' > 0`
  let S_path : ℝ := ∑ e₀ ∈ E_Γ, pathOscWeightSum H (fun e ↦ preModLogOsc (m e) (M e)) e₀ (r e₀)
  have hS_path_eq : S_path = ∑ i ∈ pathIdx,
      ∏ e ∈ i.2.2.support.toFinset, (Real.exp (2 * preModLogOsc (m e) (M e)) - 1) := by
    dsimp only [S_path, pathIdx]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    rw [pathOscWeightSum_def]
  have hδ_nonneg : ∀ e : ↥E(H), 0 ≤ preModLogOsc (m e) (M e) :=
    fun e ↦ preModLogOsc_nonneg (hw.m_pos e) (hw.m_le_M e)
  have hb_nonneg : ∀ e : ↥E(H), 0 ≤ Real.exp (2 * preModLogOsc (m e) (M e)) - 1 := fun e ↦ by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * preModLogOsc (m e) (M e)) :=
      Real.one_le_exp (by linarith [hδ_nonneg e])
    linarith
  have hpt_bound : ∀ p : (↥ΛV → S) × (↥ΛV → S),
      ∑ C ∈ 𝒞, |term C p| ≤ S_path * ((∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2) := by
    intro p
    have hterm_le : ∀ C ∈ 𝒞, |term C p| ≤ (∏ e ∈ C, Γ_edge e p.1 p.2) * Ψ p.1 p.2 := fun C _ ↦ by
      dsimp only [term]
      rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun e _ ↦ hΓ_nonneg e p.1 p.2),
        abs_of_nonneg (hΨ_nonneg p.1 p.2)]
      have h1 : |fB p.1 - fB p.2| * (∏ e ∈ C, Γ_edge e p.1 p.2) ≤ ∏ e ∈ C, Γ_edge e p.1 p.2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hfB_sub_abs p.1 p.2)
          (Finset.prod_nonneg fun e _ ↦ hΓ_nonneg e p.1 p.2)
      exact mul_le_mul_of_nonneg_right h1 (hΨ_nonneg p.1 p.2)
    have hcomb := sum_prod_le_sum_witness_mul_prod_one_add
      (D := D_plus) (𝒞 := 𝒞) (fun C hC ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1)
      (𝒜 := pathIdx) (A := fun i ↦ i.2.2.support.toFinset) hcover
      (g := fun e ↦ Γ_edge e p.1 p.2)
      (b := fun e ↦ Real.exp (2 * preModLogOsc (m e) (M e)) - 1)
      (fun e _ ↦ hΓ_nonneg e p.1 p.2) hb_nonneg (fun e _ ↦ hΓ_le e p.1 p.2)
    rw [← hS_path_eq] at hcomb
    calc ∑ C ∈ 𝒞, |term C p|
        ≤ ∑ C ∈ 𝒞, (∏ e ∈ C, Γ_edge e p.1 p.2) * Ψ p.1 p.2 := Finset.sum_le_sum hterm_le
      _ = (∑ C ∈ 𝒞, ∏ e ∈ C, Γ_edge e p.1 p.2) * Ψ p.1 p.2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (S_path * ∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2 :=
          mul_le_mul_of_nonneg_right hcomb (hΨ_nonneg p.1 p.2)
      _ = S_path * ((∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2) := mul_assoc _ _ _
  have hRHS_int : Integrable (fun p : (↥ΛV → S) × (↥ΛV → S) ↦
      S_path * ((∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2)) π₂ := by
    have heq : (fun p : (↥ΛV → S) × (↥ΛV → S) ↦
        S_path * ((∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2)) =
        fun p ↦ S_path * (W σ p.1 * W σ' p.2) := funext fun p ↦ by rw [hW_prod_factor]
    rw [heq]
    exact ((hW_int σ).mul_prod (hW_int σ')).const_mul S_path
  have habs_num :
      |(∫ ξ, W σ ξ * fB ξ ∂πΛ) * Z σ' - (∫ η, W σ' η * fB η ∂πΛ) * Z σ| ≤
        S_path * (Z σ * Z σ') := by
    rw [hdiff_num, hexpand, hsum_eq_𝒞]
    calc |∑ C ∈ 𝒞, ∫ p, term C p ∂π₂|
        ≤ ∑ C ∈ 𝒞, |∫ p, term C p ∂π₂| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ C ∈ 𝒞, ∫ p, |term C p| ∂π₂ :=
          Finset.sum_le_sum fun C _ ↦ abs_integral_le_integral_abs
      _ = ∫ p, ∑ C ∈ 𝒞, |term C p| ∂π₂ :=
          (integral_finsetSum _ fun C hC ↦ (hterm_int C (Finset.mem_filter.mp hC).1).abs).symm
      _ ≤ ∫ p, S_path * ((∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2) ∂π₂ :=
          integral_mono (integrable_finsetSum _ fun C hC ↦
            (hterm_int C (Finset.mem_filter.mp hC).1).abs) hRHS_int hpt_bound
      _ = S_path * ∫ p, (∏ e ∈ D_plus, (1 + Γ_edge e p.1 p.2)) * Ψ p.1 p.2 ∂π₂ :=
          integral_const_mul _ _
      _ = S_path * (Z σ * Z σ') := by rw [← hZ_prod_eq]
  -- Cancel `Z σ * Z σ' > 0`
  have hZprod_pos : 0 < Z σ * Z σ' := mul_pos (hZ_pos σ) (hZ_pos σ')
  rw [hker_eq σΔ, hker_eq σΔ']
  have hsub_eq :
      (∫ ξ, W σ ξ * fB ξ ∂πΛ) / Z σ - (∫ η, W σ' η * fB η ∂πΛ) / Z σ' =
        ((∫ ξ, W σ ξ * fB ξ ∂πΛ) * Z σ' - (∫ η, W σ' η * fB η ∂πΛ) * Z σ) / (Z σ * Z σ') := by
    field_simp [(hZ_pos σ).ne', (hZ_pos σ').ne']
  rw [hsub_eq, abs_div, abs_of_pos hZprod_pos, div_le_iff₀ hZprod_pos]
  exact habs_num

end MasterClusterInequality

/-! ### Section 3: Strong uniqueness theorems -/

section StrongUniqueness

variable {V S : Type*} [MeasurableSpace S]

/-- For a volume DLR-compatible probability measure `ν` on `↥Δ → S` and a `cylinderEvents Γ`-
measurable event `B` with `Γ ⊆ Λ`, `ν.real B = ∫ σΔ, (boundarySpecKernel ... Λ σΔ).real B ∂ν`. -/
private lemma measureReal_eq_integral_boundarySpecKernel_of_subset {H : Hypergraph V}
    (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0}
    (χ : Measure S) [IsProbabilityMeasure χ]
    (Δ : Set V) (ω : V → S) {ν : Measure (↥Δ → S)}
    (hν : IsVolDLRCompatible (boundarySpecKernel (preModKernel H hH h χ) Δ ω) ν)
    {Γ Λ : Finset ↥Δ} (hΓΛ : Γ ⊆ Λ) {B : Set (↥Δ → S)}
    (hB : MeasurableSet[cylinderEvents (X := fun _ : ↥Δ ↦ S) (Γ : Set ↥Δ)] B) :
    ν.real B = ∫ σΔ, (boundarySpecKernel (preModKernel H hH h χ) Δ ω Λ σΔ).real B ∂ν := by
  have hB_pi : MeasurableSet B := cylinderEvents_le_pi B hB
  have hdlr := (isVolDLRCompatible_iff.mp hν) Λ (B.indicator (1 : (↥Δ → S) → ℝ))
    (measurable_one.indicator hB_pi) ⟨1, fun σΔ ↦ by by_cases hmem : σΔ ∈ B <;> simp [hmem]⟩
  rw [integral_indicator_one hB_pi] at hdlr
  rw [hdlr]
  refine integral_congr_ae (Eventually.of_forall fun σΔ ↦ ?_)
  have hsp : ∀ τΔ : ↥Δ → S,
      B.indicator (1 : (↥Δ → S) → ℝ) (spliceConfig Λ τΔ σΔ) = B.indicator 1 τΔ := by
    intro τΔ
    obtain ⟨B₀, _, hB₀⟩ := (cylinderEvents_eq_comap_restrict (Ξ := fun _ : ↥Δ ↦ S) (Γ : Set ↥Δ) ▸
      hB : MeasurableSet[MeasurableSpace.comap (fun (x : ↥Δ → S) (k : ↥(Γ : Set ↥Δ)) ↦ x k.1)
        inferInstance] B)
    have hagree : (fun k : ↥(Γ : Set ↥Δ) ↦ spliceConfig Λ τΔ σΔ k.1) =
        fun k : ↥(Γ : Set ↥Δ) ↦ τΔ k.1 := by
      ext k
      exact spliceConfig_of_mem (hΓΛ k.2)
    exact indicator_const_eq_indicator_const (by rw [← hB₀, mem_preimage, mem_preimage, hagree])
  simp_rw [hsp]
  exact integral_indicator_one hB_pi

/-- **Theorem A — General strong uniqueness via vanishing path oscillation sums**:
If at every hyperedge `e₀ : ↥E(H)` there exists a sequence of radii `r : ℕ → ℕ` along which
`pathOscWeightSum H (fun e ↦ preModLogOsc (m e) (M e)) e₀ (r k) → 0`, then for EVERY `Δ : Set V`
and `ω : V → S`, any two DLR-compatible probability measures for
`boundarySpecKernel (preModKernel H hH h χ) Δ ω` are equal. -/
theorem eq_of_isVolDLRCompatible_boundarySpecKernel_of_tendsto_pathOscWeightSum
    {H : Hypergraph V} (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
    [H.lineGraph.LocallyFinite] {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ]
    (htend : ∀ e₀ : ↥E(H), ∃ r : ℕ → ℕ,
      Tendsto (fun k ↦ pathOscWeightSum H (fun e ↦ preModLogOsc (m e) (M e)) e₀ (r k))
        atTop (𝓝 0))
    (Δ : Set V) (ω : V → S) {ν₁ ν₂ : Measure (↥Δ → S)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : IsVolDLRCompatible (boundarySpecKernel (preModKernel H hH h χ) Δ ω) ν₁)
    (hν₂ : IsVolDLRCompatible (boundarySpecKernel (preModKernel H hH h χ) Δ ω) ν₂) :
    ν₁ = ν₂ := by
  classical
  choose r_seq hr_tend using htend
  refine ext_of_generate_finite (measurableCylinders fun _ : ↥Δ ↦ S)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (fun B hB_mem ↦ ?_) (by simp)
  obtain ⟨Γ, E, hE, rfl⟩ := (mem_measurableCylinders _).mp hB_mem
  let B : Set (↥Δ → S) := cylinder (α := fun _ : ↥Δ ↦ S) Γ E
  have hB_cyl : MeasurableSet[cylinderEvents (X := fun _ : ↥Δ ↦ S) (Γ : Set ↥Δ)] B := by
    rw [cylinderEvents_eq_comap_restrict]
    exact ⟨E, hE, rfl⟩
  have hB_pi : MeasurableSet B := cylinderEvents_le_pi B hB_cyl
  let E_Γ : Finset ↥E(H) := H.edgesTouchingFinset hH (Γ.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hbound : ∀ k : ℕ,
      |ν₁.real B - ν₂.real B| ≤
        ∑ e₀ ∈ E_Γ, pathOscWeightSum H (fun e ↦ preModLogOsc (m e) (M e)) e₀ (r_seq e₀ k) := by
    intro k
    obtain ⟨Λ, hΓΛ, hosc⟩ := abs_boundarySpecKernel_real_sub_le_sum_pathOscWeightSum
      hH hfin hw χ Δ ω Γ hB_cyl (fun e₀ ↦ r_seq e₀ k)
    have hmk : IsMarkovKernel (boundarySpecKernel (preModKernel H hH h χ) Δ ω Λ) := by
      have : IsMarkovKernel (preModKernel H hH h χ (Λ.map ⟨Subtype.val, Subtype.val_injective⟩)) :=
        isMarkovKernel_preModKernel hH hw χ _
      infer_instance
    let g : (↥Δ → S) → ℝ := fun σΔ ↦
      (boundarySpecKernel (preModKernel H hH h χ) Δ ω Λ σΔ).real B
    have hg_meas : Measurable g :=
      ENNReal.measurable_toReal.comp
        ((boundarySpecKernel (preModKernel H hH h χ) Δ ω Λ).measurable_coe hB_pi)
    have hg_int : ∀ (ν : Measure (↥Δ → S)) [IsProbabilityMeasure ν], Integrable g ν := fun ν _ ↦
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun σΔ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have h1 := measureReal_eq_integral_boundarySpecKernel_of_subset hH χ Δ ω hν₁ hΓΛ hB_cyl
    have h2 := measureReal_eq_integral_boundarySpecKernel_of_subset hH χ Δ ω hν₂ hΓΛ hB_cyl
    have hdiff_eq : ν₁.real B - ν₂.real B = ∫ p, (g p.1 - g p.2) ∂(ν₁.prod ν₂) := by
      rw [h1, h2]
      have hfst : ∫ p, g p.1 ∂(ν₁.prod ν₂) = ∫ σΔ, g σΔ ∂ν₁ := by
        simpa using integral_prod_mul g (fun _ : ↥Δ → S ↦ (1 : ℝ)) (μ := ν₁) (ν := ν₂)
      have hsnd : ∫ p, g p.2 ∂(ν₁.prod ν₂) = ∫ σΔ, g σΔ ∂ν₂ := by
        simpa using integral_prod_mul (fun _ : ↥Δ → S ↦ (1 : ℝ)) g (μ := ν₁) (ν := ν₂)
      rw [← hfst, ← hsnd, ← integral_sub ((hg_int ν₁).comp_fst ν₂) ((hg_int ν₂).comp_snd ν₁)]
    rw [hdiff_eq]
    calc |∫ p, (g p.1 - g p.2) ∂(ν₁.prod ν₂)|
        ≤ ∫ p, |g p.1 - g p.2| ∂(ν₁.prod ν₂) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : (↥Δ → S) × (↥Δ → S),
            (∑ e₀ ∈ E_Γ, pathOscWeightSum H (fun e ↦ preModLogOsc (m e) (M e)) e₀ (r_seq e₀ k))
            ∂(ν₁.prod ν₂) :=
          integral_mono (((hg_int ν₁).comp_fst ν₂).sub ((hg_int ν₂).comp_snd ν₁)).abs
            (integrable_const _) (fun p ↦ hosc p.1 p.2)
      _ = ∑ e₀ ∈ E_Γ, pathOscWeightSum H (fun e ↦ preModLogOsc (m e) (M e)) e₀ (r_seq e₀ k) := by
          simp
  have hsum_tend : Tendsto (fun k ↦
      ∑ e₀ ∈ E_Γ, pathOscWeightSum H (fun e ↦ preModLogOsc (m e) (M e)) e₀ (r_seq e₀ k))
      atTop (𝓝 0) := by
    have hfin_tend : ∀ s : Finset ↥E(H),
        Tendsto (fun k ↦
          ∑ e₀ ∈ s, pathOscWeightSum H (fun e ↦ preModLogOsc (m e) (M e)) e₀ (r_seq e₀ k))
          atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (hr_tend a).add ih
    exact hfin_tend E_Γ
  have habs_le_zero : |ν₁.real B - ν₂.real B| ≤ 0 :=
    ge_of_tendsto hsum_tend (Eventually.of_forall hbound)
  have hreal_eq : ν₁.real B = ν₂.real B := sub_eq_zero.mp (abs_nonpos_iff.mp habs_le_zero)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq

/-- **Exponential tail bound `(Gc19)`**: under `g n ≥ Real.log n` for `n ≥ 1`, a `(g, a)`-tempered
sequence `N` at `e₀`, `0 < ε`, nonnegative oscillations `δ`, and `pathLogOscAvg H δ ϑ ≤ -(a + ε)`
for all `ϑ ∈ H.lineGraph.ballSimplePaths e₀ (N k)`, we have
`pathOscWeightSum H δ e₀ (N k) ≤ Real.exp (-ε * (N k : ℝ)) / (Real.exp ε - 1)`. -/
theorem pathOscWeightSum_le_exp_div {H : Hypergraph V} [H.lineGraph.LocallyFinite]
    {g : ℕ → ℝ} {a ε : ℝ} {δ : ↥E(H) → ℝ} {e₀ : ↥E(H)} {N : ℕ → ℕ}
    (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n)
    (hN : H.lineGraph.IsTemperedSequence g a e₀ N)
    (hε : 0 < ε) (hδ0 : ∀ e : ↥E(H), 0 ≤ δ e)
    (k : ℕ)
    (havg : ∀ ϑ ∈ H.lineGraph.ballSimplePaths e₀ (N k),
      pathLogOscAvg H δ ϑ ≤ ((-(a + ε) : ℝ) : EReal)) :
    pathOscWeightSum H δ e₀ (N k) ≤ Real.exp (-ε * (N k : ℝ)) / (Real.exp ε - 1) := by
  classical
  rw [pathOscWeightSum_def]
  let Θ := (H.lineGraph.finite_ballSimplePaths e₀ (N k)).toFinset
  let Mmax : ℕ := (H.lineGraph.metricBall e₀ (N k)).ncard + 2
  have hΘ_maps : ∀ ϑ ∈ Θ, ϑ.2.length + 1 ∈ Finset.Ico (N k + 1) Mmax := by
    intro ϑ hϑ
    have hmem := (H.lineGraph.finite_ballSimplePaths e₀ (N k)).mem_toFinset.mp hϑ
    have hball := SimpleGraph.mem_ballSimplePaths_iff.mp hmem
    have hcard : ({v | v ∈ ϑ.2.support} : Set ↥E(H)).ncard ≤
        (H.lineGraph.metricBall e₀ (N k)).ncard :=
      Set.ncard_le_ncard (fun v hv ↦ hball.2.2 v hv) (H.lineGraph.finite_metricBall e₀ (N k))
    rw [SimpleGraph.ncard_support_of_isPath hball.1] at hcard
    exact Finset.mem_Ico.mpr ⟨Nat.add_le_add_right hball.2.1 1, by omega⟩
  have hfib : ∑ ϑ ∈ Θ, ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1) =
      ∑ M ∈ Finset.Ico (N k + 1) Mmax,
        ∑ ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M),
          ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1) :=
    (Finset.sum_fiberwise_of_maps_to hΘ_maps _).symm
  have hslice_le : ∀ M ∈ Finset.Ico (N k + 1) Mmax,
      ∑ ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M),
        ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1) ≤
        Real.exp (-ε * (M : ℝ)) := by
    intro M _
    have hfilt_eq : Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M) =
        (H.lineGraph.finite_ballSimplePathsCard e₀ (N k) M).toFinset := by
      ext ϑ
      simp [Θ, SimpleGraph.mem_ballSimplePathsCard_iff]
    have hterm_le : ∀ ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M),
        ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1) ≤
          Real.exp (-(a + ε) * (M : ℝ)) := by
      intro ϑ hϑ
      have hϑ_mem : ϑ ∈ H.lineGraph.ballSimplePaths e₀ (N k) :=
        (H.lineGraph.finite_ballSimplePaths e₀ (N k)).mem_toFinset.mp (Finset.mem_filter.mp hϑ).1
      have hlen : ϑ.2.length + 1 = M := (Finset.mem_filter.mp hϑ).2
      simpa only [hlen] using prod_exp_two_mul_sub_one_le_of_pathLogOscAvg_le
        (SimpleGraph.mem_ballSimplePaths_iff.mp hϑ_mem).1 (fun e _ ↦ hδ0 e) (havg ϑ hϑ_mem)
    have hcard_eq : ((Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M)).card : ℝ) =
        ((H.lineGraph.ballSimplePathsCard e₀ (N k) M).ncard : ℝ) := by
      rw [hfilt_eq, ← Set.ncard_coe_finset,
        (H.lineGraph.finite_ballSimplePathsCard e₀ (N k) M).coe_toFinset]
    calc ∑ ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M),
          ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1)
        ≤ ∑ _ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M), Real.exp (-(a + ε) * (M : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = ((H.lineGraph.ballSimplePathsCard e₀ (N k) M).ncard : ℝ) *
            Real.exp (-(a + ε) * (M : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
      _ ≤ Real.exp (a * (M : ℝ)) * Real.exp (-(a + ε) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (H.lineGraph.ncard_ballSimplePathsCard_le hg hN k M)
            (Real.exp_pos _).le
      _ = Real.exp (-ε * (M : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  let q : ℝ := Real.exp (-ε)
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow_eq : ∀ n : ℕ, Real.exp (-ε * (n : ℝ)) = q ^ n := fun n ↦ by
    rw [show q ^ n = Real.exp ((n : ℝ) * (-ε)) from (Real.exp_nat_mul (-ε) n).symm, mul_comm]
  have hgeom_sum :
      ∑ M ∈ Finset.Ico (N k + 1) Mmax, Real.exp (-ε * (M : ℝ)) ≤
        Real.exp (-ε * (N k : ℝ)) / (Real.exp ε - 1) := by
    let shifted : Finset ℕ := Finset.range (Mmax - (N k + 1))
    have hbij : ∑ M ∈ Finset.Ico (N k + 1) Mmax, Real.exp (-ε * (M : ℝ)) =
        ∑ j ∈ shifted, Real.exp (-ε * ((N k + 1 : ℕ) : ℝ)) * q ^ j := by
      refine Finset.sum_bij (fun M _ ↦ M - (N k + 1)) ?_ ?_ ?_ ?_
      · intro M hM
        have h := Finset.mem_Ico.mp hM
        exact Finset.mem_range.mpr (by omega)
      · intro M₁ hM₁ M₂ hM₂ heq
        have h1 := Finset.mem_Ico.mp hM₁
        have h2 := Finset.mem_Ico.mp hM₂
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        refine ⟨N k + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro M hM
        have h := Finset.mem_Ico.mp hM
        rw [hpow_eq, hpow_eq, ← pow_add, Nat.add_sub_of_le h.1]
    rw [hbij, ← Finset.mul_sum]
    have hle_tsum : ∑ j ∈ shifted, q ^ j ≤ (1 - q)⁻¹ := by
      calc ∑ j ∈ shifted, q ^ j
          ≤ ∑' j : ℕ, q ^ j :=
            (summable_geometric_of_lt_one hq_nonneg hq_lt_one).sum_le_tsum shifted
              (fun j _ ↦ pow_nonneg hq_nonneg j)
        _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq_nonneg hq_lt_one
    have hident : Real.exp (-ε * ((N k + 1 : ℕ) : ℝ)) * (1 - q)⁻¹ =
        Real.exp (-ε * (N k : ℝ)) / (Real.exp ε - 1) := by
      have hden_ne : Real.exp ε - 1 ≠ 0 := by
        have : (1 : ℝ) < Real.exp ε := Real.one_lt_exp_iff.mpr hε
        linarith
      have h1q_ne : 1 - q ≠ 0 := by linarith
      rw [div_eq_mul_inv, show Real.exp (-ε * ((N k + 1 : ℕ) : ℝ)) =
          Real.exp (-ε * (N k : ℝ)) * q from by
        dsimp only [q]; rw [← Real.exp_add]; congr 1; push_cast; ring]
      rw [mul_assoc]
      congr 1
      have hq_mul : q * (Real.exp ε - 1) = 1 - q := by
        dsimp only [q]
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp [h1q_ne, hden_ne]
      linarith
    calc Real.exp (-ε * ((N k + 1 : ℕ) : ℝ)) * ∑ j ∈ shifted, q ^ j
        ≤ Real.exp (-ε * ((N k + 1 : ℕ) : ℝ)) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left hle_tsum (Real.exp_pos _).le
      _ = Real.exp (-ε * (N k : ℝ)) / (Real.exp ε - 1) := hident
  rw [hfib]
  exact (Finset.sum_le_sum hslice_le).trans hgeom_sum

/-- Vanishing of `pathOscWeightSum H δ e₀ (N k)` along a tempered sequence `N` under the
path logarithmic-oscillation bound `pathLogOscAvg H δ ϑ ≤ -(a + ε)`. -/
theorem tendsto_pathOscWeightSum_zero_of_tempered {H : Hypergraph V} [H.lineGraph.LocallyFinite]
    {g : ℕ → ℝ} {a ε : ℝ} {δ : ↥E(H) → ℝ} {e₀ : ↥E(H)} {N : ℕ → ℕ}
    (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n)
    (hN : H.lineGraph.IsTemperedSequence g a e₀ N)
    (hε : 0 < ε) (hδ0 : ∀ e : ↥E(H), 0 ≤ δ e)
    (havg : ∀ k : ℕ, ∀ ϑ ∈ H.lineGraph.ballSimplePaths e₀ (N k),
      pathLogOscAvg H δ ϑ ≤ ((-(a + ε) : ℝ) : EReal)) :
    Tendsto (fun k ↦ pathOscWeightSum H δ e₀ (N k)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k ↦ Real.exp (-ε * (N k : ℝ)) / (Real.exp ε - 1)) atTop (𝓝 0) := by
    have hNk : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hN.1.tendsto_atTop
    have hneg : Tendsto (fun k ↦ -ε * (N k : ℝ)) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε) hNk
    simpa using (Real.tendsto_exp_atBot.comp hneg).div_const (Real.exp ε - 1)
  exact squeeze_zero (fun k ↦ pathOscWeightSum_nonneg H hδ0 e₀ (N k))
    (fun k ↦ pathOscWeightSum_le_exp_div hg hN hε hδ0 k (havg k)) hupper

/-- **Lemma `1lm` (Uniqueness part, arbitrary `V, S`)**:
Under a locally finite hypergraph `H` with finite edges and locally finite line graph,
pre-modification weights `IsPreModWeights H h m M`, `g n ≥ Real.log n` for `n ≥ 1`, `0 < ε`, and
tempered sequences at every hyperedge on which `pathLogOscAvg ≤ -(a + ε)`, for EVERY vertex subset
`Δ : Set V` and exterior configuration `ω : V → S`, any two DLR-compatible probability measures for
`boundarySpecKernel (preModKernel H hH h χ) Δ ω` are equal. -/
theorem strongUniqueness_of_tempered_pathLogOscBound {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite]
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] {g : ℕ → ℝ} {a ε : ℝ}
    (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n) (hε : 0 < ε)
    (hcond : ∀ e : ↥E(H), ∃ N : ℕ → ℕ, H.lineGraph.IsTemperedSequence g a e N ∧
      ∀ k : ℕ, ∀ ϑ ∈ H.lineGraph.ballSimplePaths e (N k),
        pathLogOscAvg H (fun f ↦ preModLogOsc (m f) (M f)) ϑ ≤ ((-(a + ε) : ℝ) : EReal))
    (Δ : Set V) (ω : V → S) {ν₁ ν₂ : Measure (↥Δ → S)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : IsVolDLRCompatible (boundarySpecKernel (preModKernel H hH h χ) Δ ω) ν₁)
    (hν₂ : IsVolDLRCompatible (boundarySpecKernel (preModKernel H hH h χ) Δ ω) ν₂) :
    ν₁ = ν₂ := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure χ
  refine eq_of_isVolDLRCompatible_boundarySpecKernel_of_tendsto_pathOscWeightSum
    hH hfin hw χ (fun e₀ ↦ ?_) Δ ω hν₁ hν₂
  obtain ⟨N, hN, havg⟩ := hcond e₀
  exact ⟨N, tendsto_pathOscWeightSum_zero_of_tempered hg hN hε
    (fun f ↦ preModLogOsc_nonneg (hw.m_pos f) (hw.m_le_M f)) havg⟩

/-- **Lemma `1lm` (Singleton `𝒢(γ^{Δ, ω})`)**:
On a countable vertex set `V` and standard Borel single-spin space `S`, under the tempered
path logarithmic-oscillation bound, for every `Δ : Set V` and `ω : V → S`, the set of DLR-compatible
probability measures for `boundarySpecKernel (preModKernel H hH h χ) Δ ω` is a singleton. -/
theorem existsUnique_dlr_boundarySpecKernel_of_tempered_pathLogOscBound
    [Countable V] [StandardBorelSpace S] {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite]
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] {g : ℕ → ℝ} {a ε : ℝ}
    (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n) (hε : 0 < ε)
    (hcond : ∀ e : ↥E(H), ∃ N : ℕ → ℕ, H.lineGraph.IsTemperedSequence g a e N ∧
      ∀ k : ℕ, ∀ ϑ ∈ H.lineGraph.ballSimplePaths e (N k),
        pathLogOscAvg H (fun f ↦ preModLogOsc (m f) (M f)) ϑ ≤ ((-(a + ε) : ℝ) : EReal))
    (Δ : Set V) (ω : V → S) :
    ∃! Q : Measure (↥Δ → S), IsProbabilityMeasure Q ∧
      IsVolDLRCompatible (boundarySpecKernel (preModKernel H hH h χ) Δ ω) Q := by
  obtain ⟨Q, hQ_prob, hQ_dlr⟩ := exists_isVolDLRCompatible_boundarySpecKernel hH hfin hw χ Δ ω
  refine ⟨Q, ⟨hQ_prob, hQ_dlr⟩, fun Q' ⟨hQ'_prob, hQ'_dlr⟩ ↦ ?_⟩
  exact strongUniqueness_of_tempered_pathLogOscBound hH hfin hw χ hg hε hcond Δ ω hQ'_dlr hQ_dlr

end StrongUniqueness

end Papers.arxiv_2304_11369
