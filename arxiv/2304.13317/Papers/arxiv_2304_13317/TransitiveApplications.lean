module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agelos Georgakopoulos, Alex Wendland, "A
   study of 2-ended graphs via harmonic functions", arXiv:2304.13317,
   https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import Papers.arxiv_2304_13317.ConnectiveConstant
public import Papers.arxiv_2304_13317.LipHarmonicDim
public import Papers.arxiv_2304_13317.WatkinsGraph

/-!
# Combinatorial Applications for 2-Ended Vertex- and Edge-Transitive Graphs

This module formalizes Section 4 (`2-ended.tex:340-383`) and the main combinatorial corollaries
announced in Section 1 (`2-ended.tex:80-110`) of Georgakopoulos--Wendland (`arXiv:2304.13317v1`):

* **Section 4.1 (`\label{muphi}`, `2-ended.tex:107-109, 348-356`)**:
  * `exists_nonconst_lipschitzHarmonic_isSkewDiffInvariant`: every connected, locally finite,
    recurrent graph quasi-isometric to `ℝ` admits a non-constant Lipschitz harmonic function `g`
    that is skew-difference-invariant (`IsSkewDiffInvariant G g`).
  * `goldenRatio_le_connectiveConstant_of_endCount_eq_two_of_isVertexTransitive` and
    `goldenRatio_le_connectiveConstant_of_endCount_eq_two_of_exists_degree_ge_three`: every
    connected, locally finite, `2`-ended vertex-transitive graph with vertex degrees `≥ 3`
    satisfies `Real.goldenRatio ≤ connectiveConstant G`.
* **Section 4.2 (`\label{cor ET}`, `2-ended.tex:100, 362-371`)**:
  * `even_degree_of_endCount_eq_two_of_isEdgeTransitive`: every connected, locally finite,
    `2`-ended edge-transitive graph has even vertex degrees (`Even (G.degree v)`).
* **Section 4.3 (`\label{cor pm}`, `2-ended.tex:80-84, 375-383`)**:
  * `exists_isProperEdgeColoring_fin_three_of_cubic_endCount_eq_two_of_isVertexTransitive` and
    `colorable_lineGraph_three_of_cubic_endCount_eq_two_of_isVertexTransitive`: every connected,
    locally finite, cubic (`3`-regular), `2`-ended vertex-transitive graph is `3`-edge-colorable.
  * `isKFactorable_one_three_of_cubic_endCount_eq_two_of_isVertexTransitive` and
    `exists_three_isPerfectMatching_of_cubic_endCount_eq_two_of_isVertexTransitive`: its edge set
    decomposes into three pairwise edge-disjoint `1`-factors / perfect matchings.
  * Instantiation on `watkinsGraph` (`isKFactorable_one_three_watkinsGraph`).

## Formalization Notes

See `README.md#formalization-notes` and `ConnectiveConstant.lean`
(`exists_counterexample_muphi`) regarding the degree-`≥ 3` hypothesis in `\label{muphi}` (which
excludes the `2`-regular path `hasse ℤ` where `μ(hasse ℤ) = 1 < φ`).
-/

@[expose] public section

open Set Finset BigOperators

namespace Papers.arxiv_2304_13317
open SimpleGraph

/-! ### 1. Automorphism Action on Finite Cuts, Ends, and Skew-Difference-Invariance -/

section SkewDifferenceInvariance

variable {V : Type*}

private def dartIsoEquiv {G : SimpleGraph V} (z : G ≃g G) : G.Dart ≃ G.Dart where
  toFun d := ⟨(z d.fst, z d.snd), z.map_rel_iff.mpr d.adj⟩
  invFun d := ⟨(z.symm d.fst, z.symm d.snd), z.symm.map_rel_iff.mpr d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext (z.symm_apply_apply d.fst) (z.symm_apply_apply d.snd))
  right_inv d := Dart.ext _ _ (Prod.ext (z.apply_symm_apply d.fst) (z.apply_symm_apply d.snd))

private lemma isFiniteCut_image_iso {G : SimpleGraph V} {X Y : Set V}
    (hXY : (IsFiniteCut G) X Y) (z : G ≃g G) :
    (IsFiniteCut G) (z '' X) (z '' Y) := by
  have : Finite (G.cutEdgeSet X Y) := hXY.2.to_subtype
  let mapCutEdge : G.cutEdgeSet (z '' X) (z '' Y) → G.cutEdgeSet X Y := fun e ↦
    ⟨⟨Sym2.map z.symm e.1.1, by
        induction h : e.1.1 using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := by simpa [h] using e.1.2
          simpa using z.symm.map_rel_iff.mpr hab⟩, by
      obtain ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, he⟩ := e.2
      refine ⟨x, hx, y, hy, ?_⟩
      dsimp only
      rw [he]
      exact congrArg₂ (fun a b ↦ s(a, b)) (z.symm_apply_apply x) (z.symm_apply_apply y)⟩
  have hinj : Function.Injective mapCutEdge := by
    rintro ⟨⟨e₁, he₁_mem⟩, he₁⟩ ⟨⟨e₂, he₂_mem⟩, he₂⟩ hmap
    have hmap' : Sym2.map z.symm e₁ = Sym2.map z.symm e₂ :=
      congrArg (fun c : G.cutEdgeSet X Y ↦ c.1.1) hmap
    have heq : e₁ = e₂ := by
      have := congrArg (Sym2.map z) hmap'
      simpa [Sym2.map_map, Function.comp_def, z.apply_symm_apply] using this
    subst heq
    rfl
  refine ⟨⟨?_, Set.disjoint_image_of_injective z.injective hXY.1.2.1, rfl⟩,
    Set.finite_coe_iff.mp (Finite.of_injective mapCutEdge hinj)⟩
  rw [← Set.image_union, hXY.1.1, Set.image_univ_of_surjective z.surjective]

private lemma cutFlow_ohmDual_comp_iso {G : SimpleGraph V}
    {X Y : Set V} (hXY : (IsFiniteCut G) X Y) (g : V → ℝ) (z : G ≃g G) :
    cutFlow G (ohmDual G (g ∘ z)) X Y = cutFlow G (ohmDual G g) (z '' X) (z '' Y) := by
  classical
  have hXY' := isFiniteCut_image_iso hXY z
  let S : Finset G.Dart := (IsFiniteCut.finite_crossingDarts hXY).toFinset
  let e : G.Dart ↪ G.Dart := (dartIsoEquiv z).toEmbedding
  have hsub1 : {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y} ⊆ (S : Set G.Dart) :=
    fun d hd ↦ (IsFiniteCut.finite_crossingDarts hXY).mem_toFinset.mpr hd
  have hsub2 : {d : G.Dart | d.fst ∈ z '' X ∧ d.snd ∈ z '' Y} ⊆
      ((S.map e : Finset G.Dart) : Set G.Dart) := by
    rintro d ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩
    rw [Finset.coe_map, Set.mem_image]
    let d₀ : G.Dart := ⟨(x, y), z.map_rel_iff.mp (hfx ▸ hfy ▸ d.adj)⟩
    refine ⟨d₀, (IsFiniteCut.finite_crossingDarts hXY).mem_toFinset.mpr ⟨hx, hy⟩, ?_⟩
    exact Dart.ext _ _ (Prod.ext hfx hfy)
  rw [cutFlow_eq_sum (ohmDual G (g ∘ z)) S hsub1,
    cutFlow_eq_sum (ohmDual G g) (S.map e) hsub2, Finset.sum_map]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hmem_iff : (e d).fst ∈ z '' X ∧ (e d).snd ∈ z '' Y ↔ d.fst ∈ X ∧ d.snd ∈ Y := by
    simp only [e, dartIsoEquiv, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
      z.injective.mem_set_image]
  by_cases hd : d.fst ∈ X ∧ d.snd ∈ Y
  · rw [ite_eq_left hd, ite_eq_left (hmem_iff.mpr hd)]
    rfl
  · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd (hmem_iff.mp h))]

private lemma mapRay_toEnd_injective {G : SimpleGraph V} (z : G ≃g G)
    {r₁ r₂ : G.Ray} (h : (z.mapRay r₁).toEnd = (z.mapRay r₂).toEnd) :
    r₁.toEnd = r₂.toEnd := by
  rw [Ray.toEnd_eq_iff] at h ⊢
  intro K hK
  have hK' : (z '' K).Finite := hK.image z
  rw [Ray.endComponent_eq_iff]
  obtain ⟨N₁, hN₁⟩ := (Ray.endComponent_eq_iff (z.mapRay r₁) hK').mp (h hK')
  obtain ⟨N₂, hN₂⟩ := (z.mapRay r₂).eventually_mem_endComponent hK'
  obtain ⟨N₃, hN₃⟩ := r₂.eventually_mem_endComponent hK
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  obtain ⟨p, hp⟩ := ((z.mapRay r₂).endComponent hK').exists_walk_mem h1 h2
  let hwalk : G.Walk (r₁.1 n) (r₂.1 n) :=
    (p.map z.symm.toHom).copy
      (by simp [Iso.mapRay_apply, z.symm_apply_apply])
      (by simp [Iso.mapRay_apply, z.symm_apply_apply])
  have hwalk_avoid : ∀ u ∈ hwalk.support, u ∉ K := by
    intro u hu hmem
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    exact (hp w hw).1 ⟨z.symm w, hmem, z.apply_symm_apply w⟩
  have hmem_of_walk : ∀ {a b : V} (q : G.Walk a b),
      (∀ u ∈ q.support, u ∉ K) → b ∈ r₂.endComponent hK → a ∈ r₂.endComponent hK := by
    intro a b q
    induction q with
    | nil => intro _ hb; exact hb
    | @cons u v _ hadj q' ih =>
      intro hq hb
      have hv : v ∈ r₂.endComponent hK :=
        ih (fun x hx ↦ hq x (List.mem_cons_of_mem _ hx)) hb
      have huK : u ∉ K := hq u (Walk.start_mem_support _)
      exact ⟨huK, (G.componentComplMk_eq_of_adj huK hv.1 hadj).trans hv.2⟩
  have hr2_mem : r₂.1 n ∈ r₂.endComponent hK := by
    have hr2_notK : r₂.1 n ∉ K := fun hmem ↦ h2.1 (Set.mem_image_of_mem z hmem)
    have hstep : ∀ (d : ℕ) (hd : r₂.1 (n + d) ∉ K),
        G.componentComplMk hr2_notK = G.componentComplMk hd := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hd0 : r₂.1 (n + d) ∉ K := fun hmem ↦
          (hN₂ (n + d) (le_trans (le_of_max_le_right hn) (Nat.le_add_right n d))).1
            (Set.mem_image_of_mem z hmem)
        exact (ih hd0).trans (G.componentComplMk_eq_of_adj hd0 hd (r₂.adj (n + d)))
    have hmk_eq : ∀ {x y : V} (hxy : x = y) (hx : x ∉ K) (hy : y ∉ K),
        G.componentComplMk hx = G.componentComplMk hy := by
      rintro x _ rfl hx hy; rfl
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left n N₃)
    have hm_mem := hN₃ (max n N₃) (le_max_right n N₃)
    have hm_notK : r₂.1 (n + d) ∉ K := hd ▸ hm_mem.1
    exact ⟨hr2_notK, (hstep d hm_notK).trans
      ((hmk_eq (congrArg r₂.1 hd.symm) hm_notK hm_mem.1).trans hm_mem.2)⟩
  exact hmem_of_walk hwalk hwalk_avoid hr2_mem

private lemma image_cut_separates_two_ends {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hends : G.endCount = 2) {ε ζ : G.GraphEnd} (hne : ε ≠ ζ)
    {X Y : Set V} (hXY : (IsFiniteCut G) X Y)
    (hεX : (GraphEnd.LivesIn ε) X) (hζY : (GraphEnd.LivesIn ζ) Y) (z : G ≃g G) :
    ((GraphEnd.LivesIn ε) (z '' X) ∧ (GraphEnd.LivesIn ζ) (z '' Y)) ∨
      ((GraphEnd.LivesIn ε) (z '' Y) ∧ (GraphEnd.LivesIn ζ) (z '' X)) := by
  have hXY' := isFiniteCut_image_iso hXY z
  have hexh : ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ := by
    classical
    have : Fact G.Preconnected := ⟨hconn.preconnected⟩
    have hc : ENat.card G.GraphEnd = 2 := by rw [← G.endCount_eq_enatCard_graphEnd, hends]
    have hfin : Finite G.GraphEnd := ENat.card_lt_top.mp (by rw [hc]; decide)
    let _ : Fintype G.GraphEnd := Fintype.ofFinite G.GraphEnd
    have hc' : (Fintype.card G.GraphEnd : ℕ∞) = 2 := (ENat.card_eq_coe_fintype_card).symm.trans hc
    have hcard_univ : (Finset.univ : Finset G.GraphEnd).card = 2 := Nat.cast_injective hc'
    have hsub : ({ε, ζ} : Finset G.GraphEnd) ⊆ Finset.univ := Finset.subset_univ _
    have heq_univ : ({ε, ζ} : Finset G.GraphEnd) = Finset.univ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard_univ])
    intro ω
    have hmem : ω ∈ ({ε, ζ} : Finset G.GraphEnd) := heq_univ ▸ Finset.mem_univ ω
    simpa using hmem
  rcases hXY'.livesIn_or_livesIn ε with hεX' | hεY' <;>
    rcases hXY'.livesIn_or_livesIn ζ with hζX' | hζY'
  · exfalso
    obtain ⟨rε, rfl⟩ := Quotient.exists_rep ε
    obtain ⟨rζ, rfl⟩ := Quotient.exists_rep ζ
    let ε₁ : G.GraphEnd := (z.symm.mapRay rε).toEnd
    let ζ₁ : G.GraphEnd := (z.symm.mapRay rζ).toEnd
    have hne₁ : ε₁ ≠ ζ₁ := fun heq ↦ hne (mapRay_toEnd_injective z.symm heq)
    have hε₁_X : (GraphEnd.LivesIn ε₁) X := by
      refine (hXY.livesIn_or_livesIn ε₁).resolve_right fun hε₁_Y ↦ ?_
      obtain ⟨N₁, hN₁⟩ := hεX' rε rfl
      obtain ⟨N₂, hN₂⟩ := hε₁_Y (z.symm.mapRay rε) rfl
      obtain ⟨x, hxX, hxeq⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
      have hxY : x ∈ Y := by
        have hmem := hN₂ (max N₁ N₂) (le_max_right _ _)
        dsimp only [Iso.mapRay_apply, Function.comp_apply] at hmem
        rw [← hxeq, z.symm_apply_apply] at hmem
        exact hmem
      exact hXY.1.notMem_right_of_mem_left hxX hxY
    have hζ₁_X : (GraphEnd.LivesIn ζ₁) X := by
      refine (hXY.livesIn_or_livesIn ζ₁).resolve_right fun hζ₁_Y ↦ ?_
      obtain ⟨N₁, hN₁⟩ := hζX' rζ rfl
      obtain ⟨N₂, hN₂⟩ := hζ₁_Y (z.symm.mapRay rζ) rfl
      obtain ⟨x, hxX, hxeq⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
      have hxY : x ∈ Y := by
        have hmem := hN₂ (max N₁ N₂) (le_max_right _ _)
        dsimp only [Iso.mapRay_apply, Function.comp_apply] at hmem
        rw [← hxeq, z.symm_apply_apply] at hmem
        exact hmem
      exact hXY.1.notMem_right_of_mem_left hxX hxY
    rcases hexh ε₁ with h1 | h1 <;> rcases hexh ζ₁ with h2 | h2
    · exact hne₁ (h1.trans h2.symm)
    · rw [h2] at hζ₁_X
      exact hXY.not_livesIn_and_livesIn rζ.toEnd ⟨hζ₁_X, hζY⟩
    · rw [h1] at hε₁_X
      exact hXY.not_livesIn_and_livesIn rζ.toEnd ⟨hε₁_X, hζY⟩
    · exact hne₁ (h1.trans h2.symm)
  · exact Or.inl ⟨hεX', hζY'⟩
  · exact Or.inr ⟨hεY', hζX'⟩
  · exfalso
    obtain ⟨rε, rfl⟩ := Quotient.exists_rep ε
    obtain ⟨rζ, rfl⟩ := Quotient.exists_rep ζ
    let ε₁ : G.GraphEnd := (z.symm.mapRay rε).toEnd
    let ζ₁ : G.GraphEnd := (z.symm.mapRay rζ).toEnd
    have hne₁ : ε₁ ≠ ζ₁ := fun heq ↦ hne (mapRay_toEnd_injective z.symm heq)
    have hε₁_Y : (GraphEnd.LivesIn ε₁) Y := by
      refine (hXY.livesIn_or_livesIn ε₁).resolve_left fun hε₁_X ↦ ?_
      obtain ⟨N₁, hN₁⟩ := hεY' rε rfl
      obtain ⟨N₂, hN₂⟩ := hε₁_X (z.symm.mapRay rε) rfl
      obtain ⟨x, hxY, hxeq⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
      have hxX : x ∈ X := by
        have hmem := hN₂ (max N₁ N₂) (le_max_right _ _)
        dsimp only [Iso.mapRay_apply, Function.comp_apply] at hmem
        rw [← hxeq, z.symm_apply_apply] at hmem
        exact hmem
      exact hXY.1.notMem_right_of_mem_left hxX hxY
    have hζ₁_Y : (GraphEnd.LivesIn ζ₁) Y := by
      refine (hXY.livesIn_or_livesIn ζ₁).resolve_left fun hζ₁_X ↦ ?_
      obtain ⟨N₁, hN₁⟩ := hζY' rζ rfl
      obtain ⟨N₂, hN₂⟩ := hζ₁_X (z.symm.mapRay rζ) rfl
      obtain ⟨x, hxY, hxeq⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
      have hxX : x ∈ X := by
        have hmem := hN₂ (max N₁ N₂) (le_max_right _ _)
        dsimp only [Iso.mapRay_apply, Function.comp_apply] at hmem
        rw [← hxeq, z.symm_apply_apply] at hmem
        exact hmem
      exact hXY.1.notMem_right_of_mem_left hxX hxY
    rcases hexh ε₁ with h1 | h1 <;> rcases hexh ζ₁ with h2 | h2
    · exact hne₁ (h1.trans h2.symm)
    · rw [h1] at hε₁_Y
      exact hXY.not_livesIn_and_livesIn rε.toEnd ⟨hεX, hε₁_Y⟩
    · rw [h2] at hζ₁_Y
      exact hXY.not_livesIn_and_livesIn rε.toEnd ⟨hεX, hζ₁_Y⟩
    · exact hne₁ (h1.trans h2.symm)

/-- **Existence of a non-constant skew-difference-invariant Lipschitz harmonic function
(`2-ended.tex:355`)**: every connected, locally finite, recurrent graph `G` quasi-isometric to `ℝ`
admits a non-constant `g ∈ LipschitzHarmonic G` such that `IsSkewDiffInvariant G g`. -/
theorem exists_nonconst_lipschitzHarmonic_isSkewDiffInvariant {G : SimpleGraph V}
    [G.LocallyFinite] [Fact G.Connected] (hrec : IsRecurrent G)
    (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℝ) :
    ∃ g : V → ℝ, g ∈ LipschitzHarmonic G ∧ (∃ x y : V, g x ≠ g y) ∧
      (IsSkewDiffInvariant G) g := by
  have hconn : G.Connected := Fact.out
  have hends : G.endCount = 2 := endCount_eq_two_of_isQuasiIsometric_real hqi
  obtain ⟨ε, ζ, hne, _⟩ := exists_two_graphEnd_of_isQuasiIsometric_real hqi
  obtain ⟨X, Y, hXY, hεX, hζY⟩ := exists_isFiniteCut_livesIn (G := G) hne
  obtain ⟨g, hg, ⟨x₀, y₀, hg_nc⟩, huniq⟩ :=
    exists_unique_smul_add_const_of_mem_lipschitzHarmonic hrec hqi
  have hg_cut_ne : cutFlow G (ohmDual G g) X Y ≠ 0 := fun h0 ↦
    hg_nc (eq_const_of_isRecurrent_of_isQuasiIsometric_real_of_cutFlow_ohmDual_eq_zero
      hrec hqi hg hne hXY hεX hζY h0 x₀ y₀)
  refine ⟨g, hg, ⟨x₀, y₀, hg_nc⟩, fun z ↦ ?_⟩
  have hgz_mem : (g ∘ z) ∈ LipschitzHarmonic G := by
    rw [G.mem_lipschitzHarmonic] at hg ⊢
    exact ⟨isHarmonic_comp_iso z hg.1, isLipschitzFunc_comp_iso z hg.2⟩
  obtain ⟨⟨c, a⟩, hca, _⟩ := huniq (g ∘ z) hgz_mem
  have hdiff : ∀ u v : V, g (z v) - g (z u) = c * (g v - g u) := by
    intro u v
    have hv := hca v
    have hu := hca u
    dsimp only [Function.comp_apply] at hv hu
    rw [hv, hu]; ring
  have hohm : ohmDual G (g ∘ z) = c • ohmDual G g := by
    ext d
    simp only [ohmDual_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    exact hdiff d.snd d.fst
  have hflow_lhs : cutFlow G (ohmDual G (g ∘ z)) X Y = c * cutFlow G (ohmDual G g) X Y := by
    rw [hohm, cutFlow_smul]
  have hflow_abs : |cutFlow G (ohmDual G (g ∘ z)) X Y| = |cutFlow G (ohmDual G g) X Y| := by
    rw [cutFlow_ohmDual_comp_iso hXY g z]
    have hflow_g : IsSourcelessFlow G (ohmDual G g) :=
      (isHarmonic_iff_isSourcelessFlow_ohmDual G g).mp (G.mem_lipschitzHarmonic.mp hg).1
    exact (abs_cutFlow_eq_of_isSourcelessFlow hconn hends hne hflow_g hXY
      (isFiniteCut_image_iso hXY z) hεX hζY
      (image_cut_separates_two_ends hconn hends hne hXY hεX hζY z)).symm
  rw [hflow_lhs, abs_mul] at hflow_abs
  have hc_abs : |c| = 1 := mul_right_cancel₀ (abs_ne_zero.mpr hg_cut_ne) (by linarith)
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with rfl | rfl
  · exact ⟨1, Or.inl rfl, hdiff⟩
  · exact ⟨-1, Or.inr rfl, hdiff⟩

/-- **Golden mean lower bound on the connective constant of `2`-ended vertex-transitive graphs
(`Theorem \label{muphi}`, `2-ended.tex:107-109, 348-356`)**: if `G` is a connected, locally
finite, `2`-ended vertex-transitive graph in which every vertex has degree at least `3` (excluding
the `2`-regular bi-infinite path `hasse ℤ` where `μ = 1 < φ`), then `φ ≤ μ(G)`. -/
theorem goldenRatio_le_connectiveConstant_of_endCount_eq_two_of_isVertexTransitive
    {G : SimpleGraph V} [G.LocallyFinite] [Fact G.Connected]
    (hends : G.endCount = 2) (hvt : G.IsVertexTransitive) (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    Real.goldenRatio ≤ connectiveConstant G := by
  obtain ⟨g, hg, hnc, hskew⟩ := exists_nonconst_lipschitzHarmonic_isSkewDiffInvariant
    (isRecurrent_of_endCount_eq_two_of_isVertexTransitive hends hvt)
    (isQuasiIsometric_real_of_endCount_eq_two_of_isVertexTransitive hends hvt)
  exact goldenRatio_le_connectiveConstant_of_isSkewDiffInvariant Fact.out hvt hdeg
    (G.mem_lipschitzHarmonic.mp hg).1 hnc hskew

/-- Variant of `goldenRatio_le_connectiveConstant_of_endCount_eq_two_of_isVertexTransitive`
requiring only a single vertex of degree at least `3`. -/
theorem goldenRatio_le_connectiveConstant_of_endCount_eq_two_of_exists_degree_ge_three
    {G : SimpleGraph V} [G.LocallyFinite] [Fact G.Connected]
    (hends : G.endCount = 2) (hvt : G.IsVertexTransitive) (hdeg : ∃ v : V, 3 ≤ G.degree v) :
    Real.goldenRatio ≤ connectiveConstant G := by
  obtain ⟨g, hg, hnc, hskew⟩ := exists_nonconst_lipschitzHarmonic_isSkewDiffInvariant
    (isRecurrent_of_endCount_eq_two_of_isVertexTransitive hends hvt)
    (isQuasiIsometric_real_of_endCount_eq_two_of_isVertexTransitive hends hvt)
  exact goldenRatio_le_connectiveConstant_of_exists_degree_ge_three Fact.out hvt hdeg
    (G.mem_lipschitzHarmonic.mp hg).1 hnc hskew

end SkewDifferenceInvariance

/-! ### 2. Even Degrees in 2-Ended Edge-Transitive Graphs -/

section EdgeTransitiveEvenDegree

variable {V : Type*}

private lemma harmonic_sum_neighborFinset_sub_eq_zero {G : SimpleGraph V} [G.LocallyFinite]
    {g : V → ℝ} (hg : G.IsHarmonic g) (o : V) :
    ∑ u ∈ G.neighborFinset o, (g u - g o) = 0 := by
  have hknl := ((isHarmonic_iff_isSourcelessFlow_ohmDual G g).mp hg).2 o
  rw [isKirchhoffNodeAt_iff, netFlow_def] at hknl
  have hsum : ∑ u ∈ G.neighborFinset o, (g o - g u) = 0 := by
    simpa [ohmDual_apply, Finset.sum_attach] using hknl
  calc ∑ u ∈ G.neighborFinset o, (g u - g o)
      = -∑ u ∈ G.neighborFinset o, (g o - g u) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = 0 := by rw [hsum, neg_zero]

/-- **Watkins's even-degree theorem for `2`-ended edge-transitive graphs
(`Corollary \label{cor ET}`, `2-ended.tex:100, 362-371`)**: every vertex of a connected, locally
finite, `2`-ended edge-transitive graph has even degree. -/
theorem even_degree_of_endCount_eq_two_of_isEdgeTransitive {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] (hends : G.endCount = 2) (het : G.IsEdgeTransitive) (o : V) :
    Even (G.degree o) := by
  classical
  have hconn : G.Connected := Fact.out
  by_contra hodd
  obtain ⟨g, hg_mem, ⟨x₀, y₀, hg_nc⟩, hskew⟩ :=
    exists_nonconst_lipschitzHarmonic_isSkewDiffInvariant
      (isRecurrent_of_endCount_eq_two_of_isEdgeTransitive hends het)
      (isQuasiIsometric_real_of_endCount_eq_two_of_isEdgeTransitive hends het)
  have hg : G.IsHarmonic g := (G.mem_lipschitzHarmonic.mp hg_mem).1
  have hdeg_pos : 0 < G.degree o := by
    by_contra h0
    have hev : Even (G.degree o) := by
      have : G.degree o = 0 := by omega
      rw [this]; exact Even.zero
    exact hodd hev
  obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree o ▸ hdeg_pos)
  have hu₀_adj : G.Adj o u₀ := (G.mem_neighborFinset o u₀).mp hu₀_mem
  have hex_neq : ∃ u ∈ G.neighborFinset o, ∃ v ∈ G.neighborFinset o,
      |g o - g u| ≠ |g o - g v| := by
    by_contra hall_eq
    push Not at hall_eq
    let c : ℝ := |g o - g u₀|
    by_cases hc0 : c = 0
    · have hzero_edge : ∀ a b : V, G.Adj a b → g a = g b := by
        intro a b hab
        obtain ⟨z, hsym⟩ := het hu₀_adj hab
        obtain ⟨σ, hσ, hdiff⟩ := hskew z
        have habs_ab : |g b - g a| = |g u₀ - g o| := by
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hdiff o u₀, abs_mul]
            rcases hσ with rfl | rfl <;> simp
          · rw [_root_.abs_sub_comm, hdiff o u₀, abs_mul]
            rcases hσ with rfl | rfl <;> simp
        have h0' : |g b - g a| = 0 := by
          rw [habs_ab, _root_.abs_sub_comm]; exact hc0
        exact (sub_eq_zero.mp (abs_eq_zero.mp h0')).symm
      obtain ⟨p⟩ := hconn.preconnected x₀ y₀
      have hwalk_eq : ∀ {a b : V}, G.Walk a b → g a = g b := by
        intro a b q
        induction q with
        | nil => rfl
        | @cons u v _ hadj _ ih => exact (hzero_edge u v hadj).trans ih
      exact hg_nc (hwalk_eq p)
    · let P := (G.neighborFinset o).filter (fun u ↦ g u - g o = c)
      let N := (G.neighborFinset o).filter (fun u ↦ g u - g o ≠ c)
      have hPN_card : P.card + N.card = G.degree o := by
        rw [← G.card_neighborFinset_eq_degree o]
        exact Finset.card_filter_add_card_filter_not _
      have hP_val : ∀ u ∈ P, g u - g o = c := fun u hu ↦ (Finset.mem_filter.mp hu).2
      have hN_val : ∀ u ∈ N, g u - g o = -c := by
        intro u hu
        have hmem := (Finset.mem_filter.mp hu).1
        have hne := (Finset.mem_filter.mp hu).2
        have habs : |g u - g o| = c := by
          rw [_root_.abs_sub_comm]; exact hall_eq u hmem u₀ hu₀_mem
        rcases abs_eq (abs_nonneg (g o - g u₀)) |>.mp habs with hpos | hneg
        · exact absurd hpos hne
        · exact hneg
      have hsum_split : ∑ u ∈ G.neighborFinset o, (g u - g o) =
          (∑ u ∈ P, (g u - g o)) + ∑ u ∈ N, (g u - g o) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [harmonic_sum_neighborFinset_sub_eq_zero hg o,
        Finset.sum_congr rfl hP_val, Finset.sum_congr rfl hN_val] at hsum_split
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum_split
      have hdiff_zero : ((P.card : ℝ) - (N.card : ℝ)) * c = 0 := by linarith
      have hcard_eq_R : (P.card : ℝ) = (N.card : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff_zero).resolve_right hc0)
      have hcard_eq : P.card = N.card := Nat.cast_injective hcard_eq_R
      exact hodd ⟨P.card, by omega⟩
  obtain ⟨u, hu_mem, v, hv_mem, huv_neq⟩ := hex_neq
  obtain ⟨z, hsym⟩ := het ((G.mem_neighborFinset o u).mp hu_mem)
    ((G.mem_neighborFinset o v).mp hv_mem)
  obtain ⟨σ, hσ, hdiff⟩ := hskew z
  have habs_z : |g (z o) - g (z u)| = |g o - g u| := by
    rw [_root_.abs_sub_comm (g (z o)), hdiff o u, abs_mul, _root_.abs_sub_comm (g u)]
    rcases hσ with rfl | rfl <;> simp
  rcases Sym2.eq_iff.mp hsym with ⟨hzo, hzu⟩ | ⟨hzo, hzu⟩
  · rw [hzo, hzu] at habs_z
    exact huv_neq habs_z.symm
  · rw [hzo, hzu, _root_.abs_sub_comm] at habs_z
    exact huv_neq habs_z.symm

end EdgeTransitiveEvenDegree

/-! ### 3. 3-Edge-Colorability and 1-Factorization -/

section CubicEdgeColoring

variable {V : Type*}

private lemma even_walk_length_of_abs_sub_eq {H : SimpleGraph V} {g : V → ℝ} {d : ℝ}
    (hd : 0 < d) (hedge : ∀ {x y : V}, H.Adj x y → |g y - g x| = d) :
    ∀ {u w : V} (p : H.Walk u w),
      ∃ z : ℤ, g w - g u = (z : ℝ) * d ∧ (z % 2 = 0 ↔ Even p.length) := by
  intro u w p
  induction p with
  | nil =>
    exact ⟨0, by simp, by simp⟩
  | @cons x y w hadj q ih =>
    obtain ⟨z', hzw, hpar⟩ := ih
    have habs : |g y - g x| = d := hedge hadj
    rcases abs_eq hd.le |>.mp habs with hpos | hneg
    · refine ⟨z' + 1, ?_, ?_⟩
      · push_cast; linarith
      · rw [Walk.length_cons, Nat.even_add_one, ← hpar]
        omega
    · refine ⟨z' - 1, ?_, ?_⟩
      · push_cast; linarith
      · rw [Walk.length_cons, Nat.even_add_one, ← hpar]
        omega

private lemma even_closed_walk_of_abs_sub_eq {H : SimpleGraph V} {g : V → ℝ} {d : ℝ}
    (hd : 0 < d) (hedge : ∀ {x y : V}, H.Adj x y → |g y - g x| = d)
    {u : V} (p : H.Walk u u) : Even p.length := by
  obtain ⟨z, hzu, hpar⟩ := even_walk_length_of_abs_sub_eq hd hedge p
  rw [sub_self] at hzu
  have hz0 : (z : ℝ) = 0 := (mul_eq_zero.mp hzu.symm).resolve_right hd.ne'
  have hz : z = 0 := Int.cast_eq_zero.mp hz0
  exact hpar.mp (by rw [hz]; rfl)

private lemma exists_properEdgeColoring_two_of_isRegularOfDegree_two_of_even_closed
    {H : SimpleGraph V} [H.LocallyFinite] (hreg : H.IsRegularOfDegree 2)
    (heven : ∀ (u : V) (p : H.Walk u u), Even p.length) :
    ∃ c : H.EdgeLabeling (Fin 2), H.IsProperEdgeColoring c := by
  classical
  have hdeg2 : ∀ v : V, (H.neighborFinset v).card = 2 := fun v ↦
    (H.card_neighborFinset_eq_degree v).trans (hreg v)
  let otherNbr : ∀ x y : V, H.Adj x y → V := fun x y hadj ↦ by
    have hcard : ((H.neighborFinset x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset x y).mpr hadj), hdeg2 x]
    exact (Finset.card_eq_one.mp hcard).choose
  have hother_spec : ∀ {x y : V} (hadj : H.Adj x y),
      H.Adj x (otherNbr x y hadj) ∧ otherNbr x y hadj ≠ y ∧
        ∀ w : V, H.Adj x w → w = y ∨ w = otherNbr x y hadj := by
    intro x y hadj
    have hcard : ((H.neighborFinset x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset x y).mpr hadj), hdeg2 x]
    have heq : (H.neighborFinset x).erase y = {otherNbr x y hadj} :=
      (Finset.card_eq_one.mp hcard).choose_spec
    have hmem : otherNbr x y hadj ∈ (H.neighborFinset x).erase y :=
      heq ▸ Finset.mem_singleton_self _
    refine ⟨(H.mem_neighborFinset x _).mp (Finset.mem_of_mem_erase hmem),
      Finset.ne_of_mem_erase hmem, fun w hw ↦ ?_⟩
    by_cases hwy : w = y
    · exact Or.inl hwy
    · have hw' : w ∈ (H.neighborFinset x).erase y :=
        Finset.mem_erase.mpr ⟨hwy, (H.mem_neighborFinset x w).mpr hw⟩
      rw [heq, Finset.mem_singleton] at hw'
      exact Or.inr hw'
  have hother_invol : ∀ {x y : V} (hadj : H.Adj x y),
      otherNbr x (otherNbr x y hadj) (hother_spec hadj).1 = y := by
    intro x y hadj
    obtain ⟨_, _, huniv⟩ := hother_spec (hother_spec hadj).1
    rcases huniv y hadj with h | h
    · exact absurd h.symm (hother_spec hadj).2.1
    · exact h.symm
  let τ : Equiv.Perm H.Dart :=
    { toFun := fun d ↦ ⟨(d.snd, otherNbr d.snd d.fst d.adj.symm), (hother_spec d.adj.symm).1⟩
      invFun := fun d ↦ ⟨(otherNbr d.fst d.snd d.adj, d.fst), (hother_spec d.adj).1.symm⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext (hother_invol d.adj.symm) rfl)
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (hother_invol d.adj)) }
  have hτ_symm : ∀ d : H.Dart, (τ d).symm = τ.symm d.symm := fun _ ↦ rfl
  have hτ_inv_symm : ∀ d : H.Dart, (τ.symm d).symm = τ d.symm := fun d ↦ by
    have h1 := congrArg Dart.symm (hτ_symm d.symm)
    simpa [Dart.symm_symm] using h1.symm
  have hzpow_symm : ∀ (k : ℤ) (d : H.Dart), ((τ ^ k) d).symm = (τ ^ (-k)) d.symm := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro d; rfl
    · intro k ih d
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hτ_symm, neg_add, ← sub_eq_add_neg,
        zpow_sub_one, Equiv.Perm.mul_apply]
      rfl
    · intro k ih d
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      have hinv_d : (τ⁻¹ d).symm = τ d.symm := hτ_inv_symm d
      have hneg : -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 := by ring
      rw [hinv_d, hneg, zpow_add_one, Equiv.Perm.mul_apply]
  have hno_rev : ∀ (k : ℤ) (d : H.Dart), (τ ^ k) d ≠ d.symm := by
    have hno_nat : ∀ (m : ℕ) (d : H.Dart), (τ ^ m) d ≠ d.symm := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro d heq
        rcases m with _ | _ | m
        · exact d.adj.ne (congrArg (fun x : H.Dart ↦ x.fst) heq)
        · exact (hother_spec d.adj.symm).2.1 (congrArg (fun x : H.Dart ↦ x.snd) heq)
        · have heq' : (τ ^ m) (τ d) = (τ d).symm := by
            have hstep := congrArg τ.symm heq
            rw [← hτ_symm, pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply,
              pow_succ, Equiv.Perm.mul_apply] at hstep
            exact hstep
          exact ih m (by omega) (τ d) heq'
    intro k d heq
    cases k with
    | ofNat n => exact hno_nat n d heq
    | negSucc n =>
      have h1 : (τ ^ (n + 1)) d.symm = d := by
        have hstep := congrArg (τ ^ (n + 1)) heq
        rw [Int.negSucc_eq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add] at hstep
        have hstep' : d = (τ ^ ((n + 1 : ℕ) : ℤ)) d.symm := by simpa using hstep
        exact_mod_cast hstep'.symm
      exact hno_nat (n + 1) d.symm (by simpa [Dart.symm_symm] using h1)
  let SameOrbit (d₁ d₂ : H.Dart) : Prop :=
    ∃ k : ℤ, (τ ^ k) d₁ = d₂ ∨ (τ ^ k) d₁ = d₂.symm
  have horb_refl : ∀ d, SameOrbit d d := fun d ↦ ⟨0, Or.inl rfl⟩
  have horb_symm : ∀ {d₁ d₂}, SameOrbit d₁ d₂ → SameOrbit d₂ d₁ := by
    rintro d₁ d₂ ⟨k, hk | hk⟩
    · refine ⟨-k, Or.inl ?_⟩
      rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    · refine ⟨k, Or.inr ?_⟩
      have h1 := congrArg (τ ^ k) (congrArg Dart.symm hk)
      rw [Dart.symm_symm, hzpow_symm, ← Equiv.Perm.mul_apply, ← zpow_add] at h1
      simpa using h1.symm
  have horb_trans : ∀ {d₁ d₂ d₃}, SameOrbit d₁ d₂ → SameOrbit d₂ d₃ → SameOrbit d₁ d₃ := by
    rintro d₁ d₂ d₃ ⟨k₁, hk₁ | hk₁⟩ ⟨k₂, hk₂ | hk₂⟩
    · refine ⟨k₂ + k₁, Or.inl ?_⟩
      rw [zpow_add, Equiv.Perm.mul_apply, hk₁, hk₂]
    · refine ⟨k₂ + k₁, Or.inr ?_⟩
      rw [zpow_add, Equiv.Perm.mul_apply, hk₁, hk₂]
    · refine ⟨-k₂ + k₁, Or.inr ?_⟩
      have h1 := congrArg Dart.symm hk₂
      rw [hzpow_symm] at h1
      rw [zpow_add, Equiv.Perm.mul_apply, hk₁, h1]
    · refine ⟨-k₂ + k₁, Or.inl ?_⟩
      have h1 := congrArg Dart.symm hk₂
      rw [hzpow_symm, Dart.symm_symm] at h1
      rw [zpow_add, Equiv.Perm.mul_apply, hk₁, h1]
  let orbitSetoid : Setoid H.Dart := ⟨SameOrbit, ⟨horb_refl, horb_symm, horb_trans⟩⟩
  let rep (d : H.Dart) : H.Dart := (Quotient.mk orbitSetoid d).out
  have hrep_orb : ∀ d : H.Dart, SameOrbit (rep d) d := fun d ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk orbitSetoid d))
  have hrep_eq : ∀ {d₁ d₂ : H.Dart}, SameOrbit d₁ d₂ → rep d₁ = rep d₂ := fun h ↦
    congrArg Quotient.out (Quotient.sound h)
  have hex_orbitWalk : ∀ (d₀ : H.Dart) (m : ℕ),
      ∃ p : H.Walk d₀.fst ((τ ^ m) d₀).fst, p.length = m := by
    intro d₀ m
    induction m with
    | zero => exact ⟨Walk.nil, rfl⟩
    | succ m ih =>
      obtain ⟨p, hp⟩ := ih
      have hadj : H.Adj ((τ ^ m) d₀).fst ((τ ^ (m + 1)) d₀).fst := by
        have h1 := ((τ ^ m) d₀).adj
        simp [pow_succ', Equiv.Perm.mul_apply, τ]
      exact ⟨p.append (Walk.cons hadj Walk.nil), by simp [hp]⟩
  have hperiod_even : ∀ (d₀ : H.Dart) (m : ℕ), 0 < m → (τ ^ m) d₀ = d₀ → Even m := by
    intro d₀ m _ hm_eq
    obtain ⟨p, hp⟩ := hex_orbitWalk d₀ m
    have hfst : ((τ ^ m) d₀).fst = d₀.fst := congrArg (fun x : H.Dart ↦ x.fst) hm_eq
    let hwalk : H.Walk d₀.fst d₀.fst := p.copy rfl hfst
    rw [← hp, ← Walk.length_copy p rfl hfst]
    exact heven d₀.fst hwalk
  have hk_par_uniq : ∀ (d₀ d : H.Dart) (k₁ k₂ : ℤ),
      ((τ ^ k₁) d₀ = d ∨ (τ ^ k₁) d₀ = d.symm) →
      ((τ ^ k₂) d₀ = d ∨ (τ ^ k₂) d₀ = d.symm) →
      k₁.natAbs % 2 = k₂.natAbs % 2 := by
    intro d₀ d k₁ k₂ h1 h2
    have hdiff_eq : (τ ^ (k₂ - k₁)) d₀ = d₀ := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [sub_eq_add_neg, add_comm k₂ (-k₁), zpow_add, Equiv.Perm.mul_apply, h2, ← h1,
          ← Equiv.Perm.mul_apply, ← zpow_add]; simp
      · exfalso
        have hinv1 : (τ ^ (-k₁)) d = d₀ := by
          rw [← h1, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
        have hinv1s : (τ ^ k₁) d.symm = d₀.symm := by
          have := congrArg Dart.symm hinv1
          rw [hzpow_symm, neg_neg] at this
          exact this
        have hrev : (τ ^ (k₁ + k₂)) d₀ = d₀.symm := by
          rw [zpow_add, Equiv.Perm.mul_apply, h2, hinv1s]
        exact hno_rev (k₁ + k₂) d₀ hrev
      · exfalso
        have hinv1 : (τ ^ (-k₁)) d.symm = d₀ := by
          rw [← h1, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
        have hinv1d : (τ ^ k₁) d = d₀.symm := by
          have := congrArg Dart.symm hinv1
          rw [hzpow_symm, neg_neg, Dart.symm_symm] at this
          exact this
        have hrev : (τ ^ (k₁ + k₂)) d₀ = d₀.symm := by
          rw [zpow_add, Equiv.Perm.mul_apply, h2, hinv1d]
        exact hno_rev (k₁ + k₂) d₀ hrev
      · have hinv1 : (τ ^ (-k₁)) d.symm = d₀ := by
          rw [← h1, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
        rw [sub_eq_add_neg, add_comm k₂ (-k₁), zpow_add, Equiv.Perm.mul_apply, h2, hinv1]
    let m : ℕ := (k₂ - k₁).natAbs
    have hm_eq : (τ ^ m) d₀ = d₀ := by
      cases hk : k₂ - k₁ with
      | ofNat n =>
        have hm_val : m = n := by simp [m, hk]
        rw [hm_val]
        rw [hk, Int.ofNat_eq_natCast, zpow_natCast] at hdiff_eq
        exact hdiff_eq
      | negSucc n =>
        have hm_val : m = n + 1 := by simp [m, hk]
        rw [hm_val]
        have hstep := congrArg (τ ^ (n + 1)) hdiff_eq
        rw [hk, Int.negSucc_eq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add] at hstep
        have hstep' : d₀ = (τ ^ ((n + 1 : ℕ) : ℤ)) d₀ := by simpa using hstep
        exact_mod_cast hstep'.symm
    have hm_even : Even m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0]; exact Even.zero
      · exact hperiod_even d₀ m hmpos hm_eq
    obtain ⟨r, hr⟩ := hm_even
    have hk_sub : k₂ - k₁ = ((2 * r : ℕ) : ℤ) ∨ k₂ - k₁ = -((2 * r : ℕ) : ℤ) := by
      rcases Int.natAbs_eq (k₂ - k₁) with hpos | hneg
      · left; rw [hpos]; change (m : ℤ) = _; omega
      · right; rw [hneg]; change -(m : ℤ) = _; omega
    rcases hk_sub with hpos | hneg <;> omega
  let dartColor (d : H.Dart) : Fin 2 :=
    ⟨(hrep_orb d).choose.natAbs % 2, Nat.mod_lt _ (by decide)⟩
  have hdartColor_spec : ∀ (d : H.Dart) (k : ℤ),
      ((τ ^ k) (rep d) = d ∨ (τ ^ k) (rep d) = d.symm) →
      dartColor d = ⟨k.natAbs % 2, Nat.mod_lt _ (by decide)⟩ := by
    intro d k hk
    ext
    exact hk_par_uniq (rep d) d (hrep_orb d).choose k (hrep_orb d).choose_spec hk
  have hdartColor_symm : ∀ d : H.Dart, dartColor d.symm = dartColor d := by
    intro d
    have hrep_s : rep d.symm = rep d := hrep_eq ⟨0, Or.inr rfl⟩
    apply hdartColor_spec d.symm (hrep_orb d).choose
    rw [hrep_s, Dart.symm_symm]
    exact (hrep_orb d).choose_spec.symm
  let c : H.EdgeLabeling (Fin 2) := fun e ↦
    Quot.liftOn e.1
      (fun p ↦ if hadj : H.Adj p.1 p.2 then dartColor ⟨p, hadj⟩ else 0)
      (by
        rintro ⟨a, b⟩ ⟨a', b'⟩ hrel
        rw [Sym2.rel_iff] at hrel
        rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · by_cases hab : H.Adj a b
          · simp only [dite_eq_left hab, dite_eq_left hab.symm]
            exact (hdartColor_symm ⟨(a, b), hab⟩).symm
          · simp only [dite_eq_right hab, dite_eq_right (fun h : H.Adj b a ↦ hab h.symm)])
  refine ⟨c, SimpleGraph.isProperEdgeColoring_iff_forall_adj.mpr ?_⟩
  intro v w₁ w₂ h₁ h₂ hcol
  by_contra hne
  let d₁ : H.Dart := ⟨(v, w₁), h₁⟩
  let d₂ : H.Dart := ⟨(v, w₂), h₂⟩
  have hw₂_eq : w₂ = otherNbr v w₁ h₁ :=
    ((hother_spec h₁).2.2 w₂ h₂).resolve_left (fun h ↦ hne h.symm)
  have hd₂_eq : d₂ = τ d₁.symm := by
    apply Dart.ext
    ext
    · rfl
    · exact hw₂_eq
  have horb12 : SameOrbit d₁ d₂ := by
    refine ⟨-1, Or.inr ?_⟩
    have hsym2 : d₂.symm = τ.symm d₁ := by
      rw [hd₂_eq, hτ_symm, Dart.symm_symm]
    simpa [zpow_neg_one] using hsym2.symm
  have hrep12 : rep d₂ = rep d₁ := (hrep_eq horb12).symm
  let k₁ : ℤ := (hrep_orb d₁).choose
  have hk₁ : (τ ^ k₁) (rep d₁) = d₁ ∨ (τ ^ k₁) (rep d₁) = d₁.symm :=
    (hrep_orb d₁).choose_spec
  have hcol1 : c ⟨s(v, w₁), h₁⟩ = dartColor d₁ := dite_eq_left h₁
  have hcol2 : c ⟨s(v, w₂), h₂⟩ = dartColor d₂ := dite_eq_left h₂
  rw [hcol1, hcol2] at hcol
  rcases hk₁ with hk₁_dir | hk₁_rev
  · have hk₂ : (τ ^ (k₁ - 1)) (rep d₂) = d₂.symm := by
      rw [hrep12, sub_eq_add_neg, add_comm k₁ (-1), zpow_add, Equiv.Perm.mul_apply, hk₁_dir,
        hd₂_eq, hτ_symm, Dart.symm_symm, zpow_neg_one]
      rfl
    rw [hdartColor_spec d₂ (k₁ - 1) (Or.inr hk₂)] at hcol
    have hmod : k₁.natAbs % 2 = (k₁ - 1).natAbs % 2 := congrArg Fin.val hcol
    omega
  · have hk₂ : (τ ^ (k₁ + 1)) (rep d₂) = d₂ := by
      rw [hrep12, add_comm k₁ 1, zpow_add, Equiv.Perm.mul_apply, hk₁_rev, zpow_one, hd₂_eq]
    rw [hdartColor_spec d₂ (k₁ + 1) (Or.inl hk₂)] at hcol
    have hmod : k₁.natAbs % 2 = (k₁ + 1).natAbs % 2 := congrArg Fin.val hcol
    omega

private lemma exists_properEdgeColoring_three_of_cubic_isSkewDiffInvariant
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3) (hvt : G.IsVertexTransitive)
    {g : V → ℝ} (hharm : G.IsHarmonic g) (hnonconst : ∃ x y : V, g x ≠ g y)
    (hskew : (IsSkewDiffInvariant G) g) :
    ∃ c : G.EdgeLabeling (Fin 3), G.IsProperEdgeColoring c := by
  classical
  obtain ⟨o⟩ := hconn.nonempty
  have hcard3 : (G.neighborFinset o).card = 3 := (G.card_neighborFinset_eq_degree o).trans (hreg o)
  obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, hnbr_o⟩ := Finset.card_eq_three.mp hcard3
  let d₁ : ℝ := g v₁ - g o
  let d₂ : ℝ := g v₂ - g o
  let d₃ : ℝ := g v₃ - g o
  let absDiffEdge : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y ↦ |g y - g x|, fun _ _ ↦ _root_.abs_sub_comm _ _⟩
  have hsum_d : d₁ + d₂ + d₃ = 0 := by
    have hsum := harmonic_sum_neighborFinset_sub_eq_zero hharm o
    rw [hnbr_o, Finset.sum_insert (by simp [hv12, hv13]),
      Finset.sum_insert (by simp [hv23]), Finset.sum_singleton] at hsum
    linarith [show d₁ = g v₁ - g o from rfl, show d₂ = g v₂ - g o from rfl,
      show d₃ = g v₃ - g o from rfl]
  have hd_nonzero : ¬ (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0) := by
    rintro ⟨h1, h2, h3⟩
    have hzero_edge : ∀ a b : V, G.Adj a b → g a = g b := by
      intro a b hab
      obtain ⟨z, rfl⟩ := hvt o a
      let w : V := z.symm b
      have hw_adj : G.Adj o w := by
        simpa [w] using z.symm.map_rel_iff.mpr hab
      have hw_mem : w ∈ G.neighborFinset o := (G.mem_neighborFinset o w).mpr hw_adj
      rw [hnbr_o, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw_mem
      have hgw : g w - g o = 0 := by
        rcases hw_mem with rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3
      obtain ⟨σ, _, hdiff⟩ := hskew z
      have hsub : g (z w) - g (z o) = 0 := by rw [hdiff o w, hgw, mul_zero]
      rw [z.apply_symm_apply] at hsub
      exact (sub_eq_zero.mp hsub).symm
    obtain ⟨x₀, y₀, hxy₀⟩ := hnonconst
    obtain ⟨p⟩ := hconn.preconnected x₀ y₀
    have hwalk_eq : ∀ {a b : V}, G.Walk a b → g a = g b := by
      intro a b q
      induction q with
      | nil => rfl
      | @cons u v _ hadj _ ih => exact (hzero_edge u v hadj).trans ih
    exact hxy₀ (hwalk_eq p)
  have assemble_from_split : ∀ (r : ℝ),
      (∀ x : V, ((G.neighborFinset x).filter (fun y ↦ |g y - g x| = r)).card = 1) →
      (∀ x : V, ((G.neighborFinset x).filter (fun y ↦ |g y - g x| ≠ r)).card = 2) →
      (∀ (u : V) (p : (SimpleGraph.fromEdgeSet
          {e : Sym2 V | e ∈ G.edgeSet ∧ absDiffEdge e ≠ r}).Walk u u), Even p.length) →
      ∃ c : G.EdgeLabeling (Fin 3), G.IsProperEdgeColoring c := by
    intro r hcard1 hcard2 hevenH
    let H : SimpleGraph V :=
      SimpleGraph.fromEdgeSet {e : Sym2 V | e ∈ G.edgeSet ∧ absDiffEdge e ≠ r}
    have hH_adj : ∀ x y : V, H.Adj x y ↔ G.Adj x y ∧ |g y - g x| ≠ r := by
      intro x y
      simp only [H, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
      exact ⟨fun ⟨⟨hadj, hne⟩, _⟩ ↦ ⟨hadj, hne⟩, fun ⟨hadj, hne⟩ ↦ ⟨⟨hadj, hne⟩, hadj.ne⟩⟩
    let _ : H.LocallyFinite := fun x ↦
      ((G.neighborSet x).toFinite.subset (fun y hy ↦ ((hH_adj x y).mp hy).1)).fintype
    have hH_reg : H.IsRegularOfDegree 2 := by
      intro x
      rw [← H.card_neighborFinset_eq_degree x, ← hcard2 x]
      congr 1; ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, hH_adj]
    obtain ⟨cH, hcH⟩ :=
      exists_properEdgeColoring_two_of_isRegularOfDegree_two_of_even_closed hH_reg hevenH
    let c : G.EdgeLabeling (Fin 3) := fun e ↦
      if hH_e : (e : Sym2 V) ∈ H.edgeSet then
        (cH ⟨e.1, hH_e⟩).succ
      else
        0
    refine ⟨c, SimpleGraph.isProperEdgeColoring_iff_forall_adj.mpr ?_⟩
    intro x w₁ w₂ h₁ h₂ hcol
    have he1_iff : s(x, w₁) ∈ H.edgeSet ↔ |g w₁ - g x| ≠ r := by
      rw [SimpleGraph.mem_edgeSet, hH_adj]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h₁, h⟩⟩
    have he2_iff : s(x, w₂) ∈ H.edgeSet ↔ |g w₂ - g x| ≠ r := by
      rw [SimpleGraph.mem_edgeSet, hH_adj]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h₂, h⟩⟩
    by_cases h1r : |g w₁ - g x| = r <;> by_cases h2r : |g w₂ - g x| = r
    · have hsub1 : (G.neighborFinset x).filter (fun y ↦ |g y - g x| = r) = {w₁} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset x w₁).mpr h₁, h1r⟩, fun y hy ↦ by
            have hle : ({w₁, y} : Finset V).card ≤ 1 := by
              rw [← hcard1 x]
              exact Finset.card_le_card fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with hz1 | hz2
                · rw [hz1]; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x w₁).mpr h₁, h1r⟩
                · rw [hz2]; exact hy
            by_contra hyw
            rw [Finset.card_pair (Ne.symm hyw)] at hle; omega⟩
      have hw₂_mem : w₂ ∈ (G.neighborFinset x).filter (fun y ↦ |g y - g x| = r) :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x w₂).mpr h₂, h2r⟩
      rw [hsub1, Finset.mem_singleton] at hw₂_mem
      exact hw₂_mem.symm
    · exfalso
      have hn1 : s(x, w₁) ∉ H.edgeSet := fun h ↦ (he1_iff.mp h) h1r
      have hy2 : s(x, w₂) ∈ H.edgeSet := he2_iff.mpr h2r
      simp only [c, dite_eq_right hn1, dite_eq_left hy2] at hcol
      exact Fin.succ_ne_zero _ hcol.symm
    · exfalso
      have hy1 : s(x, w₁) ∈ H.edgeSet := he1_iff.mpr h1r
      have hn2 : s(x, w₂) ∉ H.edgeSet := fun h ↦ (he2_iff.mp h) h2r
      simp only [c, dite_eq_left hy1, dite_eq_right hn2] at hcol
      exact Fin.succ_ne_zero _ hcol
    · have hy1 : s(x, w₁) ∈ H.edgeSet := he1_iff.mpr h1r
      have hy2 : s(x, w₂) ∈ H.edgeSet := he2_iff.mpr h2r
      simp only [c, dite_eq_left hy1, dite_eq_left hy2] at hcol
      have hcH_eq : cH ⟨s(x, w₁), hy1⟩ = cH ⟨s(x, w₂), hy2⟩ := Fin.succ_injective _ hcol
      exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hcH) x w₁ w₂ hy1 hy2 hcH_eq
  have hcard_eq_o : ∀ (x : V) (r : ℝ),
      ((G.neighborFinset x).filter (fun y ↦ |g y - g x| = r)).card =
      ((G.neighborFinset o).filter (fun w ↦ |g w - g o| = r)).card := by
    intro x r
    obtain ⟨z, rfl⟩ := hvt o x
    obtain ⟨σ, hσ, hdiff⟩ := hskew z
    refine Finset.card_bij (fun y _ ↦ z.symm y) (fun y hy ↦ ?_)
      (fun y₁ _ y₂ _ h ↦ z.symm.injective h) (fun w hw ↦ ?_)
    · simp only [Finset.mem_filter, G.mem_neighborFinset] at hy ⊢
      have hadj' : G.Adj o (z.symm y) := by
        simpa [z.symm_apply_apply] using z.symm.map_rel_iff.mpr hy.1
      refine ⟨hadj', ?_⟩
      have h1 : g (z (z.symm y)) - g (z o) = σ * (g (z.symm y) - g o) := hdiff o (z.symm y)
      rw [z.apply_symm_apply] at h1
      rw [h1, abs_mul] at hy
      rcases hσ with rfl | rfl <;> simpa using hy.2
    · simp only [Finset.mem_filter, G.mem_neighborFinset] at hw ⊢
      refine ⟨z w, ⟨z.map_rel_iff.mpr hw.1, ?_⟩, z.symm_apply_apply w⟩
      rw [hdiff o w, abs_mul]
      rcases hσ with rfl | rfl <;> simpa using hw.2
  have hedge_abs_mem : ∀ {x y : V}, G.Adj x y →
      |g y - g x| = |d₁| ∨ |g y - g x| = |d₂| ∨ |g y - g x| = |d₃| := by
    intro x y hadj
    obtain ⟨z, rfl⟩ := hvt o x
    obtain ⟨σ, hσ, hdiff⟩ := hskew z
    have hw_adj : G.Adj o (z.symm y) := by
      simpa [z.symm_apply_apply] using z.symm.map_rel_iff.mpr hadj
    have hw_mem : z.symm y ∈ G.neighborFinset o := (G.mem_neighborFinset o _).mpr hw_adj
    have habs_eq : |g y - g (z o)| = |g (z.symm y) - g o| := by
      have h1 := hdiff o (z.symm y)
      rw [z.apply_symm_apply] at h1
      rw [h1, abs_mul]
      rcases hσ with rfl | rfl <;> simp
    rw [hnbr_o, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rw [habs_eq]
    rcases hw_mem with h | h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr (Or.inl rfl)
    · rw [h]; exact Or.inr (Or.inr rfl)
  by_cases hdist : |d₁| ≠ |d₂| ∧ |d₁| ≠ |d₃| ∧ |d₂| ≠ |d₃|
  · obtain ⟨h12, h13, h23⟩ := hdist
    let c : G.EdgeLabeling (Fin 3) := fun e ↦
      if absDiffEdge e.1 = |d₁| then 0 else if absDiffEdge e.1 = |d₂| then 1 else 2
    refine ⟨c, SimpleGraph.isProperEdgeColoring_iff_forall_adj.mpr ?_⟩
    intro x w₁ w₂ h₁ h₂ hcol
    obtain ⟨z, rfl⟩ := hvt o x
    obtain ⟨σ, hσ, hdiff⟩ := hskew z
    have hval : ∀ {w : V} (hw : G.Adj (z o) w),
        (w = z v₁ ∧ c ⟨s(z o, w), hw⟩ = 0) ∨
        (w = z v₂ ∧ c ⟨s(z o, w), hw⟩ = 1) ∨
        (w = z v₃ ∧ c ⟨s(z o, w), hw⟩ = 2) := by
      intro w hw
      have hw_adj : G.Adj o (z.symm w) := by
        simpa [z.symm_apply_apply] using z.symm.map_rel_iff.mpr hw
      have hw_mem : z.symm w ∈ G.neighborFinset o := (G.mem_neighborFinset o _).mpr hw_adj
      have habs : |g w - g (z o)| = |g (z.symm w) - g o| := by
        have h1 := hdiff o (z.symm w)
        rw [z.apply_symm_apply] at h1
        rw [h1, abs_mul]
        rcases hσ with rfl | rfl <;> simp
      rw [hnbr_o, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with heq | heq | heq
      · have hw_eq : w = z v₁ := by rw [← z.apply_symm_apply w, heq]
        refine Or.inl ⟨hw_eq, ?_⟩
        have hc0 : absDiffEdge s(z o, w) = |d₁| := by
          change |g w - g (z o)| = |d₁|
          rw [habs, heq]
        exact ite_eq_left hc0
      · have hw_eq : w = z v₂ := by rw [← z.apply_symm_apply w, heq]
        refine Or.inr (Or.inl ⟨hw_eq, ?_⟩)
        have hc1_ne : absDiffEdge s(z o, w) ≠ |d₁| := by
          change |g w - g (z o)| ≠ |d₁|
          rw [habs, heq]; exact h12.symm
        have hc2 : absDiffEdge s(z o, w) = |d₂| := by
          change |g w - g (z o)| = |d₂|
          rw [habs, heq]
        change (if absDiffEdge s(z o, w) = |d₁| then (0 : Fin 3)
          else if absDiffEdge s(z o, w) = |d₂| then 1 else 2) = 1
        rw [ite_eq_right hc1_ne, ite_eq_left hc2]
      · have hw_eq : w = z v₃ := by rw [← z.apply_symm_apply w, heq]
        refine Or.inr (Or.inr ⟨hw_eq, ?_⟩)
        have hc1_ne : absDiffEdge s(z o, w) ≠ |d₁| := by
          change |g w - g (z o)| ≠ |d₁|
          rw [habs, heq]; exact h13.symm
        have hc2_ne : absDiffEdge s(z o, w) ≠ |d₂| := by
          change |g w - g (z o)| ≠ |d₂|
          rw [habs, heq]; exact h23.symm
        change (if absDiffEdge s(z o, w) = |d₁| then (0 : Fin 3)
          else if absDiffEdge s(z o, w) = |d₂| then 1 else 2) = 2
        rw [ite_eq_right hc1_ne, ite_eq_right hc2_ne]
    rcases hval h₁ with ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ <;>
      rcases hval h₂ with ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ <;>
      simp_all
  · have hex_pair : ∃ u_solo w_a w_b : V,
        G.neighborFinset o = {u_solo, w_a, w_b} ∧
        u_solo ≠ w_a ∧ u_solo ≠ w_b ∧ w_a ≠ w_b ∧
        |g w_a - g o| = |g w_b - g o| ∧ 0 < |g w_a - g o| ∧
        |g u_solo - g o| ≠ |g w_a - g o| := by
      have hcoll : |d₁| = |d₂| ∨ |d₁| = |d₃| ∨ |d₂| = |d₃| := by
        by_contra hnone; push Not at hnone; exact hdist hnone
      have from_pair : ∀ (u_solo w_a w_b : V),
          G.neighborFinset o = {u_solo, w_a, w_b} →
          u_solo ≠ w_a → u_solo ≠ w_b → w_a ≠ w_b →
          |g w_a - g o| = |g w_b - g o| →
          ∃ u' a' b' : V, G.neighborFinset o = {u', a', b'} ∧
            u' ≠ a' ∧ u' ≠ b' ∧ a' ≠ b' ∧
            |g a' - g o| = |g b' - g o| ∧ 0 < |g a' - g o| ∧ |g u' - g o| ≠ |g a' - g o| := by
        intro u_solo w_a w_b hset h1 h2 h3 habs_ab
        have hsum3 : (g u_solo - g o) + (g w_a - g o) + (g w_b - g o) = 0 := by
          have hsum := harmonic_sum_neighborFinset_sub_eq_zero hharm o
          rw [hset, Finset.sum_insert (by simp [h1, h2]),
            Finset.sum_insert (by simp [h3]), Finset.sum_singleton] at hsum
          linarith
        have ha_ne0 : g w_a - g o ≠ 0 := by
          intro ha0
          have hb0 : g w_b - g o = 0 := abs_eq_zero.mp (habs_ab.symm.trans (abs_eq_zero.mpr ha0))
          have hu0 : g u_solo - g o = 0 := by linarith
          apply hd_nonzero
          have hmem_all : ∀ w ∈ G.neighborFinset o, g w - g o = 0 := by
            intro w hw
            rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          refine ⟨hmem_all v₁ (hnbr_o ▸ by simp), hmem_all v₂ (hnbr_o ▸ by simp),
            hmem_all v₃ (hnbr_o ▸ by simp)⟩
        have hpos_a : 0 < |g w_a - g o| := abs_pos.mpr ha_ne0
        rcases abs_eq_abs.mp habs_ab with hab | hab
        · refine ⟨u_solo, w_a, w_b, hset, h1, h2, h3, habs_ab, hpos_a, ?_⟩
          have hu_eq : g u_solo - g o = -(2 * (g w_a - g o)) := by linarith
          rw [hu_eq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        · refine ⟨u_solo, w_a, w_b, hset, h1, h2, h3, habs_ab, hpos_a, ?_⟩
          have hu_eq : g u_solo - g o = 0 := by linarith
          rw [hu_eq, abs_zero]
          linarith
      rcases hcoll with h12 | h13 | h23
      · refine from_pair v₃ v₁ v₂ ?_ hv13.symm hv23.symm hv12 h12
        rw [hnbr_o]; ext x; simp; tauto
      · refine from_pair v₂ v₁ v₃ ?_ hv12.symm hv23 hv13 h13
        rw [hnbr_o]; ext x; simp; tauto
      · exact from_pair v₁ v₂ v₃ hnbr_o hv12 hv13 hv23 h23
    obtain ⟨u_solo, w_a, w_b, hset, h1, h2, h3, habs_ab, hpos_a, hne_solo⟩ := hex_pair
    let r_solo : ℝ := |g u_solo - g o|
    let r_pair : ℝ := |g w_a - g o|
    have hcard_solo : ((G.neighborFinset o).filter (fun w ↦ |g w - g o| = r_solo)).card = 1 := by
      have heq : (G.neighborFinset o).filter (fun w ↦ |g w - g o| = r_solo) = {u_solo} := by
        ext w
        rw [Finset.mem_filter, Finset.mem_singleton, hset,
          Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hw_mem, h⟩
          rcases hw_mem with rfl | rfl | rfl
          · rfl
          · exact absurd h hne_solo.symm
          · exact absurd (habs_ab.trans h) hne_solo.symm
        · rintro rfl
          exact ⟨Or.inl rfl, rfl⟩
      rw [heq, Finset.card_singleton]
    have hcard_not_solo :
        ((G.neighborFinset o).filter (fun w ↦ |g w - g o| ≠ r_solo)).card = 2 := by
      have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset o)
        (p := fun w ↦ |g w - g o| = r_solo)
      simp only [ne_eq] at htot ⊢
      rw [hcard_solo, G.card_neighborFinset_eq_degree o, hreg o] at htot
      omega
    refine assemble_from_split r_solo
      (fun x ↦ (hcard_eq_o x r_solo).trans hcard_solo)
      (fun x ↦ by
        have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
          (p := fun y ↦ |g y - g x| = r_solo)
        simp only [ne_eq] at htot ⊢
        rw [(hcard_eq_o x r_solo).trans hcard_solo, G.card_neighborFinset_eq_degree x, hreg x]
          at htot
        omega)
      (fun u p ↦ even_closed_walk_of_abs_sub_eq (g := g) hpos_a (fun {x y} hxy ↦ ?_) p)
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    obtain ⟨⟨hadj, hne⟩, _⟩ := hxy
    simp only [SimpleGraph.mem_edgeSet] at hadj
    change |g y - g x| ≠ r_solo at hne
    rcases hedge_abs_mem hadj with h_d1 | h_d2 | h_d3
    · have hmem_o : v₁ ∈ G.neighborFinset o := hnbr_o ▸ by simp
      rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem_o
      rcases hmem_o with rfl | rfl | rfl
      · exact absurd h_d1 hne
      · exact h_d1
      · exact h_d1.trans habs_ab.symm
    · have hmem_o : v₂ ∈ G.neighborFinset o := hnbr_o ▸ by simp
      rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem_o
      rcases hmem_o with rfl | rfl | rfl
      · exact absurd h_d2 hne
      · exact h_d2
      · exact h_d2.trans habs_ab.symm
    · have hmem_o : v₃ ∈ G.neighborFinset o := hnbr_o ▸ by simp
      rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem_o
      rcases hmem_o with rfl | rfl | rfl
      · exact absurd h_d3 hne
      · exact h_d3
      · exact h_d3.trans habs_ab.symm

/-- **3-edge-colorability of cubic `2`-ended vertex-transitive graphs
(`Corollary \label{cor pm}`, `2-ended.tex:80-82, 375-383`)**: every connected, locally finite,
cubic (`3`-regular), `2`-ended vertex-transitive graph admits a proper `3`-edge-coloring. -/
theorem exists_isProperEdgeColoring_fin_three_of_cubic_endCount_eq_two_of_isVertexTransitive
    {G : SimpleGraph V} [G.LocallyFinite] [Fact G.Connected]
    (hreg : G.IsRegularOfDegree 3) (hends : G.endCount = 2) (hvt : G.IsVertexTransitive) :
    ∃ c : G.EdgeLabeling (Fin 3), G.IsProperEdgeColoring c := by
  obtain ⟨_, hg, hnc, hskew⟩ := exists_nonconst_lipschitzHarmonic_isSkewDiffInvariant
    (isRecurrent_of_endCount_eq_two_of_isVertexTransitive hends hvt)
    (isQuasiIsometric_real_of_endCount_eq_two_of_isVertexTransitive hends hvt)
  exact exists_properEdgeColoring_three_of_cubic_isSkewDiffInvariant Fact.out hreg hvt
    (G.mem_lipschitzHarmonic.mp hg).1 hnc hskew

/-- Line-graph `3`-colorability formulation of `Corollary \label{cor pm}`
(`G.lineGraph.Colorable 3`). -/
theorem colorable_lineGraph_three_of_cubic_endCount_eq_two_of_isVertexTransitive
    {G : SimpleGraph V} [G.LocallyFinite] [Fact G.Connected]
    (hreg : G.IsRegularOfDegree 3) (hends : G.endCount = 2) (hvt : G.IsVertexTransitive) :
    G.lineGraph.Colorable 3 :=
  G.colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
    (exists_isProperEdgeColoring_fin_three_of_cubic_endCount_eq_two_of_isVertexTransitive
      hreg hends hvt)

/-- **Decomposition into three `1`-factors (`Corollary \label{cor pm}`, `2-ended.tex:84`)**: every
connected, locally finite, cubic, `2`-ended vertex-transitive graph is `(1, 3)`-factorable. -/
theorem isKFactorable_one_three_of_cubic_endCount_eq_two_of_isVertexTransitive
    {G : SimpleGraph V} [G.LocallyFinite] [Fact G.Connected]
    (hreg : G.IsRegularOfDegree 3) (hends : G.endCount = 2) (hvt : G.IsVertexTransitive) :
    G.IsKFactorable 1 3 := by
  classical
  obtain ⟨c, hc⟩ :=
    exists_isProperEdgeColoring_fin_three_of_cubic_endCount_eq_two_of_isVertexTransitive
      hreg hends hvt
  let H : Fin 3 → SimpleGraph V := fun i ↦
    SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = i}
  have hH_adj : ∀ (i : Fin 3) (x y : V),
      (H i).Adj x y ↔ ∃ hxy : G.Adj x y, c ⟨s(x, y), hxy⟩ = i := by
    intro i x y
    simp only [H, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨⟨hxy, hci⟩, _⟩ ↦ ⟨hxy, hci⟩, fun ⟨hxy, hci⟩ ↦ ⟨⟨hxy, hci⟩, hxy.ne⟩⟩
  refine ⟨H, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · refine ⟨fun x y hxy ↦ ((hH_adj i x y).mp hxy).1, fun x ↦ Set.encard_eq_one.mpr ?_⟩
    let f : G.neighborFinset x → Fin 3 := fun y ↦
      c ⟨s(x, y.1), (G.mem_neighborFinset x y.1).mp y.2⟩
    have hfinj : Function.Injective f := by
      rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hfeq
      ext
      exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc) x y₁ y₂
        ((G.mem_neighborFinset x y₁).mp hy₁) ((G.mem_neighborFinset x y₂).mp hy₂) hfeq
    have hf_bij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hfinj, ?_⟩
      simp [(G.card_neighborFinset_eq_degree x).trans (hreg x)]
    obtain ⟨⟨y₀, hy₀⟩, hy₀_eq⟩ := hf_bij.2 i
    refine ⟨y₀, Set.ext fun y ↦ ?_⟩
    simp only [SimpleGraph.mem_neighborSet, hH_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxy, hci⟩
      have hfeq : f ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩ = f ⟨y₀, hy₀⟩ :=
        hci.trans hy₀_eq.symm
      exact congrArg Subtype.val (hfinj hfeq)
    · rintro rfl
      exact ⟨(G.mem_neighborFinset x y).mp hy₀, hy₀_eq⟩
  · dsimp only
    rw [SimpleGraph.disjoint_left]
    intro x y hxi hxj
    obtain ⟨hxy, hci⟩ := (hH_adj i x y).mp hxi
    obtain ⟨_, hcj⟩ := (hH_adj j x y).mp hxj
    exact hij (hci.symm.trans hcj)
  · ext x y
    rw [SimpleGraph.iSup_adj]
    simp only [hH_adj]
    exact ⟨fun ⟨_, hxy, _⟩ ↦ hxy, fun hxy ↦ ⟨c ⟨s(x, y), hxy⟩, hxy, rfl⟩⟩

/-- **Decomposition into three perfect matchings (`Corollary \label{cor pm}`, `2-ended.tex:84`)**:
every connected, locally finite, cubic, `2`-ended vertex-transitive graph admits three pairwise
edge-disjoint `1`-factor involutions `μ : Fin 3 → V → V` (inducing three edge-disjoint spanning
`G.Subgraph` perfect matchings) whose edges cover `G`. -/
theorem exists_three_isPerfectMatching_of_cubic_endCount_eq_two_of_isVertexTransitive
    {G : SimpleGraph V} [G.LocallyFinite] [Fact G.Connected]
    (hreg : G.IsRegularOfDegree 3) (hends : G.endCount = 2) (hvt : G.IsVertexTransitive) :
    ∃ (μ : Fin 3 → V → V) (hμ : ∀ i : Fin 3, G.IsOneFactor (μ i)),
      (∀ i : Fin 3, (hμ i).toSubgraph.IsPerfectMatching) ∧
      Pairwise (fun i j ↦ Disjoint (hμ i).toSimpleGraph (hμ j).toSimpleGraph) ∧
      (⨆ i : Fin 3, (hμ i).toSimpleGraph) = G := by
  obtain ⟨H, hH⟩ :=
    isKFactorable_one_three_of_cubic_endCount_eq_two_of_isVertexTransitive hreg hends hvt
  have hex : ∀ i : Fin 3, ∃ (μ : V → V) (hμ : G.IsOneFactor μ), hμ.toSimpleGraph = H i :=
    fun i ↦ G.isKFactor_one_iff_exists_isOneFactor.mp (hH.isKFactor i)
  let μ : Fin 3 → V → V := fun i ↦ (hex i).choose
  let hμ : ∀ i : Fin 3, G.IsOneFactor (μ i) := fun i ↦ (hex i).choose_spec.choose
  have hμ_eq : ∀ i : Fin 3, (hμ i).toSimpleGraph = H i := fun i ↦ (hex i).choose_spec.choose_spec
  refine ⟨μ, hμ, fun i ↦ (hμ i).isPerfectMatching_toSubgraph, fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    rw [hμ_eq i, hμ_eq j]
    exact hH.pairwise_disjoint hij
  · simp_rw [hμ_eq]
    exact hH.iSup_eq

/-- Concrete non-vacuity witness for `Corollary \label{cor pm}`: `SimpleGraph.watkinsGraph` is
`(1, 3)`-factorable (decomposes into three pairwise edge-disjoint perfect matchings). -/
theorem isKFactorable_one_three_watkinsGraph : watkinsGraph.IsKFactorable 1 3 :=
  have : Fact watkinsGraph.Connected := ⟨connected_watkinsGraph⟩
  isKFactorable_one_three_of_cubic_endCount_eq_two_of_isVertexTransitive
    isRegularOfDegree_three_watkinsGraph endCount_watkinsGraph isVertexTransitive_watkinsGraph

end CubicEdgeColoring

end Papers.arxiv_2304_13317

end
