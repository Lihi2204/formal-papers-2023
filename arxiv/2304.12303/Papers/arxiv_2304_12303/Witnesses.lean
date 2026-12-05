module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12303.Defs
public import Papers.arxiv_2304_12303.DegreeBounds
public import Papers.arxiv_2304_12303.Expanders
public import Papers.arxiv_2304_12303.FractionalNash
public import Papers.arxiv_2304_12303.PlanarAndTrees
public import Papers.arxiv_2304_12303.PlanarSeparator
public import Papers.arxiv_2304_12303.RandomGraphs
public import Papers.arxiv_2304_12303.ThresholdTwo
public import Papers.arxiv_2304_12303.TopPlanarBridge

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for `arXiv:2304.12303`

Provides unconditional, non-degenerate joint-hypothesis witnesses inhabiting every local predicate
and headline theorem formalized for Mason DiCicco, Henry Poskanzer, and Daniel Reichman,
*Inoculation strategies for bounded degree graphs* (`arXiv:2304.12303`):

* `starGraph_fin5_isTree`, `starGraph_fin5_isTopologicallyPlanar`, `starGraph_fin5_isWagnerPlanar`:
  the 5-vertex star graph `SimpleGraph.starGraph (0 : Fin 5)` is a connected, topologically planar,
  Wagner-planar tree.
* `starGraph_fin5_headline_witness`: joint non-vacuity for `th:starNash`, `lem:mixedLB`,
  `th:planarsep`, `th:planarLB`, `lemma:trees`, `th:treeLB`, `th:poaDeltaUB`, and
  `th:starthreshold`.
* `completeGraph_fin4_isVertexTransitive`, `completeGraph_fin4_isAlphaExpander`,
  `completeGraph_fin4_headline_witness`: joint non-vacuity for `th:vertexTransitiveNash`,
  `lemma:dismanteling`, and `lemma:PoA expanders` on `K₄`.
* `family_and_random_headline_witness`: joint non-vacuity for `th:largerDeltaLB` (with `Δ = 3`,
  `n = 10`), `th:poathresholdLB` (`biCenterStarGraph 12`), and `th:randomPOA`.
-/

public section

namespace Papers.arxiv_2304_12303

open Finset Filter SimpleGraph
open scoped unitInterval Topology

section StarFin5Witness

/-- The 5-vertex star graph `S₅` is connected. -/
theorem starGraph_fin5_connected : (SimpleGraph.starGraph (0 : Fin 5)).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 5, (SimpleGraph.starGraph (0 : Fin 5)).Reachable 0 w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; exact .rfl
    · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.starGraph_adj, Ne.symm hw])
  exact (h0 u).symm.trans (h0 v)

/-- The 5-vertex star graph `S₅` is acyclic, hence a tree. -/
theorem starGraph_fin5_isTree : (SimpleGraph.starGraph (0 : Fin 5)).IsTree := by
  refine ⟨starGraph_fin5_connected, fun a p hp ↦ ?_⟩
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have hlen_tail : p.support.tail.length = p.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  have hstep0 : ∀ i : ℕ, i < p.length → p.getVert i = 0 ∨ p.getVert (i + 1) = 0 := fun i hi ↦ by
    have hadj := p.adj_getVert_succ hi
    rw [SimpleGraph.starGraph_adj] at hadj
    exact hadj.2
  have h01 := hstep0 0 (by omega)
  have h12 := hstep0 1 (by omega)
  have h23 := hstep0 2 (by omega)
  have hget_tail : ∀ i : ℕ, (hi : i < p.support.tail.length) →
      p.support.tail[i]'hi = p.getVert (i + 1) := fun i hi ↦ by
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
  have hne_tail : ∀ i j : ℕ, (hi : i < p.length) → (hj : j < p.length) → i ≠ j →
      p.getVert (i + 1) ≠ p.getVert (j + 1) := fun i j hi hj hij hEq ↦ by
    have hi' : i < p.support.tail.length := by omega
    have hj' : j < p.support.tail.length := by omega
    have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩)
      (by dsimp only; rw [hget_tail i hi', hget_tail j hj']; exact hEq)
    exact hij (congrArg Fin.val hidx)
  have hne02 : p.getVert 1 ≠ p.getVert 3 := hne_tail 0 2 (by omega) (by omega) (by omega)
  have hne01 : p.getVert 1 ≠ p.getVert 2 := hne_tail 0 1 (by omega) (by omega) (by omega)
  have hne_end : p.getVert 0 ≠ p.getVert 2 := by
    have h0eq : p.getVert 0 = p.getVert p.length := by
      rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    rw [h0eq]
    have h1 : p.length - 1 + 1 = p.length := by omega
    rw [← h1]
    exact hne_tail (p.length - 1) 1 (by omega) (by omega) (by omega)
  rcases h01 with h0 | h1
  · rcases h12 with h1' | h2
    · exact absurd (h0.trans h1'.symm) (by
        have hadj := p.adj_getVert_succ (i := 0) (by omega)
        exact fun hEq ↦ (SimpleGraph.starGraph (0 : Fin 5)).loopless.irrefl _ (hEq ▸ hadj))
    · exact hne_end (h0.trans h2.symm)
  · rcases h23 with h2 | h3
    · exact hne01 (h1.trans h2.symm)
    · exact hne02 (h1.trans h3.symm)

private def starPos : Fin 5 → ℂ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => Complex.I
  | ⟨4, _⟩ => -Complex.I

private lemma starPos_injective : Function.Injective starPos := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [starPos, Complex.ext_iff] at h ⊢ <;> norm_num at h

private def segPath (z w : ℂ) : _root_.Path z w where
  toFun t := ((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma segPath_apply (z w : ℂ) (t : I) :
    segPath z w t = ((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * w := rfl

private lemma segPath_injective {z w : ℂ} (hzw : z ≠ w) : Function.Injective (segPath z w) := by
  intro t₁ t₂ hEq
  have h1 : ((t₁ : ℝ) : ℂ) * (w - z) = ((t₂ : ℝ) : ℂ) * (w - z) := by
    change ((1 - (t₁ : ℝ) : ℝ) : ℂ) * z + ((t₁ : ℝ) : ℂ) * w =
      ((1 - (t₂ : ℝ) : ℝ) : ℂ) * z + ((t₂ : ℝ) : ℂ) * w at hEq
    push_cast at hEq
    linear_combination hEq
  have hne : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
  have h2 : ((t₁ : ℝ) : ℂ) = ((t₂ : ℝ) : ℂ) := mul_right_cancel₀ hne h1
  exact Subtype.ext (Complex.ofReal_injective h2)

private lemma segPath_range_symm (z w : ℂ) :
    Set.range (segPath w z) = Set.range (segPath z w) := by
  ext c
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨unitInterval.symm t, ?_⟩
    simp only [segPath, Path.coe_mk_mk, unitInterval.coe_symm_eq]
    push_cast; ring
  · rintro ⟨t, rfl⟩
    refine ⟨unitInterval.symm t, ?_⟩
    simp only [segPath, Path.coe_mk_mk, unitInterval.coe_symm_eq]
    push_cast; ring

private lemma starPos_open_ray {k : Fin 5} (hk : k ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (t : ℂ) * starPos k ≠ 0 ∧ ∀ w : Fin 5, (t : ℂ) * starPos k ≠ starPos w := by
  have hk_ne : starPos k ≠ 0 := fun h ↦ hk (starPos_injective h)
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hk_ne, fun w hEq ↦ ?_⟩
  fin_cases k <;> fin_cases w <;>
    simp [starPos, Complex.ext_iff] at hk hEq <;> linarith

/-- The 5-vertex star graph `S₅` is topologically planar (`SimpleGraph.IsTopologicallyPlanar`). -/
theorem starGraph_fin5_isTopologicallyPlanar :
    (SimpleGraph.starGraph (0 : Fin 5)).IsTopologicallyPlanar := by
  let γ : ∀ ⦃u v : Fin 5⦄, (SimpleGraph.starGraph (0 : Fin 5)).Adj u v →
      _root_.Path (starPos u) (starPos v) := fun u v _ ↦ segPath (starPos u) (starPos v)
  have hD : (SimpleGraph.starGraph (0 : Fin 5)).IsPlanarDrawing starPos γ := by
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨starPos_injective, ?_, ?_, ?_, ?_⟩
    · intro u v h
      exact segPath_injective (fun hEq ↦ (SimpleGraph.starGraph (0 : Fin 5)).ne_of_adj h
        (starPos_injective hEq))
    · intro u v _; exact segPath_range_symm (starPos u) (starPos v)
    · intro u v h w hw
      obtain ⟨t, ⟨ht0, ht1⟩, hEq⟩ := hw
      have ht0' : (0 : ℝ) < (t : ℝ) := ht0
      have ht1' : (t : ℝ) < (1 : ℝ) := ht1
      rw [SimpleGraph.starGraph_adj] at h
      rcases h with ⟨huv, rfl | rfl⟩
      · have hval : γ h t = ((t : ℝ) : ℂ) * starPos v := by
          dsimp only [γ]; rw [segPath_apply]; simp [starPos]
        rw [hval] at hEq
        exact (starPos_open_ray huv.symm ht0' ht1').2 w hEq
      · have hval : γ h t = ((1 - (t : ℝ) : ℝ) : ℂ) * starPos u := by
          dsimp only [γ]; rw [segPath_apply]; simp [starPos]
        rw [hval] at hEq
        exact (starPos_open_ray huv (by linarith) (by linarith)).2 w hEq
    · intro u v u' v' h h' hne
      rw [Set.disjoint_left]
      rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩ ⟨t', ⟨ht0', ht1'⟩, hEq⟩
      have ht0r : (0 : ℝ) < (t : ℝ) := ht0
      have ht1r : (t : ℝ) < (1 : ℝ) := ht1
      have ht0r' : (0 : ℝ) < (t' : ℝ) := ht0'
      have ht1r' : (t' : ℝ) < (1 : ℝ) := ht1'
      have hray : ∀ {a b : Fin 5} (hab : (SimpleGraph.starGraph (0 : Fin 5)).Adj a b)
          (s : I), (0 : ℝ) < (s : ℝ) → (s : ℝ) < 1 →
          ∃ k : Fin 5, k ≠ 0 ∧ s(a, b) = s(0, k) ∧
            ∃ r : ℝ, 0 < r ∧ r < 1 ∧ γ hab s = (r : ℂ) * starPos k := by
        intro a b hab s hs0 hs1
        have hab' := SimpleGraph.starGraph_adj.mp hab
        rcases hab' with ⟨hne_ab, rfl | rfl⟩
        · exact ⟨b, hne_ab.symm, rfl, (s : ℝ), hs0, hs1,
            by dsimp only [γ]; rw [segPath_apply]; simp [starPos]⟩
        · exact ⟨a, hne_ab, Sym2.eq_swap, 1 - (s : ℝ), by linarith, by linarith,
            by dsimp only [γ]; rw [segPath_apply]; simp [starPos]⟩
      obtain ⟨k₁, hk₁, he₁, r₁, hr₁0, _, hz₁⟩ := hray h t ht0r ht1r
      obtain ⟨k₂, hk₂, he₂, r₂, hr₂0, _, hz₂⟩ := hray h' t' ht0r' ht1r'
      have hk_ne : k₁ ≠ k₂ := fun hEqk ↦ hne (he₁.trans (hEqk ▸ he₂.symm))
      have hEq' : (r₂ : ℂ) * starPos k₂ = (r₁ : ℂ) * starPos k₁ := by
        rw [← hz₂, ← hz₁]; exact hEq
      fin_cases k₁ <;> fin_cases k₂ <;>
        simp [starPos, Complex.ext_iff] at hk₁ hk₂ hk_ne hEq' <;> linarith
  exact hD.isTopologicallyPlanar

/-- The 5-vertex star graph `S₅` is Wagner-planar. -/
theorem starGraph_fin5_isWagnerPlanar :
    (SimpleGraph.starGraph (0 : Fin 5)).IsWagnerPlanar :=
  isWagnerPlanar_of_isTopologicallyPlanar starGraph_fin5_isTopologicallyPlanar

/-- Joint non-vacuity witness for `th:starNash`, `lem:mixedLB`, `th:planarsep`, `th:planarLB`,
`lemma:trees`, `th:treeLB`, `th:poaDeltaUB`, and `th:starthreshold` on `S₅`. -/
theorem starGraph_fin5_headline_witness :
    (∃ p : Fin 5 → Bool → ℝ, IsFractionalNash (SimpleGraph.starGraph (0 : Fin 5)) (1 / 2) 1 p) ∧
    ((1 : ℝ) / (140 * 2 + 1)) * (5 : ℝ) ^ ((1 : ℝ) / 3) ≤
      inoculationPoA (SimpleGraph.starGraph (0 : Fin 5)) 2 1 ∧
    ((1 : ℝ) / (2 * 2 + 1)) * Real.sqrt (5 : ℝ) ≤
      inoculationPoA (SimpleGraph.starGraph (0 : Fin 5)) 2 1 ∧
    inoculationPoA (SimpleGraph.starGraph (0 : Fin 5)) 2 1 ≤ Real.sqrt ((5 : ℝ) * (4 : ℝ)) ∧
    thresholdTwoPoA (SimpleGraph.starGraph (0 : Fin 5)) 2 1 ≤ 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact exists_isFractionalNash_starGraph (0 : Fin 5) (C := 1 / 2) (L := 1)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using inoculationPoA_ge_of_isTopologicallyPlanar starGraph_fin5_connected
      starGraph_fin5_isTopologicallyPlanar (C := 2) (L := 1) (by norm_num) (by norm_num)
  · simpa using inoculationPoA_ge_of_isTree starGraph_fin5_isTree
      (C := 2) (L := 1) (by norm_num) (by norm_num)
  · have hΔ : ∀ v : Fin 5, ((SimpleGraph.starGraph (0 : Fin 5)).neighborSet v).ncard ≤ 4 := by
      intro v
      have hsub : (SimpleGraph.starGraph (0 : Fin 5)).neighborSet v ⊆
          ((Finset.univ.erase v : Finset (Fin 5)) : Set (Fin 5)) := fun w hw ↦
        Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨((SimpleGraph.starGraph (0 : Fin 5)).ne_of_adj hw).symm, Finset.mem_univ w⟩)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin] at hle
      exact hle
    simpa using inoculationPoA_le_sqrt_mul_maxDegree starGraph_fin5_connected
      (by simp) hΔ (C := 2) (L := 1) (by norm_num) (by norm_num)
  · exact thresholdTwoPoA_starGraph_le (0 : Fin 5) (C := 2) (L := 1)
      (by norm_num) (by norm_num) (by simp)

end StarFin5Witness

section CompleteGraphFin4Witness

/-- `K₄` is vertex-transitive (`th:vertexTransitiveNash`). -/
theorem completeGraph_fin4_isVertexTransitive :
    IsVertexTransitive (⊤ : SimpleGraph (Fin 4)) := by
  rw [isVertexTransitive_iff]
  intro u v
  refine ⟨⟨Equiv.swap u v, ?_⟩, Equiv.swap_apply_left u v⟩
  intro a b
  simp [SimpleGraph.top_adj]

/-- `K₄` is a `1`-expander (`IsAlphaExpander`), witnessing `lemma:dismanteling` and
`lemma:PoA expanders`. -/
theorem completeGraph_fin4_isAlphaExpander :
    IsAlphaExpander (⊤ : SimpleGraph (Fin 4)) 1 := by
  rw [isAlphaExpander_iff]
  intro S hS
  rw [one_mul]
  by_cases hS0 : S = ∅
  · subst hS0; simp
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
    obtain ⟨u₀, hu₀⟩ := hSne
    have heq : (⊤ : SimpleGraph (Fin 4)).extNeighborhood S = Finset.univ \ S := by
      ext v
      simp only [SimpleGraph.mem_extNeighborhood_iff, SimpleGraph.top_adj, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.1
      · intro hv
        exact ⟨hv, u₀, hu₀, fun hEq ↦ hv (hEq ▸ hu₀)⟩
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    have hnat : S.card ≤ Fintype.card (Fin 4) - S.card := by omega
    exact_mod_cast hnat

/-- Joint non-vacuity witness for `th:vertexTransitiveNash`, `lemma:dismanteling`, and
`lemma:PoA expanders` on `K₄`. -/
theorem completeGraph_fin4_headline_witness :
    (∃ p : Fin 4 → Bool → ℝ, IsFractionalNash (⊤ : SimpleGraph (Fin 4)) (1 / 2) 1 p) ∧
    IsDismantlingResistant (⊤ : SimpleGraph (Fin 4)) (1 / 4) (1 / 8) ∧
    inoculationPoA (⊤ : SimpleGraph (Fin 4)) 2 1 ≤ max (1 / (1 / 4 : ℝ)) (1 / (1 / 8 : ℝ) ^ 2) := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := SimpleGraph.connected_top
  have hdr : IsDismantlingResistant (⊤ : SimpleGraph (Fin 4)) (1 / 4) (1 / 8) := by
    have h := isDismantlingResistant_of_isAlphaExpander (G := (⊤ : SimpleGraph (Fin 4)))
      (α := 1) (by norm_num) completeGraph_fin4_isAlphaExpander
    simpa [show min ((1 : ℝ) / 4) (1 / 4) = 1 / 4 by norm_num] using h
  refine ⟨?_, hdr, ?_⟩
  · exact exists_isFractionalNash_of_isVertexTransitive hconn completeGraph_fin4_isVertexTransitive
      (C := 1 / 2) (L := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact inoculationPoA_le_of_isDismantlingResistant (by norm_num) (by norm_num) hdr
      (C := 2) (L := 1) (by norm_num) (by norm_num)

end CompleteGraphFin4Witness

section FamilyAndRandomWitnesses

/-- Joint non-vacuity witness for `th:largerDeltaLB` (`Δ = 3, n = 10`), `th:poathresholdLB`
(`biCenterStarGraph 12`), and `th:randomPOA` (`ε = 1, C = 2, L = 1`). -/
theorem family_and_random_headline_witness :
    (∃ G : SimpleGraph (Fin 10),
      G.Connected ∧
      (∀ v : Fin 10, (G.neighborSet v).ncard ≤ 3) ∧
      (∃ v : Fin 10, (G.neighborSet v).ncard = 3) ∧
      ((1 : ℝ) / (2 * 2 + 7 * 1)) * Real.sqrt ((10 : ℝ) * (3 : ℝ)) ≤ inoculationPoA G 2 1) ∧
    ((2 : ℝ) ≤ thresholdTwoPoA (biCenterStarGraph 12) 2 1) ∧
    (∃ M : ℝ, 0 < M ∧
      Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n)
          ⟨min 1 ((2 : ℝ) / (n : ℝ)),
            ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩).real
          {G | inoculationPoA G 2 1 ≤ M})
        atTop (𝓝 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact exists_graph_inoculationPoA_ge_sqrt_mul_maxDegree (Δ := 3) (n := 10)
      (by decide) (by decide) (C := 2) (L := 1) (by norm_num) (by norm_num)
  · have h := thresholdTwoPoA_biCenterStarGraph_ge (n := 12) (by decide) (C := 2) (L := 1)
      (by norm_num) (by norm_num)
    have heq : (1 : ℝ) * (12 : ℝ) / (2 * ((2 : ℝ) + (1 : ℝ))) = 2 := by norm_num
    linarith
  · obtain ⟨M, hM, hprob⟩ := tendsto_binomialRandom_inoculationPoA_le (ε := 1) (by norm_num)
    refine ⟨M, hM, hprob (fun n ↦ ⟨min 1 ((2 : ℝ) / (n : ℝ)),
      ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩) ?_ (by norm_num) (by norm_num)⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle1 : (2 : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    change (1 + 1) / (n : ℝ) ≤ min 1 ((2 : ℝ) / (n : ℝ))
    rw [min_eq_right hle1]
    norm_num

end FamilyAndRandomWitnesses

section DeltaOneWitness

/-- Concrete non-degenerate witness (`⊥` on `Fin 4`, `C = 2, L = 1`) instantiating both `Δ = 1`
counterexample theorems `not_connected_of_maxDegree_le_one` and
`inoculationPoA_le_two_of_maxDegree_le_one`. -/
theorem delta_one_counterexample_witness :
    ¬ (⊥ : SimpleGraph (Fin 4)).Connected ∧
    inoculationPoA (⊥ : SimpleGraph (Fin 4)) 2 1 ≤ 2 := by
  have hΔ : ∀ v : Fin 4, ((⊥ : SimpleGraph (Fin 4)).neighborSet v).ncard ≤ 1 := by
    intro v
    have hemp : (⊥ : SimpleGraph (Fin 4)).neighborSet v = ∅ := by
      ext w; simp
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le 1
  exact ⟨not_connected_of_maxDegree_le_one (by simp) hΔ,
    inoculationPoA_le_two_of_maxDegree_le_one hΔ (by norm_num) (by norm_num)⟩

end DeltaOneWitness

end Papers.arxiv_2304_12303
