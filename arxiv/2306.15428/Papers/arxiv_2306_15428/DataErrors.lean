module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Damaris Zurell, Karoline
   Wiesner, "Evaluating The Impact Of Species Specialisation On Ecological Network Robustness
   Using Analytic Methods", arXiv:2306.15428 (v2), https://arxiv.org/abs/2306.15428. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15428.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# False Positives and Negatives in Ecological Network Data

Analytic prediction of the effect of random edge additions (false positives) and random edge
removals (false negatives) on secondary species degree distributions and ecological network
robustness, following Section 6 of C. Jones, D. Zurell, and K. Wiesner, *Evaluating The Impact Of
Species Specialisation On Ecological Network Robustness Using Analytic Methods*,
`arXiv:2306.15428v2`.

## Main declarations

- `missingEdges`, `addEdgesGraph`, `probDegAdd`, `degDistAddRec`: random false-positive edge
  addition model, exact empirical probability `probDegAdd`, and the recursive degree-distribution
  formula `degDistAddRec`.
- `sum_degDistAddRec_eq_one`, `probDegAdd_eq_degDistAddRec`: conservation of total probability under
  `degDistAddRec` and exact equality between `probDegAdd` and `degDistAddRec`.
- `remEdgesGraph`, `probDegRem`, `degDistRemRec`: random false-negative edge removal model, exact
  empirical probability `probDegRem`, and the recursive degree-distribution formula `degDistRemRec`.
- `sum_degDistRemRec_eq_one`, `probDegRem_eq_degDistRemRec`: conservation of total probability under
  `degDistRemRec` and exact equality between `probDegRem` and `degDistRemRec`.
- `robustnessMean_addEdgesGraph_ge`, `robustnessPaper_addEdgesGraph_ge`,
  `robustnessMean_remEdgesGraph_le`, `robustnessPaper_remEdgesGraph_le`: monotonicity of full-loss
  robustness under edge addition and edge removal.
- `robustnessMean_completeGraph`, `robustnessPaper_completeGraph`,
  `robustnessMean_emptyGraph`, `robustnessPaper_emptyGraph`,
  `robustnessMean_addEdgesGraph_missingEdges`, `robustnessPaper_addEdgesGraph_missingEdges`,
  `robustnessMean_remEdgesGraph_edgeFinset`, `robustnessPaper_remEdgesGraph_edgeFinset`:
  saturation limits when all missing edges are added or all present edges are removed.

## Source correspondence

From `main.tex` (`arXiv:2306.15428v2`), Section 6 (lines 294-337):

- Lines 298-305: `missingEdges`, `addEdgesGraph`, `probDegAdd`, `degDistAddRec`,
  `card_missingEdges_sdiff`, `sum_degDistAddRec_eq_one`, `probDegAdd_eq_degDistAddRec`.
- Lines 307-311: `remEdgesGraph`, `probDegRem`, `degDistRemRec`, `sum_degDistRemRec_eq_one`,
  `probDegRem_eq_degDistRemRec`.
- Line 330: monotonicity and saturation limits (`addEdgesGraph_missingEdges`,
  `remEdgesGraph_edgeFinset`, `robustnessMean_completeGraph`, `robustnessPaper_completeGraph`,
  `robustnessMean_emptyGraph`, `robustnessPaper_emptyGraph`).

## Formalization Notes

None in Section 6; all recursive formulas, conservation laws, and saturation limits hold under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_15428

open Finset

section GraphCongruence

variable {α β : Type*}

/-- Bipartite graphs with identical adjacency relations have identical bottom neighbor finsets. -/
theorem botNeighborFinset_congr_adj [Fintype α] {G₁ G₂ : BipartiteGraph α β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : ∀ a b, G₁.Adj a b ↔ G₂.Adj a b) (b : β) :
    botNeighborFinset G₁ b = botNeighborFinset G₂ b := by
  ext a
  simp [mem_botNeighborFinset, h a b]

/-- Bipartite graphs with identical adjacency relations have identical secondary degrees. -/
theorem secDeg_congr_adj [Fintype α] {G₁ G₂ : BipartiteGraph α β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : ∀ a b, G₁.Adj a b ↔ G₂.Adj a b) (b : β) :
    secDeg G₁ b = secDeg G₂ b := by
  rw [secDeg_def, secDeg_def, botNeighborFinset_congr_adj h b]

/-- Secondary extinction probabilities depend only on the adjacency relation and threshold map. -/
theorem extinctProb_congr_adj [Fintype α] [DecidableEq α] {G₁ G₂ : BipartiteGraph α β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : ∀ a b, G₁.Adj a b ↔ G₂.Adj a b)
    {thresh₁ thresh₂ : β → ℕ} (ht : ∀ b, thresh₁ b = thresh₂ b) (φ : ℕ) (b : β) :
    extinctProb G₁ thresh₁ φ b = extinctProb G₂ thresh₂ φ b := by
  rw [extinctProb_def, extinctProb_def]
  have hsub : extinctSubsets G₁ thresh₁ φ b = extinctSubsets G₂ thresh₂ φ b := by
    ext S
    simp only [mem_extinctSubsets, isExtinctUnder_iff, lostNeighbors_def]
    rw [ht b, botNeighborFinset_congr_adj h b]
  rw [hsub]

/-- Average survival probabilities depend only on the adjacency relation and threshold map. -/
theorem avgSurviveProb_congr_adj [Fintype α] [Fintype β] [DecidableEq α]
    {G₁ G₂ : BipartiteGraph α β} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : ∀ a b, G₁.Adj a b ↔ G₂.Adj a b) {thresh₁ thresh₂ : β → ℕ}
    (ht : ∀ b, thresh₁ b = thresh₂ b) (φ : ℕ) :
    avgSurviveProb G₁ thresh₁ φ = avgSurviveProb G₂ thresh₂ φ := by
  rw [avgSurviveProb_def, avgSurviveProb_def]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ congr_arg (1 - ·) (extinctProb_congr_adj h ht φ b)

/-- Mean robustness depends only on the adjacency relation and threshold map. -/
theorem robustnessMean_congr_adj [Fintype α] [Fintype β] [DecidableEq α]
    {G₁ G₂ : BipartiteGraph α β} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : ∀ a b, G₁.Adj a b ↔ G₂.Adj a b) {thresh₁ thresh₂ : β → ℕ}
    (ht : ∀ b, thresh₁ b = thresh₂ b) :
    robustnessMean G₁ thresh₁ = robustnessMean G₂ thresh₂ := by
  rw [robustnessMean_def, robustnessMean_def, robustnessMeanOfCurve_def, robustnessMeanOfCurve_def,
    Finset.sum_congr rfl fun φ _ ↦ avgSurviveProb_congr_adj h ht φ]

/-- Paper robustness depends only on the adjacency relation and threshold map. -/
theorem robustnessPaper_congr_adj [Fintype α] [Fintype β] [DecidableEq α]
    {G₁ G₂ : BipartiteGraph α β} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : ∀ a b, G₁.Adj a b ↔ G₂.Adj a b) {thresh₁ thresh₂ : β → ℕ}
    (ht : ∀ b, thresh₁ b = thresh₂ b) :
    robustnessPaper G₁ thresh₁ = robustnessPaper G₂ thresh₂ := by
  rw [robustnessPaper_def, robustnessPaper_def, robustnessPaperOfCurve_def,
    robustnessPaperOfCurve_def, Finset.sum_congr rfl fun φ _ ↦ avgSurviveProb_congr_adj h ht φ]

end GraphCongruence

section DoubleCountingHelper

/-- Double counting over `(t + 1)`-subsets `A'` with a distinguished element `e ∈ A'` versus
`t`-subsets `A` together with an element `e ∈ U \ A`. -/
private lemma sum_powersetCard_succ_erase_eq {γ : Type*} [DecidableEq γ]
    (U : Finset γ) (t : ℕ) (g : Finset γ → ℕ) :
    (t + 1) * ∑ A' ∈ U.powersetCard (t + 1), g A' =
      ∑ A ∈ U.powersetCard t, ∑ e ∈ U \ A, g (insert e A) := by
  have hL : (t + 1) * ∑ A' ∈ U.powersetCard (t + 1), g A' =
      ∑ x ∈ (U.powersetCard (t + 1)).sigma (fun A' ↦ A'), g x.1 := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A' hA' ↦ ?_
    simp only [Finset.sum_const, smul_eq_mul, (Finset.mem_powersetCard.mp hA').2]
  have hR : ∑ A ∈ U.powersetCard t, ∑ e ∈ U \ A, g (insert e A) =
      ∑ y ∈ (U.powersetCard t).sigma (fun A ↦ U \ A), g (insert y.2 y.1) := by
    rw [Finset.sum_sigma]
  rw [hL, hR]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨A', e⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
    rcases hx with ⟨⟨hsub, hcard⟩, he⟩
    refine ⟨⟨Finset.Subset.trans (Finset.erase_subset e A') hsub, ?_⟩,
      Finset.mem_sdiff.mpr ⟨hsub he, Finset.notMem_erase e A'⟩⟩
    rw [Finset.card_erase_of_mem he, hcard]
    omega
  · rintro ⟨A'₁, e₁⟩ hx₁ ⟨A'₂, e₂⟩ hx₂ hEq
    simp only [Finset.mem_sigma] at hx₁ hx₂
    have he : e₁ = e₂ := by simpa using congr_arg Sigma.snd hEq
    subst he
    have hA : A'₁.erase e₁ = A'₂.erase e₁ := by simpa using congr_arg Sigma.fst hEq
    have hA' : A'₁ = A'₂ := by
      rw [← Finset.insert_erase hx₁.2, ← Finset.insert_erase hx₂.2, hA]
    cases hA'; rfl
  · rintro ⟨A, e⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hy
    rcases hy with ⟨⟨hsub, hcard⟩, heU, heA⟩
    refine ⟨⟨insert e A, e⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      exact ⟨Finset.insert_subset heU hsub, by rw [Finset.card_insert_of_notMem heA, hcard]⟩
    · simp [Finset.erase_insert heA]
  · rintro ⟨A', e⟩ hx
    simp only [Finset.mem_sigma] at hx
    rw [Finset.insert_erase hx.2]

end DoubleCountingHelper

section EdgeAddition

variable {α β : Type*}

/-- The finite set of non-edges `(a, b) ∈ α × β` absent from bipartite graph `G`. -/
def missingEdges [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] : Finset (α × β) :=
  Finset.univ \ edgeFinset G

/-- Definition unfolding lemma for `missingEdges`. -/
lemma missingEdges_def [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    missingEdges G = Finset.univ \ edgeFinset G := by
  unfold missingEdges; rfl

/-- Membership characterization for `missingEdges`. -/
@[simp, grind =] lemma mem_missingEdges [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (p : α × β) :
    p ∈ missingEdges G ↔ ¬ G.Adj p.1 p.2 := by
  unfold missingEdges; simp

/-- The number of missing edges equals `N_p * N_s - totalEdges G`. -/
theorem card_missingEdges [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    (missingEdges G).card = Fintype.card α * Fintype.card β - totalEdges G := by
  rw [missingEdges_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_prod, totalEdges_def]

/-- After adding `t` missing edges `A ⊆ missingEdges G`, the remaining number of candidate
edges that can still be added is `N_p * N_s - (totalEdges G + t)`. -/
theorem card_missingEdges_sdiff [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {A : Finset (α × β)} {t : ℕ}
    (hA : A ∈ (missingEdges G).powersetCard t) :
    (missingEdges G \ A).card = Fintype.card α * Fintype.card β - (totalEdges G + t) := by
  rcases Finset.mem_powersetCard.mp hA with ⟨hsub, hcard⟩
  rw [Finset.card_sdiff_of_subset hsub, card_missingEdges, hcard, Nat.sub_sub]

/-- The bipartite graph obtained from `G` by adding the edge set `A ⊆ α × β`. -/
def addEdgesGraph (G : BipartiteGraph α β) (A : Finset (α × β)) : BipartiteGraph α β :=
  BipartiteGraph.ofAdj fun a b ↦ G.Adj a b ∨ (a, b) ∈ A

/-- Adjacency characterization for `addEdgesGraph`. -/
@[simp, grind =] theorem addEdgesGraph_adj (G : BipartiteGraph α β) (A : Finset (α × β))
    (a : α) (b : β) :
    (addEdgesGraph G A).Adj a b ↔ G.Adj a b ∨ (a, b) ∈ A := by
  unfold addEdgesGraph; exact BipartiteGraph.ofAdj_adj _ a b

/-- Decidable adjacency on `addEdgesGraph G A`. -/
instance instDecidableRelAddEdgesGraph [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (A : Finset (α × β)) :
    DecidableRel (addEdgesGraph G A).Adj :=
  fun a b ↦ decidable_of_iff (G.Adj a b ∨ (a, b) ∈ A) (addEdgesGraph_adj G A a b).symm

/-- Adding the empty edge set leaves `G` unchanged. -/
theorem addEdgesGraph_empty (G : BipartiteGraph α β) : addEdgesGraph G ∅ = G :=
  BipartiteGraph.ext_adj fun _ _ ↦ by simp

/-- Adding all missing edges produces the complete bipartite graph on `α` and `β`. -/
theorem addEdgesGraph_missingEdges [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    addEdgesGraph G (missingEdges G) = BipartiteGraph.completeGraph α β :=
  BipartiteGraph.ext_adj fun a b ↦ by simp [em (G.Adj a b)]

/-- Exact probability that a uniformly random secondary species has degree `k` after adding
a uniformly random `t`-element subset `A ⊆ missingEdges G` of false-positive edges. -/
noncomputable def probDegAdd [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (t k : ℕ) : ℝ :=
  (((missingEdges G).powersetCard t ×ˢ (Finset.univ : Finset β)).filter
    fun p ↦ secDeg (addEdgesGraph G p.1) p.2 = k).card /
    (((Fintype.card α * Fintype.card β - totalEdges G).choose t * Fintype.card β) : ℝ)

/-- Definition unfolding lemma for `probDegAdd`. -/
lemma probDegAdd_def [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (t k : ℕ) :
    probDegAdd G t k =
      (((missingEdges G).powersetCard t ×ˢ (Finset.univ : Finset β)).filter
        fun p ↦ secDeg (addEdgesGraph G p.1) p.2 = k).card /
        (((Fintype.card α * Fintype.card β - totalEdges G).choose t * Fintype.card β) : ℝ) := by
  unfold probDegAdd; rfl

/-- `probDegAdd` is always nonnegative. -/
lemma probDegAdd_nonneg [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (t k : ℕ) : 0 ≤ probDegAdd G t k := by
  rw [probDegAdd_def]; positivity

/-- `probDegAdd` never exceeds `1`. -/
lemma probDegAdd_le_one [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (t k : ℕ) : probDegAdd G t k ≤ 1 := by
  rw [probDegAdd_def]
  have hcard :
      (((missingEdges G).powersetCard t ×ˢ (Finset.univ : Finset β)).filter
        fun p ↦ secDeg (addEdgesGraph G p.1) p.2 = k).card ≤
      (Fintype.card α * Fintype.card β - totalEdges G).choose t * Fintype.card β :=
    (Finset.card_filter_le _ _).trans_eq (by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, card_missingEdges])
  exact div_le_one_of_le₀ (by exact_mod_cast hcard) (by positivity)

/-- With `t = 0` added edges, `probDegAdd G 0 k` reduces to `degDist G k`. -/
theorem probDegAdd_zero [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (k : ℕ) :
    probDegAdd G 0 k = degDist G k := by
  classical
  rw [probDegAdd_def, degDist_def]
  simp only [Finset.powersetCard_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hadj : ∀ a b, (addEdgesGraph G ∅).Adj a b ↔ G.Adj a b := fun _ _ ↦ by simp
  have hfilt :
      ((({∅} : Finset (Finset (α × β))) ×ˢ (Finset.univ : Finset β)).filter
        fun p ↦ secDeg (addEdgesGraph G p.1) p.2 = k).card =
      (Finset.univ.filter fun b : β ↦ secDeg G b = k).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨A, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        true_and, and_true] at hp ⊢
      rcases hp with ⟨rfl, hdeg⟩
      rwa [← secDeg_congr_adj hadj b]
    · rintro ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ hb
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h₁ h₂
      exact Prod.ext (h₁.1.1.trans h₂.1.1.symm) hb
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(∅, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        and_true, true_and]
      rwa [secDeg_congr_adj hadj b]
  rw [hfilt]

/-- `probDegAdd` vanishes for degrees `k > Fintype.card α`. -/
theorem probDegAdd_eq_zero_of_gt [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (t : ℕ) {k : ℕ}
    (hk : Fintype.card α < k) : probDegAdd G t k = 0 := by
  rw [probDegAdd_def]
  have hempty :
      ((missingEdges G).powersetCard t ×ˢ (Finset.univ : Finset β)).filter
        (fun p ↦ secDeg (addEdgesGraph G p.1) p.2 = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hdeg
    have hle := secDeg_le_card (addEdgesGraph G p.1) p.2
    omega
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Recursive secondary degree distribution `p(k)_t` after `t` random false-positive edge
additions, starting from initial degree distribution `p₀`, with `N_p` primary species,
`N_s` secondary species, and `E` initial edges. -/
noncomputable def degDistAddRec (p₀ : ℕ → ℝ) (N_p N_s E : ℕ) : ℕ → ℕ → ℝ
  | 0 => p₀
  | t + 1 => fun k ↦
      let p := degDistAddRec p₀ N_p N_s E t
      let d : ℝ := ((N_p * N_s - (E + t) : ℕ) : ℝ)
      p k - p k * (((N_p : ℝ) - (k : ℝ)) / d) +
        if k = 0 then 0 else p (k - 1) * (((N_p : ℝ) - ((k - 1 : ℕ) : ℝ)) / d)

/-- Unapplied base-case unfolding lemma for `degDistAddRec`. -/
lemma degDistAddRec_zero_def (p₀ : ℕ → ℝ) (N_p N_s E : ℕ) :
    degDistAddRec p₀ N_p N_s E 0 = p₀ := by unfold degDistAddRec; rfl

/-- Base-case evaluation lemma for `degDistAddRec`. -/
@[simp] theorem degDistAddRec_zero (p₀ : ℕ → ℝ) (N_p N_s E k : ℕ) :
    degDistAddRec p₀ N_p N_s E 0 k = p₀ k := by unfold degDistAddRec; rfl

/-- Unapplied recursive-step unfolding lemma for `degDistAddRec`. -/
lemma degDistAddRec_succ_def (p₀ : ℕ → ℝ) (N_p N_s E t : ℕ) :
    degDistAddRec p₀ N_p N_s E (t + 1) = fun k ↦
      let p := degDistAddRec p₀ N_p N_s E t
      let d : ℝ := ((N_p * N_s - (E + t) : ℕ) : ℝ)
      p k - p k * (((N_p : ℝ) - (k : ℝ)) / d) +
        if k = 0 then 0 else p (k - 1) * (((N_p : ℝ) - ((k - 1 : ℕ) : ℝ)) / d) := by
  conv_lhs => unfold degDistAddRec

/-- Recursive-step evaluation lemma for `degDistAddRec`. -/
theorem degDistAddRec_succ_apply (p₀ : ℕ → ℝ) (N_p N_s E t k : ℕ) :
    degDistAddRec p₀ N_p N_s E (t + 1) k =
      degDistAddRec p₀ N_p N_s E t k -
        degDistAddRec p₀ N_p N_s E t k *
          (((N_p : ℝ) - (k : ℝ)) / ((N_p * N_s - (E + t) : ℕ) : ℝ)) +
        if k = 0 then 0 else
          degDistAddRec p₀ N_p N_s E t (k - 1) *
            (((N_p : ℝ) - ((k - 1 : ℕ) : ℝ)) / ((N_p * N_s - (E + t) : ℕ) : ℝ)) := by
  conv_lhs => unfold degDistAddRec

/-- The recursive false-positive degree distribution preserves total probability `1` over
`0 ≤ k ≤ N_p` whenever `E + t ≤ N_p * N_s`. -/
theorem sum_degDistAddRec_eq_one (p₀ : ℕ → ℝ) (N_p N_s E : ℕ)
    (hp₀ : ∑ k ∈ Finset.range (N_p + 1), p₀ k = 1) :
    ∀ t, E + t ≤ N_p * N_s →
      ∑ k ∈ Finset.range (N_p + 1), degDistAddRec p₀ N_p N_s E t k = 1 := by
  intro t ht
  induction t with
  | zero => simpa using hp₀
  | succ t ih =>
    have hih := ih (by omega)
    let d : ℝ := ((N_p * N_s - (E + t) : ℕ) : ℝ)
    let g : ℕ → ℝ := fun k ↦
      degDistAddRec p₀ N_p N_s E t k * (((N_p : ℝ) - (k : ℝ)) / d)
    have hsplit :
        ∑ k ∈ Finset.range (N_p + 1), degDistAddRec p₀ N_p N_s E (t + 1) k =
          (∑ k ∈ Finset.range (N_p + 1), degDistAddRec p₀ N_p N_s E t k) -
            (∑ k ∈ Finset.range (N_p + 1), g k) +
            ∑ k ∈ Finset.range (N_p + 1), if k = 0 then 0 else g (k - 1) := by
      simp only [degDistAddRec_succ_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rfl
    have hshift :
        ∑ k ∈ Finset.range (N_p + 1), (if k = 0 then (0 : ℝ) else g (k - 1)) =
          ∑ k ∈ Finset.range (N_p + 1), g k := by
      cases N_p with
      | zero => simp [g]
      | succ n =>
        rw [Finset.sum_range_succ' (fun k ↦ if k = 0 then (0 : ℝ) else g (k - 1)) (n + 1)]
        simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        rw [Finset.sum_range_succ g (n + 1), show g (n + 1) = 0 by simp [g], add_zero]
    rw [hsplit, hshift, hih]
    ring

private lemma card_missingEdges_snd_eq [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (A : Finset (α × β)) (b : β) :
    ((missingEdges G \ A).filter fun e ↦ e.2 = b).card =
      Fintype.card α - secDeg (addEdgesGraph G A) b := by
  have hbij :
      ((missingEdges G \ A).filter fun e ↦ e.2 = b).card =
        (Finset.univ \ botNeighborFinset (addEdgesGraph G A) b).card := by
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · rintro ⟨a, b'⟩ he
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_missingEdges, Finset.mem_univ,
        mem_botNeighborFinset, addEdgesGraph_adj, not_or, true_and] at he ⊢
      rcases he with ⟨⟨hnG, hnA⟩, rfl⟩; exact ⟨hnG, hnA⟩
    · rintro ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ ha
      simp only [Finset.mem_filter] at h₁ h₂
      exact Prod.ext ha (h₁.2.trans h₂.2.symm)
    · intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, mem_botNeighborFinset, addEdgesGraph_adj,
        not_or, true_and] at ha
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_missingEdges, and_true]
      exact ha
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, secDeg_def]

private lemma secDeg_addEdgesGraph_insert [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {A : Finset (α × β)}
    {e : α × β} (he : e ∈ missingEdges G \ A) (b : β) :
    secDeg (addEdgesGraph G (insert e A)) b =
      if e.2 = b then secDeg (addEdgesGraph G A) b + 1 else secDeg (addEdgesGraph G A) b := by
  rcases e with ⟨a', b'⟩
  simp only [Finset.mem_sdiff, mem_missingEdges] at he
  split_ifs with hb
  · subst hb
    have hnot : a' ∉ botNeighborFinset (addEdgesGraph G A) b' := by
      simp [mem_botNeighborFinset, addEdgesGraph_adj, he.1, he.2]
    have hins :
        botNeighborFinset (addEdgesGraph G (insert (a', b') A)) b' =
          insert a' (botNeighborFinset (addEdgesGraph G A) b') := by
      ext a
      simp only [mem_botNeighborFinset, addEdgesGraph_adj, Finset.mem_insert, Prod.mk.injEq,
        and_true]
      tauto
    rw [secDeg_def, secDeg_def, hins, Finset.card_insert_of_notMem hnot]
  · have heq :
        botNeighborFinset (addEdgesGraph G (insert (a', b') A)) b =
          botNeighborFinset (addEdgesGraph G A) b := by
      ext a
      simp only [mem_botNeighborFinset, addEdgesGraph_adj, Finset.mem_insert, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨⟨_, hb'⟩ | hA⟩)
        · exact Or.inl h
        · exact absurd hb' (Ne.symm hb)
        · exact Or.inr hA
      · rintro (h | hA)
        · exact Or.inl h
        · exact Or.inr (Or.inr hA)
    rw [secDeg_def, secDeg_def, heq]

private lemma probDegAdd_succ_rec [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β]
    {t : ℕ} (ht : totalEdges G + (t + 1) ≤ Fintype.card α * Fintype.card β) (k : ℕ) :
    probDegAdd G (t + 1) k =
      probDegAdd G t k -
        probDegAdd G t k *
          (((Fintype.card α : ℝ) - (k : ℝ)) /
            ((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ)) +
        if k = 0 then 0 else
          probDegAdd G t (k - 1) *
            (((Fintype.card α : ℝ) - ((k - 1 : ℕ) : ℝ)) /
              ((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ)) := by
  classical
  let M := missingEdges G
  let C : ℕ → ℕ → ℕ := fun s m ↦
    ((M.powersetCard s ×ˢ (Finset.univ : Finset β)).filter
      fun p ↦ secDeg (addEdgesGraph G p.1) p.2 = m).card
  have hstep :
      (t + 1) * C (t + 1) k =
        ∑ A ∈ M.powersetCard t, ∑ b : β,
          ((if secDeg (addEdgesGraph G A) b = k then
              (Fintype.card α * Fintype.card β - (totalEdges G + t)) -
                (Fintype.card α - k) else 0) +
           (if k = 0 then 0 else
              if secDeg (addEdgesGraph G A) b = k - 1 then
                Fintype.card α - (k - 1) else 0)) := by
    have hL : C (t + 1) k =
        ∑ A' ∈ M.powersetCard (t + 1),
          (Finset.univ.filter fun b : β ↦ secDeg (addEdgesGraph G A') b = k).card := by
      dsimp [C]; rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    rw [hL, sum_powersetCard_succ_erase_eq]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAs := card_missingEdges_sdiff G hA
    rw [show ∑ e ∈ M \ A, (Finset.univ.filter fun b : β ↦
        secDeg (addEdgesGraph G (insert e A)) b = k).card =
      ∑ b : β, ∑ e ∈ M \ A, if secDeg (addEdgesGraph G (insert e A)) b = k then 1 else 0 from by
      simp only [Finset.card_filter]; exact Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (M \ A) (fun e ↦ e.2 = b)]
    have hm1 :
        ∑ e ∈ (M \ A).filter (fun e ↦ e.2 = b),
            (if secDeg (addEdgesGraph G (insert e A)) b = k then 1 else 0) =
          if k = 0 then 0 else
            if secDeg (addEdgesGraph G A) b = k - 1 then Fintype.card α - (k - 1) else 0 := by
      have hcongr :
          ∑ e ∈ (M \ A).filter (fun e ↦ e.2 = b),
              (if secDeg (addEdgesGraph G (insert e A)) b = k then 1 else 0) =
            ∑ _e ∈ (M \ A).filter (fun e ↦ e.2 = b),
              (if secDeg (addEdgesGraph G A) b + 1 = k then 1 else 0) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hes := Finset.mem_filter.mp he
          rw [secDeg_addEdgesGraph_insert G hes.1 b]; simp [hes.2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero,
        card_missingEdges_snd_eq G A b]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte, show secDeg (addEdgesGraph G A) b + 1 = k ↔
          secDeg (addEdgesGraph G A) b = k - 1 by omega]
        split_ifs with hm <;> [rw [hm]; rfl]
    have hm2 :
        ∑ e ∈ (M \ A).filter (fun e ↦ ¬ e.2 = b),
            (if secDeg (addEdgesGraph G (insert e A)) b = k then 1 else 0) =
          if secDeg (addEdgesGraph G A) b = k then
            (Fintype.card α * Fintype.card β - (totalEdges G + t)) -
              (Fintype.card α - k) else 0 := by
      have hcongr :
          ∑ e ∈ (M \ A).filter (fun e ↦ ¬ e.2 = b),
              (if secDeg (addEdgesGraph G (insert e A)) b = k then 1 else 0) =
            ∑ _e ∈ (M \ A).filter (fun e ↦ ¬ e.2 = b),
              (if secDeg (addEdgesGraph G A) b = k then 1 else 0) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hes := Finset.mem_filter.mp he
          rw [secDeg_addEdgesGraph_insert G hes.1 b]; simp [hes.2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hcard2 :
          ((M \ A).filter (fun e ↦ ¬ e.2 = b)).card =
            (Fintype.card α * Fintype.card β - (totalEdges G + t)) -
              (Fintype.card α - secDeg (addEdgesGraph G A) b) := by
        have hsumc := Finset.card_filter_add_card_filter_not (s := M \ A) (fun e ↦ e.2 = b)
        rw [card_missingEdges_snd_eq G A b, hAs] at hsumc; omega
      rw [hcard2]
      split_ifs with hm <;> [rw [hm]; rfl]
    rw [hm1, hm2, add_comm]
  have hle_filter : ∀ A ∈ M.powersetCard t, ∀ b : β,
      Fintype.card α - secDeg (addEdgesGraph G A) b ≤
        Fintype.card α * Fintype.card β - (totalEdges G + t) := fun A hA b ↦
    (card_missingEdges_snd_eq G A b).symm ▸
      (Finset.card_filter_le _ _).trans_eq (card_missingEdges_sdiff G hA)
  have hcast :
      ((t + 1 : ℕ) : ℝ) * (C (t + 1) k : ℝ) =
        (C t k : ℝ) *
          (((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ) -
            ((Fintype.card α : ℝ) - (k : ℝ))) +
          if k = 0 then 0 else
            (C t (k - 1) : ℝ) * ((Fintype.card α : ℝ) - ((k - 1 : ℕ) : ℝ)) := by
    have hstepR :
        ((t + 1 : ℕ) : ℝ) * (C (t + 1) k : ℝ) =
          ∑ A ∈ M.powersetCard t, ∑ b : β,
            (((if secDeg (addEdgesGraph G A) b = k then
                (((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ) -
                  ((Fintype.card α : ℝ) - (k : ℝ))) else 0) : ℝ) +
             (if k = 0 then 0 else
                if secDeg (addEdgesGraph G A) b = k - 1 then
                  ((Fintype.card α : ℝ) - ((k - 1 : ℕ) : ℝ)) else 0)) := by
      rw [← Nat.cast_mul, hstep, Nat.cast_sum]
      refine Finset.sum_congr rfl fun A hA ↦ by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Nat.cast_add]; congr 1
        · split_ifs with hm
          · have h1 : ((Fintype.card α * Fintype.card β - (totalEdges G + t) -
                (Fintype.card α - k) : ℕ) : ℝ) =
                ((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ) -
                  ((Fintype.card α - k : ℕ) : ℝ) :=
              Nat.cast_sub (hm ▸ hle_filter A hA b)
            have h2 : ((Fintype.card α - k : ℕ) : ℝ) = (Fintype.card α : ℝ) - (k : ℝ) :=
              Nat.cast_sub (hm ▸ secDeg_le_card (addEdgesGraph G A) b)
            rw [h1, h2]
          · simp
        · split_ifs with hk0 hm
          · simp
          · rw [Nat.cast_sub (hm ▸ secDeg_le_card (addEdgesGraph G A) b)]
          · simp
    rw [hstepR]
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · split_ifs with hk0
      · simp
      · rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hE := totalEdges_le_mul G
  have hchoose_eq :
      (Fintype.card α * Fintype.card β - totalEdges G).choose (t + 1) * (t + 1) =
        (Fintype.card α * Fintype.card β - totalEdges G).choose t *
          (Fintype.card α * Fintype.card β - (totalEdges G + t)) := by
    have h := Nat.choose_succ_right_eq (Fintype.card α * Fintype.card β - totalEdges G) t
    rwa [show Fintype.card α * Fintype.card β - totalEdges G - t =
      Fintype.card α * Fintype.card β - (totalEdges G + t) by omega] at h
  have hchoose_ne :
      ((Fintype.card α * Fintype.card β - totalEdges G).choose t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hrem_ne : ((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hNs_ne : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht1_ne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hchoose1_ne :
      ((Fintype.card α * Fintype.card β - totalEdges G).choose (t + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hchooseR :
      ((Fintype.card α * Fintype.card β - totalEdges G).choose (t + 1) : ℝ) *
          ((t + 1 : ℕ) : ℝ) =
        ((Fintype.card α * Fintype.card β - totalEdges G).choose t : ℝ) *
          ((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ) := by
    exact_mod_cast hchoose_eq
  rw [probDegAdd_def, probDegAdd_def, probDegAdd_def]
  change (C (t + 1) k : ℝ) /
      (((Fintype.card α * Fintype.card β - totalEdges G).choose (t + 1) * Fintype.card β) : ℝ) =
    (C t k : ℝ) /
      (((Fintype.card α * Fintype.card β - totalEdges G).choose t * Fintype.card β) : ℝ) -
      (C t k : ℝ) /
        (((Fintype.card α * Fintype.card β - totalEdges G).choose t * Fintype.card β) : ℝ) *
        (((Fintype.card α : ℝ) - (k : ℝ)) /
          ((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ)) +
      if k = 0 then 0 else
        (C t (k - 1) : ℝ) /
          (((Fintype.card α * Fintype.card β - totalEdges G).choose t * Fintype.card β) : ℝ) *
          (((Fintype.card α : ℝ) - ((k - 1 : ℕ) : ℝ)) /
            ((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ))
  have hLHS :
      (C (t + 1) k : ℝ) /
          (((Fintype.card α * Fintype.card β - totalEdges G).choose (t + 1) *
            Fintype.card β) : ℝ) =
        (((t + 1 : ℕ) : ℝ) * (C (t + 1) k : ℝ)) /
          (((Fintype.card α * Fintype.card β - totalEdges G).choose t : ℝ) *
            ((Fintype.card α * Fintype.card β - (totalEdges G + t) : ℕ) : ℝ) *
            (Fintype.card β : ℝ)) := by
    rw [← hchooseR]
    field_simp [hchoose1_ne, ht1_ne, hNs_ne]
  rw [hLHS, hcast]
  split_ifs <;> field_simp [hchoose_ne, hrem_ne, hNs_ne]; ring

/-- The empirical secondary degree distribution after `t` random false-positive edge additions
equals the recursive distribution `degDistAddRec (degDist G) N_p N_s E t k`. -/
theorem probDegAdd_eq_degDistAddRec [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β]
    {t : ℕ} (ht : totalEdges G + t ≤ Fintype.card α * Fintype.card β) (k : ℕ) :
    probDegAdd G t k =
      degDistAddRec (degDist G) (Fintype.card α) (Fintype.card β) (totalEdges G) t k := by
  induction t generalizing k with
  | zero => simpa [degDistAddRec_zero] using probDegAdd_zero G k
  | succ t ih =>
    have hprev : totalEdges G + t ≤ Fintype.card α * Fintype.card β := by omega
    rw [probDegAdd_succ_rec G ht k, degDistAddRec_succ_apply, ih hprev k]
    split_ifs with hk0
    · rfl
    · rw [ih hprev (k - 1)]

/-- The empirical false-positive secondary degree probabilities sum to `1` over `0 ≤ k ≤ N_p`. -/
theorem sum_probDegAdd_eq_one [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β]
    {t : ℕ} (ht : totalEdges G + t ≤ Fintype.card α * Fintype.card β) :
    ∑ k ∈ Finset.range (Fintype.card α + 1), probDegAdd G t k = 1 := by
  rw [Finset.sum_congr rfl fun k _ ↦ probDegAdd_eq_degDistAddRec G ht k]
  exact sum_degDistAddRec_eq_one (degDist G) (Fintype.card α) (Fintype.card β) (totalEdges G)
    (sum_degDist_eq_one G) t ht

end EdgeAddition

section EdgeRemoval

variable {α β : Type*}

/-- The bipartite graph obtained from `G` by removing the edge set `R ⊆ α × β`. -/
def remEdgesGraph (G : BipartiteGraph α β) (R : Finset (α × β)) : BipartiteGraph α β :=
  BipartiteGraph.ofAdj fun a b ↦ G.Adj a b ∧ (a, b) ∉ R

/-- Adjacency characterization for `remEdgesGraph`. -/
@[simp, grind =] theorem remEdgesGraph_adj (G : BipartiteGraph α β) (R : Finset (α × β))
    (a : α) (b : β) :
    (remEdgesGraph G R).Adj a b ↔ G.Adj a b ∧ (a, b) ∉ R := by
  unfold remEdgesGraph; exact BipartiteGraph.ofAdj_adj _ a b

/-- Decidable adjacency on `remEdgesGraph G R`. -/
instance instDecidableRelRemEdgesGraph [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (R : Finset (α × β)) :
    DecidableRel (remEdgesGraph G R).Adj :=
  fun a b ↦ decidable_of_iff (G.Adj a b ∧ (a, b) ∉ R) (remEdgesGraph_adj G R a b).symm

/-- Removing the empty edge set leaves `G` unchanged. -/
theorem remEdgesGraph_empty (G : BipartiteGraph α β) : remEdgesGraph G ∅ = G :=
  BipartiteGraph.ext_adj fun _ _ ↦ by simp

/-- Removing all present edges produces the empty bipartite graph on `α` and `β`. -/
theorem remEdgesGraph_edgeFinset [Fintype α] [Fintype β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    remEdgesGraph G (edgeFinset G) = BipartiteGraph.emptyGraph α β :=
  BipartiteGraph.ext_adj fun _ _ ↦ by simp

/-- After removing `v` present edges `R ⊆ edgeFinset G`, the number of remaining edges is
`totalEdges G - v`. -/
theorem card_edgeFinset_sdiff [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {R : Finset (α × β)} {v : ℕ}
    (hR : R ∈ (edgeFinset G).powersetCard v) :
    (edgeFinset G \ R).card = totalEdges G - v := by
  rcases Finset.mem_powersetCard.mp hR with ⟨hsub, hcard⟩
  rw [Finset.card_sdiff_of_subset hsub, totalEdges_def, hcard]

/-- Exact probability that a uniformly random secondary species has degree `k` after removing
a uniformly random `v`-element subset `R ⊆ edgeFinset G` of false-negative edges. -/
noncomputable def probDegRem [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (v k : ℕ) : ℝ :=
  (((edgeFinset G).powersetCard v ×ˢ (Finset.univ : Finset β)).filter
    fun p ↦ secDeg (remEdgesGraph G p.1) p.2 = k).card /
    (((totalEdges G).choose v * Fintype.card β) : ℝ)

/-- Definition unfolding lemma for `probDegRem`. -/
lemma probDegRem_def [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (v k : ℕ) :
    probDegRem G v k =
      (((edgeFinset G).powersetCard v ×ˢ (Finset.univ : Finset β)).filter
        fun p ↦ secDeg (remEdgesGraph G p.1) p.2 = k).card /
        (((totalEdges G).choose v * Fintype.card β) : ℝ) := by
  unfold probDegRem; rfl

/-- `probDegRem` is always nonnegative. -/
lemma probDegRem_nonneg [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (v k : ℕ) : 0 ≤ probDegRem G v k := by
  rw [probDegRem_def]; positivity

/-- `probDegRem` never exceeds `1`. -/
lemma probDegRem_le_one [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (v k : ℕ) : probDegRem G v k ≤ 1 := by
  rw [probDegRem_def]
  have hcard :
      (((edgeFinset G).powersetCard v ×ˢ (Finset.univ : Finset β)).filter
        fun p ↦ secDeg (remEdgesGraph G p.1) p.2 = k).card ≤
      (totalEdges G).choose v * Fintype.card β :=
    (Finset.card_filter_le _ _).trans_eq (by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, totalEdges_def])
  exact div_le_one_of_le₀ (by exact_mod_cast hcard) (by positivity)

/-- With `v = 0` removed edges, `probDegRem G 0 k` reduces to `degDist G k`. -/
theorem probDegRem_zero [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (k : ℕ) :
    probDegRem G 0 k = degDist G k := by
  classical
  rw [probDegRem_def, degDist_def]
  simp only [Finset.powersetCard_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hadj : ∀ a b, (remEdgesGraph G ∅).Adj a b ↔ G.Adj a b := fun _ _ ↦ by simp
  have hfilt :
      ((({∅} : Finset (Finset (α × β))) ×ˢ (Finset.univ : Finset β)).filter
        fun p ↦ secDeg (remEdgesGraph G p.1) p.2 = k).card =
      (Finset.univ.filter fun b : β ↦ secDeg G b = k).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨R, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        true_and, and_true] at hp ⊢
      rcases hp with ⟨rfl, hdeg⟩
      rwa [← secDeg_congr_adj hadj b]
    · rintro ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ hb
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h₁ h₂
      exact Prod.ext (h₁.1.1.trans h₂.1.1.symm) hb
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(∅, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        and_true, true_and]
      rwa [secDeg_congr_adj hadj b]
  rw [hfilt]

/-- `probDegRem` vanishes for degrees `k > Fintype.card α`. -/
theorem probDegRem_eq_zero_of_gt [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (v : ℕ) {k : ℕ}
    (hk : Fintype.card α < k) : probDegRem G v k = 0 := by
  rw [probDegRem_def]
  have hempty :
      ((edgeFinset G).powersetCard v ×ˢ (Finset.univ : Finset β)).filter
        (fun p ↦ secDeg (remEdgesGraph G p.1) p.2 = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hdeg
    have hle := secDeg_le_card (remEdgesGraph G p.1) p.2
    omega
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Recursive secondary degree distribution `p(k)_v` after `v` random false-negative edge
removals, starting from initial degree distribution `p₀` on a graph with `E` initial edges. -/
noncomputable def degDistRemRec (p₀ : ℕ → ℝ) (E : ℕ) : ℕ → ℕ → ℝ
  | 0 => p₀
  | v + 1 => fun k ↦
      let p := degDistRemRec p₀ E v
      let d : ℝ := ((E - v : ℕ) : ℝ)
      p k - p k * ((k : ℝ) / d) + p (k + 1) * (((k + 1 : ℕ) : ℝ) / d)

/-- Unapplied base-case unfolding lemma for `degDistRemRec`. -/
lemma degDistRemRec_zero_def (p₀ : ℕ → ℝ) (E : ℕ) :
    degDistRemRec p₀ E 0 = p₀ := by unfold degDistRemRec; rfl

/-- Base-case evaluation lemma for `degDistRemRec`. -/
@[simp] theorem degDistRemRec_zero (p₀ : ℕ → ℝ) (E k : ℕ) :
    degDistRemRec p₀ E 0 k = p₀ k := by unfold degDistRemRec; rfl

/-- Unapplied recursive-step unfolding lemma for `degDistRemRec`. -/
lemma degDistRemRec_succ_def (p₀ : ℕ → ℝ) (E v : ℕ) :
    degDistRemRec p₀ E (v + 1) = fun k ↦
      let p := degDistRemRec p₀ E v
      let d : ℝ := ((E - v : ℕ) : ℝ)
      p k - p k * ((k : ℝ) / d) + p (k + 1) * (((k + 1 : ℕ) : ℝ) / d) := by
  conv_lhs => unfold degDistRemRec

/-- Recursive-step evaluation lemma for `degDistRemRec`. -/
theorem degDistRemRec_succ_apply (p₀ : ℕ → ℝ) (E v k : ℕ) :
    degDistRemRec p₀ E (v + 1) k =
      degDistRemRec p₀ E v k -
        degDistRemRec p₀ E v k * ((k : ℝ) / ((E - v : ℕ) : ℝ)) +
        degDistRemRec p₀ E v (k + 1) * (((k + 1 : ℕ) : ℝ) / ((E - v : ℕ) : ℝ)) := by
  conv_lhs => unfold degDistRemRec

/-- The recursive false-negative degree distribution preserves total probability `1` over
`0 ≤ k ≤ N_p` whenever `p₀` is supported on `0 ≤ k ≤ N_p` and `v ≤ E`. -/
theorem sum_degDistRemRec_eq_one (p₀ : ℕ → ℝ) (N_p E : ℕ)
    (hp₀ : ∑ k ∈ Finset.range (N_p + 1), p₀ k = 1)
    (hp₀_zero : ∀ k > N_p, p₀ k = 0) :
    ∀ v, v ≤ E → ∑ k ∈ Finset.range (N_p + 1), degDistRemRec p₀ E v k = 1 := by
  suffices h : ∀ v, v ≤ E →
      (∑ k ∈ Finset.range (N_p + 1), degDistRemRec p₀ E v k = 1) ∧
        (∀ k > N_p, degDistRemRec p₀ E v k = 0) from fun v hv ↦ (h v hv).1
  intro v hv
  induction v with
  | zero => exact ⟨by simpa using hp₀, fun k hk ↦ by simpa using hp₀_zero k hk⟩
  | succ v ih =>
    rcases ih (by omega) with ⟨hsum, hzero⟩
    let d : ℝ := ((E - v : ℕ) : ℝ)
    let g : ℕ → ℝ := fun k ↦ degDistRemRec p₀ E v k * ((k : ℝ) / d)
    have hsucc_sum :
        ∑ k ∈ Finset.range (N_p + 1), degDistRemRec p₀ E (v + 1) k = 1 := by
      have hsplit :
          ∑ k ∈ Finset.range (N_p + 1), degDistRemRec p₀ E (v + 1) k =
            (∑ k ∈ Finset.range (N_p + 1), degDistRemRec p₀ E v k) -
              (∑ k ∈ Finset.range (N_p + 1), g k) +
              (∑ k ∈ Finset.range (N_p + 1), g (k + 1)) := by
        simp only [degDistRemRec_succ_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rfl
      have hshift :
          ∑ k ∈ Finset.range (N_p + 1), g (k + 1) = ∑ k ∈ Finset.range (N_p + 1), g k := by
        have h1 := Finset.sum_range_succ' g (N_p + 1)
        have h2 := Finset.sum_range_succ g (N_p + 1)
        rw [show g 0 = 0 by simp [g], add_zero] at h1
        rw [show g (N_p + 1) = 0 by simp [g, hzero (N_p + 1) (Nat.lt_succ_self N_p)],
          add_zero] at h2
        rw [← h1, h2]
      rw [hsplit, hshift, hsum]
      ring
    refine ⟨hsucc_sum, fun k hk ↦ ?_⟩
    rw [degDistRemRec_succ_apply, hzero k hk, hzero (k + 1) (by omega)]
    ring

private lemma card_edgeFinset_snd_eq [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (R : Finset (α × β)) (b : β) :
    ((edgeFinset G \ R).filter fun e ↦ e.2 = b).card = secDeg (remEdgesGraph G R) b := by
  have hbij :
      ((edgeFinset G \ R).filter fun e ↦ e.2 = b).card =
        (botNeighborFinset (remEdgesGraph G R) b).card := by
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · rintro ⟨a, b'⟩ he
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_edgeFinset, mem_botNeighborFinset,
        remEdgesGraph_adj] at he ⊢
      rcases he with ⟨⟨hG, hnR⟩, rfl⟩; exact ⟨hG, hnR⟩
    · rintro ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ ha
      simp only [Finset.mem_filter] at h₁ h₂
      exact Prod.ext ha (h₁.2.trans h₂.2.symm)
    · intro a ha
      simp only [mem_botNeighborFinset, remEdgesGraph_adj] at ha
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_edgeFinset, and_true]; exact ha
  rw [hbij, secDeg_def]

private lemma secDeg_remEdgesGraph_insert [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {R : Finset (α × β)}
    {e : α × β} (he : e ∈ edgeFinset G \ R) (b : β) :
    secDeg (remEdgesGraph G (insert e R)) b =
      if e.2 = b then secDeg (remEdgesGraph G R) b - 1 else secDeg (remEdgesGraph G R) b := by
  rcases e with ⟨a', b'⟩
  simp only [Finset.mem_sdiff, mem_edgeFinset] at he
  split_ifs with hb
  · subst hb
    have hmem : a' ∈ botNeighborFinset (remEdgesGraph G R) b' := by
      simp [mem_botNeighborFinset, remEdgesGraph_adj, he.1, he.2]
    have herase :
        botNeighborFinset (remEdgesGraph G (insert (a', b') R)) b' =
          (botNeighborFinset (remEdgesGraph G R) b').erase a' := by
      ext a
      simp only [mem_botNeighborFinset, remEdgesGraph_adj, Finset.mem_erase, Finset.mem_insert,
        Prod.mk.injEq, not_or]
      constructor
      · rintro ⟨hGa, hne, hRa⟩
        exact ⟨fun ha ↦ hne ⟨ha, trivial⟩, hGa, hRa⟩
      · rintro ⟨hne, hGa, hRa⟩
        exact ⟨hGa, fun ⟨ha, _⟩ ↦ hne ha, hRa⟩
    rw [secDeg_def, secDeg_def, herase, Finset.card_erase_of_mem hmem]
  · have heq :
        botNeighborFinset (remEdgesGraph G (insert (a', b') R)) b =
          botNeighborFinset (remEdgesGraph G R) b := by
      ext a
      simp only [mem_botNeighborFinset, remEdgesGraph_adj, Finset.mem_insert, Prod.mk.injEq,
        not_or]
      constructor
      · rintro ⟨hGa, _, hRa⟩; exact ⟨hGa, hRa⟩
      · rintro ⟨hGa, hRa⟩; exact ⟨hGa, fun ⟨_, hbb'⟩ ↦ hb hbb'.symm, hRa⟩
    rw [secDeg_def, secDeg_def, heq]

private lemma probDegRem_succ_rec [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β]
    {v : ℕ} (hv : v + 1 ≤ totalEdges G) (k : ℕ) :
    probDegRem G (v + 1) k =
      probDegRem G v k -
        probDegRem G v k * ((k : ℝ) / ((totalEdges G - v : ℕ) : ℝ)) +
        probDegRem G v (k + 1) * (((k + 1 : ℕ) : ℝ) / ((totalEdges G - v : ℕ) : ℝ)) := by
  classical
  let U := edgeFinset G
  let D : ℕ → ℕ → ℕ := fun s m ↦
    ((U.powersetCard s ×ˢ (Finset.univ : Finset β)).filter
      fun p ↦ secDeg (remEdgesGraph G p.1) p.2 = m).card
  have hstep :
      (v + 1) * D (v + 1) k =
        ∑ R ∈ U.powersetCard v, ∑ b : β,
          ((if secDeg (remEdgesGraph G R) b = k then (totalEdges G - v) - k else 0) +
           (if secDeg (remEdgesGraph G R) b = k + 1 then k + 1 else 0)) := by
    have hL : D (v + 1) k =
        ∑ R' ∈ U.powersetCard (v + 1),
          (Finset.univ.filter fun b : β ↦ secDeg (remEdgesGraph G R') b = k).card := by
      dsimp [D]; rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    rw [hL, sum_powersetCard_succ_erase_eq]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hRs := card_edgeFinset_sdiff G hR
    rw [show ∑ e ∈ U \ R, (Finset.univ.filter fun b : β ↦
        secDeg (remEdgesGraph G (insert e R)) b = k).card =
      ∑ b : β, ∑ e ∈ U \ R, if secDeg (remEdgesGraph G (insert e R)) b = k then 1 else 0 from by
      simp only [Finset.card_filter]; exact Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (U \ R) (fun e ↦ e.2 = b)]
    have hm1 :
        ∑ e ∈ (U \ R).filter (fun e ↦ e.2 = b),
            (if secDeg (remEdgesGraph G (insert e R)) b = k then 1 else 0) =
          if secDeg (remEdgesGraph G R) b = k + 1 then k + 1 else 0 := by
      have hcongr :
          ∑ e ∈ (U \ R).filter (fun e ↦ e.2 = b),
              (if secDeg (remEdgesGraph G (insert e R)) b = k then 1 else 0) =
            ∑ _e ∈ (U \ R).filter (fun e ↦ e.2 = b),
              (if secDeg (remEdgesGraph G R) b - 1 = k then 1 else 0) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hes := Finset.mem_filter.mp he
          rw [secDeg_remEdgesGraph_insert G hes.1 b]; simp [hes.2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero,
        card_edgeFinset_snd_eq G R b]
      by_cases h0 : secDeg (remEdgesGraph G R) b = 0
      · simp [h0]
      · simp only [show secDeg (remEdgesGraph G R) b - 1 = k ↔
          secDeg (remEdgesGraph G R) b = k + 1 by omega]
        split_ifs with hm <;> [rw [hm]; rfl]
    have hm2 :
        ∑ e ∈ (U \ R).filter (fun e ↦ ¬ e.2 = b),
            (if secDeg (remEdgesGraph G (insert e R)) b = k then 1 else 0) =
          if secDeg (remEdgesGraph G R) b = k then (totalEdges G - v) - k else 0 := by
      have hcongr :
          ∑ e ∈ (U \ R).filter (fun e ↦ ¬ e.2 = b),
              (if secDeg (remEdgesGraph G (insert e R)) b = k then 1 else 0) =
            ∑ _e ∈ (U \ R).filter (fun e ↦ ¬ e.2 = b),
              (if secDeg (remEdgesGraph G R) b = k then 1 else 0) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hes := Finset.mem_filter.mp he
          rw [secDeg_remEdgesGraph_insert G hes.1 b]; simp [hes.2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hcard2 :
          ((U \ R).filter (fun e ↦ ¬ e.2 = b)).card =
            (totalEdges G - v) - secDeg (remEdgesGraph G R) b := by
        have hsumc := Finset.card_filter_add_card_filter_not (s := U \ R) (fun e ↦ e.2 = b)
        rw [card_edgeFinset_snd_eq G R b, hRs] at hsumc; omega
      rw [hcard2]
      split_ifs with hm <;> [rw [hm]; rfl]
    rw [hm1, hm2, add_comm]
  have hle_filter : ∀ R ∈ U.powersetCard v, ∀ b : β,
      secDeg (remEdgesGraph G R) b ≤ totalEdges G - v := fun R hR b ↦
    (card_edgeFinset_snd_eq G R b).symm ▸
      (Finset.card_filter_le _ _).trans_eq (card_edgeFinset_sdiff G hR)
  have hcast :
      ((v + 1 : ℕ) : ℝ) * (D (v + 1) k : ℝ) =
        (D v k : ℝ) * (((totalEdges G - v : ℕ) : ℝ) - (k : ℝ)) +
          (D v (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    have hstepR :
        ((v + 1 : ℕ) : ℝ) * (D (v + 1) k : ℝ) =
          ∑ R ∈ U.powersetCard v, ∑ b : β,
            (((if secDeg (remEdgesGraph G R) b = k then
                (((totalEdges G - v : ℕ) : ℝ) - (k : ℝ)) else 0) : ℝ) +
             (if secDeg (remEdgesGraph G R) b = k + 1 then ((k + 1 : ℕ) : ℝ) else 0)) := by
      rw [← Nat.cast_mul, hstep, Nat.cast_sum]
      refine Finset.sum_congr rfl fun R hR ↦ by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Nat.cast_add]; congr 1
        · split_ifs with hm
          · rw [Nat.cast_sub (hm ▸ hle_filter R hR b)]
          · simp
        · split_ifs <;> simp
    rw [hstepR]
    simp only [Finset.sum_add_distrib]
    congr 1 <;> rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hchoose_eq : (totalEdges G).choose (v + 1) * (v + 1) =
      (totalEdges G).choose v * (totalEdges G - v) :=
    Nat.choose_succ_right_eq (totalEdges G) v
  have hchoose_ne : ((totalEdges G).choose v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hrem_ne : ((totalEdges G - v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNs_ne : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv1_ne : ((v + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hchoose1_ne : ((totalEdges G).choose (v + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hv).ne'
  have hchooseR :
      ((totalEdges G).choose (v + 1) : ℝ) * ((v + 1 : ℕ) : ℝ) =
        ((totalEdges G).choose v : ℝ) * ((totalEdges G - v : ℕ) : ℝ) := by
    exact_mod_cast hchoose_eq
  rw [probDegRem_def, probDegRem_def, probDegRem_def]
  change (D (v + 1) k : ℝ) / (((totalEdges G).choose (v + 1) * Fintype.card β) : ℝ) =
    (D v k : ℝ) / (((totalEdges G).choose v * Fintype.card β) : ℝ) -
      (D v k : ℝ) / (((totalEdges G).choose v * Fintype.card β) : ℝ) *
        ((k : ℝ) / ((totalEdges G - v : ℕ) : ℝ)) +
      (D v (k + 1) : ℝ) / (((totalEdges G).choose v * Fintype.card β) : ℝ) *
        (((k + 1 : ℕ) : ℝ) / ((totalEdges G - v : ℕ) : ℝ))
  have hLHS :
      (D (v + 1) k : ℝ) / (((totalEdges G).choose (v + 1) * Fintype.card β) : ℝ) =
        (((v + 1 : ℕ) : ℝ) * (D (v + 1) k : ℝ)) /
          (((totalEdges G).choose v : ℝ) * ((totalEdges G - v : ℕ) : ℝ) *
            (Fintype.card β : ℝ)) := by
    rw [← hchooseR]
    field_simp [hchoose1_ne, hv1_ne, hNs_ne]
  rw [hLHS, hcast]
  field_simp [hchoose_ne, hrem_ne, hNs_ne]

/-- The empirical secondary degree distribution after `v` random false-negative edge removals
equals the recursive distribution `degDistRemRec (degDist G) (totalEdges G) v k`. -/
theorem probDegRem_eq_degDistRemRec [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β]
    {v : ℕ} (hv : v ≤ totalEdges G) (k : ℕ) :
    probDegRem G v k = degDistRemRec (degDist G) (totalEdges G) v k := by
  induction v generalizing k with
  | zero => simpa [degDistRemRec_zero] using probDegRem_zero G k
  | succ v ih =>
    have hprev : v ≤ totalEdges G := by omega
    rw [probDegRem_succ_rec G hv k, degDistRemRec_succ_apply, ih hprev k, ih hprev (k + 1)]

/-- The empirical false-negative secondary degree probabilities sum to `1` over `0 ≤ k ≤ N_p`. -/
theorem sum_probDegRem_eq_one [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β]
    {v : ℕ} (hv : v ≤ totalEdges G) :
    ∑ k ∈ Finset.range (Fintype.card α + 1), probDegRem G v k = 1 := by
  rw [Finset.sum_congr rfl fun k _ ↦ probDegRem_eq_degDistRemRec G hv k]
  refine sum_degDistRemRec_eq_one (degDist G) (Fintype.card α) (totalEdges G)
    (sum_degDist_eq_one G) ?_ v hv
  intro k hk
  rw [degDist_def]
  have hempty : Finset.univ.filter (fun b : β ↦ secDeg G b = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro b _ hdeg
    have hle := secDeg_le_card G b; omega
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

end EdgeRemoval

section MonotonicityAndSaturation

variable {α β : Type*}

/-- Decidable adjacency instance for `BipartiteGraph.completeGraph`, scoped to the paper
namespace. -/
scoped instance instDecidableRelCompleteGraph :
    DecidableRel (BipartiteGraph.completeGraph α β).Adj :=
  fun _ _ ↦ isTrue trivial

/-- Decidable adjacency instance for `BipartiteGraph.emptyGraph`, scoped to the paper
namespace. -/
scoped instance instDecidableRelEmptyGraph :
    DecidableRel (BipartiteGraph.emptyGraph α β).Adj :=
  fun _ _ ↦ isFalse id

private lemma isExtinctUnder_full_iff [Fintype α] [DecidableEq α]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (S : Finset α) (b : β) :
    isExtinctUnder G (secDeg G) S b ↔ botNeighborFinset G b ⊆ S := by
  rw [isExtinctUnder_iff, lostNeighbors_def, secDeg_def]
  constructor
  · intro h
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right h
    intro a ha; rw [← heq] at ha; exact (Finset.mem_inter.mp ha).1
  · intro h
    rw [Finset.inter_eq_right.mpr h]

/-- Adding edges does not decrease secondary survival probability under full-neighbor loss. -/
theorem avgSurviveProb_mono_adj [Fintype α] [Fintype β] [DecidableEq α]
    {G₁ G₂ : BipartiteGraph α β} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : ∀ a b, G₁.Adj a b → G₂.Adj a b) (φ : ℕ) :
    avgSurviveProb G₁ (secDeg G₁) φ ≤ avgSurviveProb G₂ (secDeg G₂) φ := by
  rw [avgSurviveProb_def, avgSurviveProb_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ ↦ ?_) (by positivity)
  have hext : extinctProb G₂ (secDeg G₂) φ b ≤ extinctProb G₁ (secDeg G₁) φ b := by
    rw [extinctProb_def, extinctProb_def]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun S hS ↦ ?_))
      (by positivity)
    simp only [mem_extinctSubsets, isExtinctUnder_full_iff] at hS ⊢
    exact ⟨hS.1, fun a ha ↦
      hS.2 ((mem_botNeighborFinset G₂ b a).mpr (h a b ((mem_botNeighborFinset G₁ b a).mp ha)))⟩
  linarith

/-- Adding false-positive edges does not decrease mean robustness under full-neighbor loss. -/
theorem robustnessMean_addEdgesGraph_ge [Fintype α] [Fintype β] [DecidableEq α]
    (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (A : Finset (α × β)) [DecidableRel (addEdgesGraph G A).Adj] :
    robustnessMean G (secDeg G) ≤
      robustnessMean (addEdgesGraph G A) (secDeg (addEdgesGraph G A)) := by
  rw [robustnessMean_def, robustnessMean_def]
  exact robustnessMeanOfCurve_mono fun φ _ ↦
    avgSurviveProb_mono_adj (fun a b h ↦ (addEdgesGraph_adj G A a b).mpr (Or.inl h)) φ

/-- Adding false-positive edges does not decrease paper robustness under full-neighbor loss. -/
theorem robustnessPaper_addEdgesGraph_ge [Fintype α] [Fintype β] [DecidableEq α]
    (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (A : Finset (α × β)) [DecidableRel (addEdgesGraph G A).Adj] :
    robustnessPaper G (secDeg G) ≤
      robustnessPaper (addEdgesGraph G A) (secDeg (addEdgesGraph G A)) := by
  rw [robustnessPaper_def, robustnessPaper_def]
  exact robustnessPaperOfCurve_mono fun φ _ ↦
    avgSurviveProb_mono_adj (fun a b h ↦ (addEdgesGraph_adj G A a b).mpr (Or.inl h)) φ

/-- Removing false-negative edges does not increase mean robustness under full-neighbor loss. -/
theorem robustnessMean_remEdgesGraph_le [Fintype α] [Fintype β] [DecidableEq α]
    (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (R : Finset (α × β)) [DecidableRel (remEdgesGraph G R).Adj] :
    robustnessMean (remEdgesGraph G R) (secDeg (remEdgesGraph G R)) ≤
      robustnessMean G (secDeg G) := by
  rw [robustnessMean_def, robustnessMean_def]
  exact robustnessMeanOfCurve_mono fun φ _ ↦
    avgSurviveProb_mono_adj (fun a b h ↦ ((remEdgesGraph_adj G R a b).mp h).1) φ

/-- Removing false-negative edges does not increase paper robustness under full-neighbor loss. -/
theorem robustnessPaper_remEdgesGraph_le [Fintype α] [Fintype β] [DecidableEq α]
    (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (R : Finset (α × β)) [DecidableRel (remEdgesGraph G R).Adj] :
    robustnessPaper (remEdgesGraph G R) (secDeg (remEdgesGraph G R)) ≤
      robustnessPaper G (secDeg G) := by
  rw [robustnessPaper_def, robustnessPaper_def]
  exact robustnessPaperOfCurve_mono fun φ _ ↦
    avgSurviveProb_mono_adj (fun a b h ↦ ((remEdgesGraph_adj G R a b).mp h).1) φ

/-- Every secondary species in `completeGraph α β` has degree `Fintype.card α`. -/
theorem secDeg_completeGraph [Fintype α] (b : β) :
    secDeg (BipartiteGraph.completeGraph α β) b = Fintype.card α := by
  rw [secDeg_def, show botNeighborFinset (BipartiteGraph.completeGraph α β) b = Finset.univ from
    Finset.ext fun a ↦ by simp [mem_botNeighborFinset], Finset.card_univ]

/-- On `completeGraph α β` under full-neighbor loss, survival probability is `1` whenever
`φ < Fintype.card α`. -/
theorem avgSurviveProb_completeGraph_lt [Fintype α] [Fintype β] [DecidableEq α] [Nonempty β]
    {φ : ℕ} (hφ : φ < Fintype.card α) :
    avgSurviveProb (BipartiteGraph.completeGraph α β)
      (secDeg (BipartiteGraph.completeGraph α β)) φ = 1 := by
  rw [avgSurviveProb_def]
  have hterm : ∀ b : β, extinctProb (BipartiteGraph.completeGraph α β)
      (secDeg (BipartiteGraph.completeGraph α β)) φ b = 0 := by
    intro b; rw [extinctProb_def]
    have hempty : extinctSubsets (BipartiteGraph.completeGraph α β)
        (secDeg (BipartiteGraph.completeGraph α β)) φ b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      rw [mem_extinctSubsets, isExtinctUnder_iff, lostNeighbors_def,
        secDeg_completeGraph] at hS
      have hle' : Fintype.card α ≤ S.card :=
        hS.2.trans (Finset.card_le_card Finset.inter_subset_left)
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  simp [hterm]

/-- On `completeGraph α β` under full-neighbor loss, survival probability drops to `0` at
`φ = Fintype.card α`. -/
theorem avgSurviveProb_completeGraph_card [Fintype α] [Fintype β] [DecidableEq α] :
    avgSurviveProb (BipartiteGraph.completeGraph α β)
      (secDeg (BipartiteGraph.completeGraph α β)) (Fintype.card α) = 0 := by
  rw [avgSurviveProb_def]
  have hterm : ∀ b : β, extinctProb (BipartiteGraph.completeGraph α β)
      (secDeg (BipartiteGraph.completeGraph α β)) (Fintype.card α) b = 1 := by
    intro b; rw [extinctProb_def]
    have hfull : extinctSubsets (BipartiteGraph.completeGraph α β)
        (secDeg (BipartiteGraph.completeGraph α β)) (Fintype.card α) b =
        Finset.univ.powersetCard (Fintype.card α) := by
      ext S
      simp only [mem_extinctSubsets, isExtinctUnder_full_iff, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, ?_⟩⟩
      rw [Finset.eq_univ_of_card S (by simpa [Finset.card_univ] using hc)]
      exact Finset.subset_univ _
    rw [hfull, Finset.card_powersetCard, Finset.card_univ, Nat.choose_self, Nat.cast_one, div_one]
  simp [hterm]

private theorem sum_avgSurviveProb_completeGraph [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty β] :
    ∑ φ ∈ Finset.range (Fintype.card α + 1),
      avgSurviveProb (BipartiteGraph.completeGraph α β)
        (secDeg (BipartiteGraph.completeGraph α β)) φ = (Fintype.card α : ℝ) := by
  rw [Finset.sum_range_succ, avgSurviveProb_completeGraph_card, add_zero]
  rw [Finset.sum_congr rfl fun φ hφ ↦ avgSurviveProb_completeGraph_lt (Finset.mem_range.mp hφ)]
  simp

/-- Full-loss mean robustness of `completeGraph α β` equals `N_p / (N_p + 1)`. -/
theorem robustnessMean_completeGraph [Fintype α] [Fintype β] [DecidableEq α] [Nonempty β] :
    robustnessMean (BipartiteGraph.completeGraph α β)
      (secDeg (BipartiteGraph.completeGraph α β)) =
      (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) := by
  rw [robustnessMean_def, robustnessMeanOfCurve_def, sum_avgSurviveProb_completeGraph]

/-- Full-loss paper robustness of `completeGraph α β` equals `1` when `α` and `β` are nonempty. -/
theorem robustnessPaper_completeGraph [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty α] [Nonempty β] :
    robustnessPaper (BipartiteGraph.completeGraph α β)
      (secDeg (BipartiteGraph.completeGraph α β)) = 1 := by
  rw [robustnessPaper_def, robustnessPaperOfCurve_def, sum_avgSurviveProb_completeGraph,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Every secondary species in `emptyGraph α β` has degree `0`. -/
theorem secDeg_emptyGraph [Fintype α] (b : β) :
    secDeg (BipartiteGraph.emptyGraph α β) b = 0 := by
  rw [secDeg_def, show botNeighborFinset (BipartiteGraph.emptyGraph α β) b = ∅ from
    Finset.ext fun a ↦ by simp [mem_botNeighborFinset], Finset.card_empty]

/-- On `emptyGraph α β` under full-neighbor loss, survival probability is `0` for all
`φ ≤ Fintype.card α`. -/
theorem avgSurviveProb_emptyGraph [Fintype α] [Fintype β] [DecidableEq α]
    {φ : ℕ} (hφ : φ ≤ Fintype.card α) :
    avgSurviveProb (BipartiteGraph.emptyGraph α β)
      (secDeg (BipartiteGraph.emptyGraph α β)) φ = 0 := by
  rw [avgSurviveProb_def]
  have hterm : ∀ b : β, extinctProb (BipartiteGraph.emptyGraph α β)
      (secDeg (BipartiteGraph.emptyGraph α β)) φ b = 1 := by
    intro b; rw [extinctProb_def]
    have hfull : extinctSubsets (BipartiteGraph.emptyGraph α β)
        (secDeg (BipartiteGraph.emptyGraph α β)) φ b = Finset.univ.powersetCard φ := by
      ext S
      simp [mem_extinctSubsets, isExtinctUnder_iff, secDeg_emptyGraph, Finset.mem_powersetCard]
    rw [hfull, Finset.card_powersetCard, Finset.card_univ,
      div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hφ).ne')]
  simp [hterm]

/-- Full-loss mean robustness of `emptyGraph α β` equals `0`. -/
theorem robustnessMean_emptyGraph [Fintype α] [Fintype β] [DecidableEq α] :
    robustnessMean (BipartiteGraph.emptyGraph α β)
      (secDeg (BipartiteGraph.emptyGraph α β)) = 0 := by
  rw [robustnessMean_def, robustnessMeanOfCurve_def]
  rw [Finset.sum_eq_zero fun φ hφ ↦
    avgSurviveProb_emptyGraph (Nat.lt_succ_iff.mp (Finset.mem_range.mp hφ)), zero_div]

/-- Full-loss paper robustness of `emptyGraph α β` equals `0`. -/
theorem robustnessPaper_emptyGraph [Fintype α] [Fintype β] [DecidableEq α] :
    robustnessPaper (BipartiteGraph.emptyGraph α β)
      (secDeg (BipartiteGraph.emptyGraph α β)) = 0 := by
  rw [robustnessPaper_def, robustnessPaperOfCurve_def]
  rw [Finset.sum_eq_zero fun φ hφ ↦
    avgSurviveProb_emptyGraph (Nat.lt_succ_iff.mp (Finset.mem_range.mp hφ)), zero_div]

/-- Adding all `N_p * N_s - totalEdges G` missing edges concentrates the secondary degree
distribution entirely at `k = Fintype.card α`. -/
theorem probDegAdd_full [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β] (k : ℕ) :
    probDegAdd G (Fintype.card α * Fintype.card β - totalEdges G) k =
      if k = Fintype.card α then 1 else 0 := by
  classical
  rw [probDegAdd_def, ← card_missingEdges G, Finset.powersetCard_self, card_missingEdges G,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hadj : ∀ a b, (addEdgesGraph G (missingEdges G)).Adj a b ↔
      (BipartiteGraph.completeGraph α β).Adj a b := fun a b ↦ by simp [addEdgesGraph_missingEdges]
  have hdeg : ∀ b : β, secDeg (addEdgesGraph G (missingEdges G)) b = Fintype.card α := fun b ↦ by
    rw [secDeg_congr_adj hadj b, secDeg_completeGraph]
  split_ifs with hk
  · subst hk
    have hall :
        (({missingEdges G} : Finset (Finset (α × β))) ×ˢ (Finset.univ : Finset β)).filter
          (fun p ↦ secDeg (addEdgesGraph G p.1) p.2 = Fintype.card α) =
          {missingEdges G} ×ˢ (Finset.univ : Finset β) :=
      Finset.filter_eq_self.mpr fun ⟨A, b⟩ hAb ↦ by
        rw [Finset.mem_product, Finset.mem_singleton] at hAb; rw [hAb.1, hdeg b]
    rw [hall, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · have hempty :
        (({missingEdges G} : Finset (Finset (α × β))) ×ˢ (Finset.univ : Finset β)).filter
          (fun p ↦ secDeg (addEdgesGraph G p.1) p.2 = k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ⟨A, b⟩ hAb ↦ by
        rw [Finset.mem_product, Finset.mem_singleton] at hAb; rw [hAb.1, hdeg b]; exact Ne.symm hk
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Adding all missing edges saturates full-loss mean robustness at `N_p / (N_p + 1)`. -/
theorem robustnessMean_addEdgesGraph_missingEdges [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β] :
    robustnessMean (addEdgesGraph G (missingEdges G))
      (secDeg (addEdgesGraph G (missingEdges G))) =
      (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) := by
  have hadj : ∀ a b, (addEdgesGraph G (missingEdges G)).Adj a b ↔
      (BipartiteGraph.completeGraph α β).Adj a b := fun a b ↦ by simp [addEdgesGraph_missingEdges]
  rw [robustnessMean_congr_adj hadj (fun b ↦ secDeg_congr_adj hadj b)]
  exact robustnessMean_completeGraph

/-- Adding all missing edges saturates full-loss paper robustness at `1` when `α` and `β`
are nonempty. -/
theorem robustnessPaper_addEdgesGraph_missingEdges [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty α] [Nonempty β] :
    robustnessPaper (addEdgesGraph G (missingEdges G))
      (secDeg (addEdgesGraph G (missingEdges G))) = 1 := by
  have hadj : ∀ a b, (addEdgesGraph G (missingEdges G)).Adj a b ↔
      (BipartiteGraph.completeGraph α β).Adj a b := fun a b ↦ by simp [addEdgesGraph_missingEdges]
  rw [robustnessPaper_congr_adj hadj (fun b ↦ secDeg_congr_adj hadj b)]
  exact robustnessPaper_completeGraph

/-- Removing all `totalEdges G` edges concentrates the secondary degree distribution entirely
at `k = 0`. -/
theorem probDegRem_full [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β] (k : ℕ) :
    probDegRem G (totalEdges G) k = if k = 0 then 1 else 0 := by
  classical
  rw [probDegRem_def, totalEdges_def, Finset.powersetCard_self, ← totalEdges_def G,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hadj : ∀ a b, (remEdgesGraph G (edgeFinset G)).Adj a b ↔
      (BipartiteGraph.emptyGraph α β).Adj a b := fun a b ↦ by simp [remEdgesGraph_edgeFinset]
  have hdeg : ∀ b : β, secDeg (remEdgesGraph G (edgeFinset G)) b = 0 := fun b ↦ by
    rw [secDeg_congr_adj hadj b, secDeg_emptyGraph]
  split_ifs with hk
  · subst hk
    have hall :
        (({edgeFinset G} : Finset (Finset (α × β))) ×ˢ (Finset.univ : Finset β)).filter
          (fun p ↦ secDeg (remEdgesGraph G p.1) p.2 = 0) =
          {edgeFinset G} ×ˢ (Finset.univ : Finset β) :=
      Finset.filter_eq_self.mpr fun ⟨R, b⟩ hRb ↦ by
        rw [Finset.mem_product, Finset.mem_singleton] at hRb; rw [hRb.1, hdeg b]
    rw [hall, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · have hempty :
        (({edgeFinset G} : Finset (Finset (α × β))) ×ˢ (Finset.univ : Finset β)).filter
          (fun p ↦ secDeg (remEdgesGraph G p.1) p.2 = k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ⟨R, b⟩ hRb ↦ by
        rw [Finset.mem_product, Finset.mem_singleton] at hRb; rw [hRb.1, hdeg b]; exact Ne.symm hk
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Removing all present edges collapses full-loss mean robustness to `0`. -/
theorem robustnessMean_remEdgesGraph_edgeFinset [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    robustnessMean (remEdgesGraph G (edgeFinset G))
      (secDeg (remEdgesGraph G (edgeFinset G))) = 0 := by
  have hadj : ∀ a b, (remEdgesGraph G (edgeFinset G)).Adj a b ↔
      (BipartiteGraph.emptyGraph α β).Adj a b := fun a b ↦ by simp [remEdgesGraph_edgeFinset]
  rw [robustnessMean_congr_adj hadj (fun b ↦ secDeg_congr_adj hadj b)]
  exact robustnessMean_emptyGraph

/-- Removing all present edges collapses full-loss paper robustness to `0`. -/
theorem robustnessPaper_remEdgesGraph_edgeFinset [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    robustnessPaper (remEdgesGraph G (edgeFinset G))
      (secDeg (remEdgesGraph G (edgeFinset G))) = 0 := by
  have hadj : ∀ a b, (remEdgesGraph G (edgeFinset G)).Adj a b ↔
      (BipartiteGraph.emptyGraph α β).Adj a b := fun a b ↦ by simp [remEdgesGraph_edgeFinset]
  rw [robustnessPaper_congr_adj hadj (fun b ↦ secDeg_congr_adj hadj b)]
  exact robustnessPaper_emptyGraph

end MonotonicityAndSaturation

end Papers.arxiv_2306_15428
