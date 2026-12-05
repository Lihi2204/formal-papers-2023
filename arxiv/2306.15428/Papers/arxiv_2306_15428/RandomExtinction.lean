module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Damaris Zurell, Karoline
   Wiesner, "Evaluating The Impact Of Species Specialisation On Ecological Network Robustness
   Using Analytic Methods", arXiv:2306.15428 (v1), https://arxiv.org/abs/2306.15428. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15428.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Primary Extinctions and Rewiring Monotonicity

Formalization of Section 2 and the single-step rewiring analysis of Section 3 of C. Jones,
D. Zurell, and K. Wiesner, *Evaluating The Impact Of Species Specialisation On Ecological Network
Robustness Using Analytic Methods*, `arXiv:2306.15428v1`. Global variance minimization,
secondary-degree equivalence invariance, and Figure 3 examples live in `VarianceOptimality.lean`.

## Main declarations

- Section 2: `extinct_degree_prob_eq_hypergeometric`, `extinctProb_eq_sum_hypergeometric`,
  `extinctProb_fullLoss_eq`, `avgExtinctProb_eq_degDist_sum`,
  `robustnessPaper_complement_counterexample`, `robustnessPaper_complement_repaired`,
  `robustnessMean_complement`, `robustnessTrap_complement`.
- Section 3 (single-step rewiring): `rewireEdge`, `exists_rewire_witness`, degree and mean
  preservation, `avgExtinctProb_rewireEdge_sub`, `rewire_choose_diff_eq_factorial_prod`,
  monotonicity of extinction probability and robustness under rewiring,
  `secDegVariance_rewireEdge_sub`, `secDegVariance_rewireEdge_lt`, and
  `secDegVariance_line149_sign_counterexample`.

## Formalization Notes

- `\label{eq:rob_eq}` (`main.tex:67`) uses `1 / N_p` over `0 ≤ φ ≤ N_p` (`N_p + 1` terms),
  conflicting with `1 - (1 / N_p) ∑ Pr(extinct | φ)` in `main.tex:97`
  (`robustnessPaper_complement_counterexample`, `robustnessPaper_complement_repaired`).
- `main.tex:149` writes `+ k_B^2` instead of `- k_B^2`
  (`secDegVariance_line149_sign_counterexample`).
- `main.tex:130, 136, 142` omit `1 / N_s` in `ΔP` relative to network-averaged `Pr(extinct | φ)`.
-/

public section

namespace Papers.arxiv_2306_15428

open Finset

section Section2

variable {α β : Type*} [Fintype α] [DecidableEq α]

/-- Exact probability that secondary species `b` has remaining degree `k_b - j` after `φ`
uniformly random primary extinctions (`\label{eq:degree_k}`, `main.tex:74-80`). -/
theorem extinct_degree_prob_eq_hypergeometric (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (φ : ℕ) (b : β) {j : ℕ} (hj : j ≤ secDeg G b) :
    (((Finset.univ.powersetCard φ).filter fun S : Finset α ↦
        remainingDeg G S b = secDeg G b - j).card : ℝ) / ((Fintype.card α).choose φ : ℝ) =
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) φ).real {j} := by
  have hcongr :
      ((Finset.univ.powersetCard φ).filter fun S : Finset α ↦
          remainingDeg G S b = secDeg G b - j) =
        ((Finset.univ.powersetCard φ).filter fun S : Finset α ↦
          (S ∩ botNeighborFinset G b).card = j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    have hsum := remainingDeg_add_lostNeighbors G S b
    rw [lostNeighbors_def] at hsum
    omega
  rw [hcongr, secDeg_def G b]
  exact card_powersetCard_inter_div_eq_hypergeometric (botNeighborFinset G b) φ j

/-- Disconnection probability of secondary species `b` under threshold `thresh b` as a sum of
hypergeometric point masses (`\label{eq:dis_rand}`, `main.tex:84-86`). -/
theorem extinctProb_eq_sum_hypergeometric (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) (b : β) :
    extinctProb G thresh φ b = ∑ j ∈ Finset.Icc (thresh b) (secDeg G b),
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) φ).real {j} := by
  rw [extinctProb_def]
  have hpart :
      extinctSubsets G thresh φ b = (Finset.Icc (thresh b) (secDeg G b)).biUnion fun j ↦
        (Finset.univ.powersetCard φ).filter fun S : Finset α ↦
          (S ∩ botNeighborFinset G b).card = j := by
    ext S
    simp only [mem_extinctSubsets, isExtinctUnder_iff, lostNeighbors_def, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hS, hj⟩
      refine ⟨(S ∩ botNeighborFinset G b).card, ⟨hj, ?_⟩, hS, rfl⟩
      rw [secDeg_def]
      exact Finset.card_le_card Finset.inter_subset_right
    · rintro ⟨j, ⟨hj₁, _⟩, hS, rfl⟩
      exact ⟨hS, hj₁⟩
  rw [hpart, Finset.card_biUnion]
  · simp only [Nat.cast_sum, Finset.sum_div, secDeg_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact card_powersetCard_inter_div_eq_hypergeometric (botNeighborFinset G b) φ j
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

/-- Closed-form disconnection probability when extinction requires losing all `secDeg G b`
neighbors (`thresh = secDeg G`). -/
theorem extinctProb_fullLoss_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (φ : ℕ) (b : β) :
    extinctProb G (secDeg G) φ b =
      if secDeg G b ≤ φ then
        ((Fintype.card α - secDeg G b).choose (φ - secDeg G b) : ℝ) /
          ((Fintype.card α).choose φ : ℝ)
      else 0 := by
  rw [extinctProb_eq_sum_hypergeometric, Finset.Icc_self, Finset.sum_singleton]
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton (secDeg_le_card G b)]
  by_cases h : secDeg G b ≤ φ <;> simp [h]

/-- Average secondary extinction probability expressed over the empirical secondary degree
distribution `degDist G` (`\label{eq:ave_dis}`, `main.tex:90-92`). -/
theorem avgExtinctProb_eq_degDist_sum [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (f : ℕ → ℕ) (φ : ℕ) :
    avgExtinctProb G (fun b ↦ f (secDeg G b)) φ =
      ∑ k ∈ Finset.range (Fintype.card α + 1), degDist G k *
        ∑ j ∈ Finset.Icc (f k) k,
          (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) k φ).real {j} := by
  classical
  let tail (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc (f k) k,
    (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) k φ).real {j}
  have hfiber :
      ∑ b : β, extinctProb G (fun b ↦ f (secDeg G b)) φ b =
        ∑ k ∈ Finset.range (Fintype.card α + 1),
          ((Finset.univ.filter fun b : β ↦ secDeg G b = k).card : ℝ) * tail k := by
    have hfun : ∀ b : β, extinctProb G (fun b ↦ f (secDeg G b)) φ b = tail (secDeg G b) := by
      intro b
      exact extinctProb_eq_sum_hypergeometric G (fun b ↦ f (secDeg G b)) φ b
    simp_rw [hfun]
    have hpart : (Finset.univ : Finset β) = (Finset.range (Fintype.card α + 1)).biUnion
        fun k ↦ Finset.univ.filter fun b : β ↦ secDeg G b = k := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, exists_eq_right', true_iff]
      exact Nat.lt_succ_of_le (secDeg_le_card G b)
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_congr rfl fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [hb]]
      simp
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro b h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  rw [avgExtinctProb_def, hfiber, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degDist_def, mul_div_right_comm]

/-- Counterexample showing `\label{eq:rob_eq}` (`main.tex:67`) is incompatible with the
`1 - (1 / N_p) ∑ Pr(extinct | φ)` formula in `main.tex:97` (`K_{1,1}` gives `1 ≠ 0`). -/
theorem robustnessPaper_complement_counterexample :
    let G : BipartiteGraph (Fin 1) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
    robustnessPaper G (secDeg G) ≠
      1 - (∑ φ ∈ Finset.range 2, avgExtinctProb G (secDeg G) φ) / 1 := by
  let G : BipartiteGraph (Fin 1) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
  have hdeg : ∀ b : Fin 1, secDeg G b = 1 := fun b ↦ by
    fin_cases b
    rw [secDeg_def, botNeighborFinset_def]
    decide
  have he0 : avgExtinctProb G (secDeg G) 0 = 0 := by
    rw [avgExtinctProb_def]
    simp [extinctProb_fullLoss_eq, hdeg]
  have he1 : avgExtinctProb G (secDeg G) 1 = 1 := by
    rw [avgExtinctProb_def]
    simp [extinctProb_fullLoss_eq, hdeg]
  have hrob : robustnessPaper G (secDeg G) = 1 := by
    rw [robustnessPaper_def, robustnessPaperOfCurve_def, Fintype.card_fin]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_one,
      div_one]
    rw [avgSurviveProb_eq_one_sub, avgSurviveProb_eq_one_sub, he0, he1]
    norm_num
  change robustnessPaper G (secDeg G) ≠
    1 - (∑ φ ∈ Finset.range 2, avgExtinctProb G (secDeg G) φ) / 1
  rw [hrob]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, he0, he1]
  norm_num

/-- Repaired complement identity for `robustnessPaper`, accounting for the `N_p + 1` summands in
`\label{eq:rob_eq}` (`main.tex:67` vs. `main.tex:97`). -/
theorem robustnessPaper_complement_repaired [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (thresh : β → ℕ) :
    robustnessPaper G thresh =
      ((Fintype.card α : ℝ) + 1) / (Fintype.card α : ℝ) -
        (∑ φ ∈ Finset.range (Fintype.card α + 1), avgExtinctProb G thresh φ) /
          (Fintype.card α : ℝ) := by
  rw [robustnessPaper_def, robustnessPaperOfCurve_def]
  simp_rw [avgSurviveProb_eq_one_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, sub_div]
  simp

/-- Exact `1 - ...` complement identity for the `(N_p + 1)`-normalized mean robustness. -/
theorem robustnessMean_complement [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (thresh : β → ℕ) :
    robustnessMean G thresh =
      1 - (∑ φ ∈ Finset.range (Fintype.card α + 1), avgExtinctProb G thresh φ) /
        ((Fintype.card α : ℝ) + 1) := by
  rw [robustnessMean_def, robustnessMeanOfCurve_def]
  simp_rw [avgSurviveProb_eq_one_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, sub_div]
  have hpos : (Fintype.card α : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one, div_self hpos]

/-- Exact `1 - ...` complement identity for trapezoidal area robustness (`main.tex:97`). -/
theorem robustnessTrap_complement [Fintype β] [Nonempty α] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (thresh : β → ℕ) :
    robustnessTrap G thresh =
      1 - ((avgExtinctProb G thresh 0 + avgExtinctProb G thresh (Fintype.card α)) / 2 +
          ∑ φ ∈ Finset.Ico 1 (Fintype.card α), avgExtinctProb G thresh φ) /
        (Fintype.card α : ℝ) := by
  rw [robustnessTrap_def, robustnessTrapOfCurve_def]
  simp_rw [avgSurviveProb_eq_one_sub]
  have hcard : 1 ≤ Fintype.card α := Fintype.card_pos
  have hIco : (Finset.Ico 1 (Fintype.card α)).card = Fintype.card α - 1 := Nat.card_Ico 1 _
  have hsum :
      ((1 - avgExtinctProb G thresh 0 + (1 - avgExtinctProb G thresh (Fintype.card α))) / 2 +
          ∑ φ ∈ Finset.Ico 1 (Fintype.card α), (1 - avgExtinctProb G thresh φ)) =
        (Fintype.card α : ℝ) -
          ((avgExtinctProb G thresh 0 + avgExtinctProb G thresh (Fintype.card α)) / 2 +
            ∑ φ ∈ Finset.Ico 1 (Fintype.card α), avgExtinctProb G thresh φ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hIco, nsmul_eq_mul, mul_one, Nat.cast_sub hcard,
      Nat.cast_one]
    ring
  rw [hsum, sub_div, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end Section2

section Rewiring

variable {α β : Type*}

/-- Rewire a single edge from `(p, a₂)` to `(p, a₁)` (`main.tex:125-130`). -/
def rewireEdge (G : BipartiteGraph α β) (p : α) (a₁ a₂ : β) : BipartiteGraph α β :=
  BipartiteGraph.ofAdj fun x y ↦ (x = p ∧ y = a₁) ∨ (G.Adj x y ∧ ¬(x = p ∧ y = a₂))

/-- Decidable adjacency for `rewireEdge G p a₁ a₂`. -/
instance instDecidableRelRewireEdge [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (p : α) (a₁ a₂ : β) :
    DecidableRel (rewireEdge G p a₁ a₂).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((x = p ∧ y = a₁) ∨ (G.Adj x y ∧ ¬(x = p ∧ y = a₂))))

/-- Adjacency characterization for `rewireEdge`. -/
@[simp, grind =] theorem rewireEdge_adj (G : BipartiteGraph α β) (p : α) (a₁ a₂ : β)
    (x : α) (y : β) :
    (rewireEdge G p a₁ a₂).Adj x y ↔
      (x = p ∧ y = a₁) ∨ (G.Adj x y ∧ ¬(x = p ∧ y = a₂)) := Iff.rfl

/-- Whenever `secDeg G a₁ + 1 < secDeg G a₂`, there exists a primary neighbor `p` of `a₂`
that is not adjacent to `a₁`. -/
theorem exists_rewire_witness [Fintype α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    {a₁ a₂ : β} (hk : secDeg G a₁ + 1 < secDeg G a₂) :
    ∃ p : α, G.Adj p a₂ ∧ ¬G.Adj p a₁ := by
  have hcard : (botNeighborFinset G a₁).card < (botNeighborFinset G a₂).card := by
    rw [← secDeg_def, ← secDeg_def]; omega
  have hnsub : ¬botNeighborFinset G a₂ ⊆ botNeighborFinset G a₁ := fun h ↦
    Nat.not_lt_of_ge (Finset.card_le_card h) hcard
  obtain ⟨p, hp₂, hp₁⟩ := Finset.not_subset.mp hnsub
  exact ⟨p, (mem_botNeighborFinset G a₂ p).mp hp₂,
    fun h ↦ hp₁ ((mem_botNeighborFinset G a₁ p).mpr h)⟩

section DegreePreservation

variable [Fintype α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
  {p : α} {a₁ a₂ : β} [DecidableRel (rewireEdge G p a₁ a₂).Adj]

private lemma botNeighborFinset_rewireEdge_add [DecidableEq α] (hadd : ¬G.Adj p a₁) :
    botNeighborFinset (rewireEdge G p a₁ a₂) a₁ = insert p (botNeighborFinset G a₁) := by
  ext x
  simp only [mem_botNeighborFinset, rewireEdge_adj, Finset.mem_insert]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨hx, _⟩)
    · exact Or.inl rfl
    · exact Or.inr hx
  · rintro (rfl | hx)
    · exact Or.inl ⟨rfl, trivial⟩
    · refine Or.inr ⟨hx, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hadd hx

private lemma botNeighborFinset_rewireEdge_sub [DecidableEq α] (hne : a₁ ≠ a₂) :
    botNeighborFinset (rewireEdge G p a₁ a₂) a₂ = (botNeighborFinset G a₂).erase p := by
  ext x
  simp only [mem_botNeighborFinset, rewireEdge_adj, Finset.mem_erase]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨hx, hnot⟩)
    · exact absurd h.symm hne
    · refine ⟨fun hx' ↦ hnot ⟨hx', trivial⟩, hx⟩
  · rintro ⟨hxne, hx⟩
    exact Or.inr ⟨hx, fun h ↦ hxne h.1⟩

private lemma botNeighborFinset_rewireEdge_ne {b : β} (hb₁ : b ≠ a₁) (hb₂ : b ≠ a₂) :
    botNeighborFinset (rewireEdge G p a₁ a₂) b = botNeighborFinset G b := by
  ext x
  simp only [mem_botNeighborFinset, rewireEdge_adj]
  constructor
  · rintro (⟨_, h⟩ | ⟨hx, _⟩)
    · exact absurd h hb₁
    · exact hx
  · intro hx
    exact Or.inr ⟨hx, fun h ↦ hb₂ h.2⟩

/-- Rewiring `(p, a₂)` to `(p, a₁)` increases the secondary degree of `a₁` by `1`. -/
theorem secDeg_rewireEdge_add (hadd : ¬G.Adj p a₁) :
    secDeg (rewireEdge G p a₁ a₂) a₁ = secDeg G a₁ + 1 := by
  classical
  rw [secDeg_def, secDeg_def, botNeighborFinset_rewireEdge_add G hadd,
    Finset.card_insert_of_notMem]
  simpa [mem_botNeighborFinset] using hadd

/-- Rewiring `(p, a₂)` to `(p, a₁)` decreases the secondary degree of `a₂` by `1`. -/
theorem secDeg_rewireEdge_sub (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂) :
    secDeg (rewireEdge G p a₁ a₂) a₂ = secDeg G a₂ - 1 := by
  classical
  have hne : a₁ ≠ a₂ := fun h ↦ hadd (h ▸ hsub)
  rw [secDeg_def, secDeg_def, botNeighborFinset_rewireEdge_sub G hne, Finset.card_erase_of_mem]
  simpa [mem_botNeighborFinset] using hsub

/-- Rewiring `(p, a₂)` to `(p, a₁)` leaves all other secondary degrees unchanged. -/
theorem secDeg_rewireEdge_ne {b : β} (hb₁ : b ≠ a₁) (hb₂ : b ≠ a₂) :
    secDeg (rewireEdge G p a₁ a₂) b = secDeg G b := by
  rw [secDeg_def, secDeg_def, botNeighborFinset_rewireEdge_ne G hb₁ hb₂]

private lemma sum_univ_two_split {β M : Type*} [Fintype β] [DecidableEq β]
    [AddCommMonoid M] {a₁ a₂ : β} (hne : a₁ ≠ a₂) (f : β → M) :
    ∑ b : β, f b = f a₁ + f a₂ + ∑ b ∈ (Finset.univ.erase a₁).erase a₂, f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₁)]
  have ha₂ : a₂ ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a₁) f ha₂, add_assoc]

/-- Rewiring `(p, a₂)` to `(p, a₁)` preserves total interaction count `E`. -/
theorem totalEdges_rewireEdge [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂) :
    totalEdges (rewireEdge G p a₁ a₂) = totalEdges G := by
  classical
  have hne : a₁ ≠ a₂ := fun h ↦ hadd (h ▸ hsub)
  have hpos : 1 ≤ secDeg G a₂ := by
    rw [secDeg_def, Finset.one_le_card]
    exact ⟨p, (mem_botNeighborFinset G a₂ p).mpr hsub⟩
  rw [← sum_secDeg_eq_totalEdges, ← sum_secDeg_eq_totalEdges]
  rw [sum_univ_two_split hne, sum_univ_two_split hne]
  rw [secDeg_rewireEdge_add G hadd, secDeg_rewireEdge_sub G hadd hsub]
  have hrest :
      ∑ b ∈ (Finset.univ.erase a₁).erase a₂, secDeg (rewireEdge G p a₁ a₂) b =
        ∑ b ∈ (Finset.univ.erase a₁).erase a₂, secDeg G b := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb₂ : b ≠ a₂ := (Finset.mem_erase.mp hb).1
    have hb₁ : b ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    exact secDeg_rewireEdge_ne G hb₁ hb₂
  rw [hrest]
  omega

/-- Rewiring `(p, a₂)` to `(p, a₁)` preserves mean secondary species degree. -/
theorem secDegMean_rewireEdge [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂) :
    secDegMean (rewireEdge G p a₁ a₂) = secDegMean G := by
  rw [secDegMean_eq_totalEdges_div, secDegMean_eq_totalEdges_div,
    totalEdges_rewireEdge G hadd hsub]

private lemma fullLoss_step_diff {N k φ : ℕ} (hk : k < N) :
    (if k + 1 ≤ φ then ((N - (k + 1)).choose (φ - (k + 1)) : ℝ) / (N.choose φ : ℝ) else 0) -
      (if k ≤ φ then ((N - k).choose (φ - k) : ℝ) / (N.choose φ : ℝ) else 0) =
      if k ≤ φ then -((N - (k + 1)).choose (φ - k) : ℝ) / (N.choose φ : ℝ) else 0 := by
  by_cases hkφ : k ≤ φ
  · by_cases hk1φ : k + 1 ≤ φ
    · simp only [hkφ, hk1φ, ↓reduceIte]
      have hN : N - k = (N - (k + 1)) + 1 := by omega
      have hφ : φ - k = (φ - (k + 1)) + 1 := by omega
      rw [hN, hφ, Nat.choose_succ_succ, Nat.cast_add]
      ring
    · have hEq : φ = k := by omega
      subst hEq
      simp [Nat.choose_zero_right]
      ring
  · have hnot : ¬k + 1 ≤ φ := by omega
    simp [hkφ, hnot]

section ExtinctionMonotonicity

variable [DecidableEq α]

/-- Exact change in average extinction probability under rewiring `(p, a₂)` to `(p, a₁)` via
Pascal's identity (`main.tex:128-137`, Eq. (7)-(8), with `ℕ` subtraction guards). -/
theorem avgExtinctProb_rewireEdge_sub [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (φ : ℕ) :
    avgExtinctProb (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) φ -
        avgExtinctProb G (secDeg G) φ =
      (1 / (Fintype.card β : ℝ)) *
        (((if secDeg G a₂ - 1 ≤ φ then
            ((Fintype.card α - secDeg G a₂).choose (φ - (secDeg G a₂ - 1)) : ℝ)
          else 0) -
          (if secDeg G a₁ ≤ φ then
            ((Fintype.card α - (secDeg G a₁ + 1)).choose (φ - secDeg G a₁) : ℝ)
          else 0)) / ((Fintype.card α).choose φ : ℝ)) := by
  classical
  have hne : a₁ ≠ a₂ := fun h ↦ hadd (h ▸ hsub)
  have hk₁lt : secDeg G a₁ < Fintype.card α := by
    rw [secDeg_def]
    have hssu : botNeighborFinset G a₁ ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun h ↦ hadd ?_⟩
      have hp : p ∈ botNeighborFinset G a₁ := h.symm ▸ Finset.mem_univ p
      exact (mem_botNeighborFinset G a₁ p).mp hp
    simpa using Finset.card_lt_card hssu
  have hk₂pos : 1 ≤ secDeg G a₂ := by
    rw [secDeg_def, Finset.one_le_card]
    exact ⟨p, (mem_botNeighborFinset G a₂ p).mpr hsub⟩
  have hk₂le : secDeg G a₂ ≤ Fintype.card α := secDeg_le_card G a₂
  let G' := rewireEdge G p a₁ a₂
  have hsum_diff :
      ∑ b : β, extinctProb G' (secDeg G') φ b - ∑ b : β, extinctProb G (secDeg G) φ b =
        (extinctProb G' (secDeg G') φ a₁ - extinctProb G (secDeg G) φ a₁) +
          (extinctProb G' (secDeg G') φ a₂ - extinctProb G (secDeg G) φ a₂) := by
    rw [sum_univ_two_split hne, sum_univ_two_split hne]
    have hrest :
        ∑ b ∈ (Finset.univ.erase a₁).erase a₂, extinctProb G' (secDeg G') φ b =
          ∑ b ∈ (Finset.univ.erase a₁).erase a₂, extinctProb G (secDeg G) φ b := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb₂ : b ≠ a₂ := (Finset.mem_erase.mp hb).1
      have hb₁ : b ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      rw [extinctProb_fullLoss_eq, extinctProb_fullLoss_eq, secDeg_rewireEdge_ne G hb₁ hb₂]
    rw [hrest]
    ring
  have hd₁ :
      extinctProb G' (secDeg G') φ a₁ - extinctProb G (secDeg G) φ a₁ =
        if secDeg G a₁ ≤ φ then
          -((Fintype.card α - (secDeg G a₁ + 1)).choose (φ - secDeg G a₁) : ℝ) /
            ((Fintype.card α).choose φ : ℝ)
        else 0 := by
    rw [extinctProb_fullLoss_eq, extinctProb_fullLoss_eq, secDeg_rewireEdge_add G hadd]
    exact fullLoss_step_diff hk₁lt
  have hd₂ :
      extinctProb G' (secDeg G') φ a₂ - extinctProb G (secDeg G) φ a₂ =
        if secDeg G a₂ - 1 ≤ φ then
          ((Fintype.card α - secDeg G a₂).choose (φ - (secDeg G a₂ - 1)) : ℝ) /
            ((Fintype.card α).choose φ : ℝ)
        else 0 := by
    rw [extinctProb_fullLoss_eq, extinctProb_fullLoss_eq, secDeg_rewireEdge_sub G hadd hsub]
    have hlt : secDeg G a₂ - 1 < Fintype.card α := by omega
    have hstep := fullLoss_step_diff (φ := φ) hlt
    have hadd1 : secDeg G a₂ - 1 + 1 = secDeg G a₂ := by omega
    rw [hadd1] at hstep
    by_cases hφ₂ : secDeg G a₂ - 1 ≤ φ <;>
      simp only [hφ₂, ↓reduceIte, neg_div] at hstep ⊢ <;> linarith
  rw [avgExtinctProb_def, avgExtinctProb_def, ← sub_div, hsum_diff, hd₁, hd₂]
  split_ifs <;> ring

private lemma prod_Ico_sub_mul_factorial {M a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    (∏ k ∈ Finset.Ico a b, (M - k)) * (M - b).factorial = (M - a).factorial := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hbM : b ≤ M := Nat.le_of_succ_le hb
    rw [Finset.prod_Ico_succ_top hab, mul_assoc]
    have hfac : (M - b) * (M - (b + 1)).factorial = (M - b).factorial := by
      have hMb : M - b = (M - (b + 1)) + 1 := by omega
      rw [hMb, Nat.factorial_succ]
    rw [hfac, ih hbM]

/-- Eq. (9) factorial-product representation (`main.tex:142`) of the rewiring binomial
difference when `k₂ - 1 ≤ φ < N_p` and `k₁ + 1 ≤ k₂`. -/
theorem rewire_choose_diff_eq_factorial_prod {N_p φ k₁ k₂ : ℕ}
    (hk : k₁ + 1 ≤ k₂) (hφl : k₂ - 1 ≤ φ) (hφu : φ < N_p) :
    ((N_p - k₂).choose (φ - (k₂ - 1)) : ℝ) - ((N_p - (k₁ + 1)).choose (φ - k₁) : ℝ) =
      (((N_p - k₂).factorial : ℝ) /
          (((φ - k₁).factorial : ℝ) * ((N_p - φ - 1).factorial : ℝ))) *
        ((∏ k ∈ Finset.Icc (k₁ + 1) (k₂ - 1), ((φ : ℝ) - ((k : ℝ) - 1))) -
          (∏ k ∈ Finset.Icc (k₁ + 1) (k₂ - 1), ((N_p : ℝ) - (k : ℝ)))) := by
  have hk₂pos : 1 ≤ k₂ := by omega
  have hIcc : Finset.Icc (k₁ + 1) (k₂ - 1) = Finset.Ico (k₁ + 1) k₂ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc]
  have hNprodNat :
      (∏ k ∈ Finset.Ico (k₁ + 1) k₂, (N_p - k)) * (N_p - k₂).factorial =
        (N_p - (k₁ + 1)).factorial :=
    prod_Ico_sub_mul_factorial hk (by omega)
  have hNprod :
      (∏ k ∈ Finset.Ico (k₁ + 1) k₂, ((N_p : ℝ) - (k : ℝ))) * ((N_p - k₂).factorial : ℝ) =
        ((N_p - (k₁ + 1)).factorial : ℝ) := by
    have hcast :
        ∏ k ∈ Finset.Ico (k₁ + 1) k₂, ((N_p : ℝ) - (k : ℝ)) =
          ((∏ k ∈ Finset.Ico (k₁ + 1) k₂, (N_p - k) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun k hkmem ↦ ?_
      have hkN : k ≤ N_p := by
        have := (Finset.mem_Ico.mp hkmem).2
        omega
      rw [Nat.cast_sub hkN]
    rw [hcast, ← Nat.cast_mul, hNprodNat]
  have hφshift :
      ∏ k ∈ Finset.Ico (k₁ + 1) k₂, ((φ : ℝ) - ((k : ℝ) - 1)) =
        ∏ m ∈ Finset.Ico k₁ (k₂ - 1), ((φ : ℝ) - (m : ℝ)) := by
    refine Finset.prod_nbij' (fun k ↦ k - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hkmem
      simp only [Finset.mem_Ico] at hkmem ⊢
      omega
    · intro m hmmem
      simp only [Finset.mem_Ico] at hmmem ⊢
      omega
    · intro k hkmem
      simp only [Finset.mem_Ico] at hkmem
      omega
    · intro m _
      omega
    · intro k hkmem
      have hk1 : 1 ≤ k := by
        simp only [Finset.mem_Ico] at hkmem
        omega
      rw [Nat.cast_sub hk1, Nat.cast_one]
  have hφprodNat :
      (∏ m ∈ Finset.Ico k₁ (k₂ - 1), (φ - m)) * (φ - (k₂ - 1)).factorial =
        (φ - k₁).factorial :=
    prod_Ico_sub_mul_factorial (by omega) hφl
  have hφprod :
      (∏ k ∈ Finset.Ico (k₁ + 1) k₂, ((φ : ℝ) - ((k : ℝ) - 1))) *
          ((φ - (k₂ - 1)).factorial : ℝ) =
        ((φ - k₁).factorial : ℝ) := by
    rw [hφshift]
    have hcast :
        ∏ m ∈ Finset.Ico k₁ (k₂ - 1), ((φ : ℝ) - (m : ℝ)) =
          ((∏ m ∈ Finset.Ico k₁ (k₂ - 1), (φ - m) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun m hmmem ↦ ?_
      have hmφ : m ≤ φ := by
        have := (Finset.mem_Ico.mp hmmem).2
        omega
      rw [Nat.cast_sub hmφ]
    rw [hcast, ← Nat.cast_mul, hφprodNat]
  have hb₁ : φ - k₁ ≤ N_p - (k₁ + 1) := by omega
  have hb₂ : φ - (k₂ - 1) ≤ N_p - k₂ := by omega
  have hd₁ : N_p - (k₁ + 1) - (φ - k₁) = N_p - φ - 1 := by omega
  have hd₂ : N_p - k₂ - (φ - (k₂ - 1)) = N_p - φ - 1 := by omega
  have hc₁ :
      ((N_p - (k₁ + 1)).choose (φ - k₁) : ℝ) * ((φ - k₁).factorial : ℝ) *
          ((N_p - φ - 1).factorial : ℝ) =
        ((N_p - (k₁ + 1)).factorial : ℝ) := by
    exact_mod_cast (hd₁ ▸ Nat.choose_mul_factorial_mul_factorial hb₁)
  have hc₂ :
      ((N_p - k₂).choose (φ - (k₂ - 1)) : ℝ) * ((φ - (k₂ - 1)).factorial : ℝ) *
          ((N_p - φ - 1).factorial : ℝ) =
        ((N_p - k₂).factorial : ℝ) := by
    exact_mod_cast (hd₂ ▸ Nat.choose_mul_factorial_mul_factorial hb₂)
  have hf₁ : ((φ - k₁).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf₂ : ((φ - (k₂ - 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf₃ : ((N_p - φ - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc₁' : ((N_p - (k₁ + 1)).choose (φ - k₁) : ℝ) =
      ((N_p - (k₁ + 1)).factorial : ℝ) /
        (((φ - k₁).factorial : ℝ) * ((N_p - φ - 1).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hf₁ hf₃)]
    linarith [hc₁]
  have hc₂' : ((N_p - k₂).choose (φ - (k₂ - 1)) : ℝ) =
      ((N_p - k₂).factorial : ℝ) /
        (((φ - (k₂ - 1)).factorial : ℝ) * ((N_p - φ - 1).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hf₂ hf₃)]
    linarith [hc₂]
  rw [hc₁', hc₂']
  have h1 :
      (((N_p - k₂).factorial : ℝ) /
          (((φ - (k₂ - 1)).factorial : ℝ) * ((N_p - φ - 1).factorial : ℝ))) =
        (((N_p - k₂).factorial : ℝ) /
            (((φ - k₁).factorial : ℝ) * ((N_p - φ - 1).factorial : ℝ))) *
          (∏ k ∈ Finset.Ico (k₁ + 1) k₂, ((φ : ℝ) - ((k : ℝ) - 1))) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hf₂ hf₃) (mul_ne_zero hf₁ hf₃), ← hφprod]
    ring
  have h2 :
      (((N_p - (k₁ + 1)).factorial : ℝ) /
          (((φ - k₁).factorial : ℝ) * ((N_p - φ - 1).factorial : ℝ))) =
        (((N_p - k₂).factorial : ℝ) /
            (((φ - k₁).factorial : ℝ) * ((N_p - φ - 1).factorial : ℝ))) *
          (∏ k ∈ Finset.Ico (k₁ + 1) k₂, ((N_p : ℝ) - (k : ℝ))) := by
    rw [div_mul_eq_mul_div, mul_comm ((N_p - k₂).factorial : ℝ) _, hNprod]
  rw [h1, h2, mul_sub]

/-- Rewiring `(p, a₂)` to `(p, a₁)` when `secDeg G a₁ + 1 < secDeg G a₂` never increases
average secondary extinction probability (`main.tex:145`). -/
theorem avgExtinctProb_rewireEdge_le [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (hk : secDeg G a₁ + 1 < secDeg G a₂) (φ : ℕ) :
    avgExtinctProb (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) φ ≤
      avgExtinctProb G (secDeg G) φ := by
  rw [← sub_nonpos, avgExtinctProb_rewireEdge_sub G hadd hsub φ]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hk₂le : secDeg G a₂ ≤ Fintype.card α := secDeg_le_card G a₂
  by_cases hφu : φ < Fintype.card α
  · by_cases hφl : secDeg G a₂ - 1 ≤ φ
    · have hk₁φ : secDeg G a₁ ≤ φ := by omega
      simp only [hφl, hk₁φ, ↓reduceIte]
      rw [rewire_choose_diff_eq_factorial_prod (by omega) hφl hφu]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ?_)
      refine Finset.prod_le_prod₀ (fun k hkmem ↦ ?_) (fun k hkmem ↦ ?_)
      · have hle : k ≤ φ := by
          have := (Finset.mem_Icc.mp hkmem).2
          omega
        have hk1 : 1 ≤ k := by
          have := (Finset.mem_Icc.mp hkmem).1
          omega
        have hle' : ((k : ℝ) - 1) ≤ (φ : ℝ) := by
          have : k - 1 ≤ φ := by omega
          have := Nat.cast_le (α := ℝ).mpr this
          rwa [Nat.cast_sub hk1, Nat.cast_one] at this
        linarith
      · have hlt : (φ : ℝ) + 1 ≤ (Fintype.card α : ℝ) := by exact_mod_cast hφu
        linarith
    · simp only [hφl, ↓reduceIte, zero_sub]
      exact neg_nonpos.mpr (by split_ifs <;> positivity)
  · by_cases hφeq : φ = Fintype.card α
    · subst hφeq
      have h1 : Fintype.card α - secDeg G a₂ < Fintype.card α - (secDeg G a₂ - 1) := by
        have : 1 ≤ secDeg G a₂ := by omega
        omega
      have h2 : Fintype.card α - (secDeg G a₁ + 1) < Fintype.card α - secDeg G a₁ := by
        have : secDeg G a₁ < Fintype.card α := by omega
        omega
      simp only [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, Nat.cast_zero,
        ite_self, sub_self, le_refl]
    · have hgt : Fintype.card α < φ := by omega
      have h1 : Fintype.card α - secDeg G a₂ < φ - (secDeg G a₂ - 1) := by omega
      have h2 : Fintype.card α - (secDeg G a₁ + 1) < φ - secDeg G a₁ := by omega
      simp only [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, Nat.cast_zero,
        ite_self, sub_self, le_refl]

/-- Rewiring `(p, a₂)` to `(p, a₁)` with `secDeg G a₁ + 1 < secDeg G a₂` strictly reduces
average extinction probability whenever `secDeg G a₁ ≤ φ` and `φ + 1 < Fintype.card α`. -/
theorem avgExtinctProb_rewireEdge_lt [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (hk : secDeg G a₁ + 1 < secDeg G a₂) {φ : ℕ}
    (hφl : secDeg G a₁ ≤ φ) (hφu : φ + 1 < Fintype.card α) :
    avgExtinctProb (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) φ <
      avgExtinctProb G (secDeg G) φ := by
  rw [← sub_neg, avgExtinctProb_rewireEdge_sub G hadd hsub φ]
  have hβ : (0 : ℝ) < 1 / (Fintype.card β : ℝ) := by
    have : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨a₁⟩
    positivity
  have hC : (0 : ℝ) < ((Fintype.card α).choose φ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine mul_neg_of_pos_of_neg hβ (div_neg_of_neg_of_pos ?_ hC)
  by_cases hφ₂ : secDeg G a₂ - 1 ≤ φ
  · simp only [hφ₂, hφl, ↓reduceIte]
    rw [rewire_choose_diff_eq_factorial_prod (by omega) hφ₂ (by omega)]
    have hfac : (0 : ℝ) < ((Fintype.card α - secDeg G a₂).factorial : ℝ) /
        (((φ - secDeg G a₁).factorial : ℝ) * ((Fintype.card α - φ - 1).factorial : ℝ)) := by
      have : ∀ n : ℕ, (0 : ℝ) < (n.factorial : ℝ) := fun n ↦ Nat.cast_pos.mpr (Nat.factorial_pos n)
      positivity
    refine mul_neg_of_pos_of_neg hfac (sub_neg.mpr ?_)
    have hne : (Finset.Icc (secDeg G a₁ + 1) (secDeg G a₂ - 1)).Nonempty :=
      ⟨secDeg G a₁ + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    refine Finset.prod_lt_prod_of_nonempty₀ (fun k hkmem ↦ ?_) (fun k hkmem ↦ ?_) hne
    · have hk_le : k ≤ φ := by
        have := (Finset.mem_Icc.mp hkmem).2
        omega
      have hk1 : 1 ≤ k := by
        have := (Finset.mem_Icc.mp hkmem).1
        omega
      have hlt' : ((k : ℝ) - 1) < (φ : ℝ) := by
        have : k - 1 < φ := by omega
        have := Nat.cast_lt (α := ℝ).mpr this
        rwa [Nat.cast_sub hk1, Nat.cast_one] at this
      linarith
    · have hlt : (φ : ℝ) + 1 < (Fintype.card α : ℝ) := by exact_mod_cast hφu
      linarith
  · simp only [hφ₂, hφl, ↓reduceIte, zero_sub, neg_lt_zero]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

/-- Rewiring `(p, a₂)` to `(p, a₁)` with `secDeg G a₁ + 1 < secDeg G a₂` strictly increases
the average survival probability for `secDeg G a₁ ≤ φ` and `φ + 1 < Fintype.card α`. -/
private lemma avgSurviveProb_rewireEdge_lt [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (hk : secDeg G a₁ + 1 < secDeg G a₂) {φ : ℕ}
    (hφl : secDeg G a₁ ≤ φ) (hφu : φ + 1 < Fintype.card α) :
    avgSurviveProb G (secDeg G) φ <
      avgSurviveProb (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) φ := by
  have : Nonempty β := ⟨a₁⟩
  rw [avgSurviveProb_eq_one_sub, avgSurviveProb_eq_one_sub]
  linarith [avgExtinctProb_rewireEdge_lt G hadd hsub hk hφl hφu]

/-- Rewiring `(p, a₂)` to `(p, a₁)` with `secDeg G a₁ + 1 < secDeg G a₂` never decreases
`robustnessPaper`. -/
theorem robustnessPaper_le_rewireEdge [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (hk : secDeg G a₁ + 1 < secDeg G a₂) :
    robustnessPaper G (secDeg G) ≤
      robustnessPaper (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) := by
  have : Nonempty β := ⟨a₁⟩
  rw [robustnessPaper_def, robustnessPaper_def]
  refine robustnessPaperOfCurve_mono fun φ _ ↦ ?_
  rw [avgSurviveProb_eq_one_sub, avgSurviveProb_eq_one_sub]
  linarith [avgExtinctProb_rewireEdge_le G hadd hsub hk φ]

/-- Rewiring `(p, a₂)` to `(p, a₁)` with `secDeg G a₁ + 1 < secDeg G a₂` strictly increases
`robustnessPaper`. -/
theorem robustnessPaper_lt_rewireEdge [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (hk : secDeg G a₁ + 1 < secDeg G a₂) :
    robustnessPaper G (secDeg G) <
      robustnessPaper (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) := by
  have : Nonempty β := ⟨a₁⟩
  have hk₂le : secDeg G a₂ ≤ Fintype.card α := secDeg_le_card G a₂
  have hNp : (0 : ℝ) < (Fintype.card α : ℝ) := by
    have : 2 ≤ Fintype.card α := by omega
    positivity
  rw [robustnessPaper_def, robustnessPaperOfCurve_def, robustnessPaper_def,
    robustnessPaperOfCurve_def]
  refine div_lt_div_of_pos_right ?_ hNp
  refine Finset.sum_lt_sum (fun φ _ ↦ ?_) ⟨secDeg G a₁, Finset.mem_range.mpr (by omega), ?_⟩
  · rw [avgSurviveProb_eq_one_sub, avgSurviveProb_eq_one_sub]
    linarith [avgExtinctProb_rewireEdge_le G hadd hsub hk φ]
  · exact avgSurviveProb_rewireEdge_lt G hadd hsub hk le_rfl (by omega)

/-- Rewiring `(p, a₂)` to `(p, a₁)` with `secDeg G a₁ + 1 < secDeg G a₂` never decreases
`robustnessMean`. -/
theorem robustnessMean_le_rewireEdge [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (hk : secDeg G a₁ + 1 < secDeg G a₂) :
    robustnessMean G (secDeg G) ≤
      robustnessMean (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) := by
  have : Nonempty β := ⟨a₁⟩
  rw [robustnessMean_def, robustnessMean_def]
  refine robustnessMeanOfCurve_mono fun φ _ ↦ ?_
  rw [avgSurviveProb_eq_one_sub, avgSurviveProb_eq_one_sub]
  linarith [avgExtinctProb_rewireEdge_le G hadd hsub hk φ]

/-- Rewiring `(p, a₂)` to `(p, a₁)` with `secDeg G a₁ + 1 < secDeg G a₂` strictly increases
`robustnessMean`. -/
theorem robustnessMean_lt_rewireEdge [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (hk : secDeg G a₁ + 1 < secDeg G a₂) :
    robustnessMean G (secDeg G) <
      robustnessMean (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) := by
  have : Nonempty β := ⟨a₁⟩
  have hk₂le : secDeg G a₂ ≤ Fintype.card α := secDeg_le_card G a₂
  have hNp : (0 : ℝ) < (Fintype.card α : ℝ) + 1 := by positivity
  rw [robustnessMean_def, robustnessMeanOfCurve_def, robustnessMean_def,
    robustnessMeanOfCurve_def]
  refine div_lt_div_of_pos_right ?_ hNp
  refine Finset.sum_lt_sum (fun φ _ ↦ ?_) ⟨secDeg G a₁, Finset.mem_range.mpr (by omega), ?_⟩
  · rw [avgSurviveProb_eq_one_sub, avgSurviveProb_eq_one_sub]
    linarith [avgExtinctProb_rewireEdge_le G hadd hsub hk φ]
  · exact avgSurviveProb_rewireEdge_lt G hadd hsub hk le_rfl (by omega)

/-- Rewiring `(p, a₂)` to `(p, a₁)` with `secDeg G a₁ + 1 < secDeg G a₂` never decreases
`robustnessTrap`. -/
theorem robustnessTrap_le_rewireEdge [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (hk : secDeg G a₁ + 1 < secDeg G a₂) :
    robustnessTrap G (secDeg G) ≤
      robustnessTrap (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) := by
  have : Nonempty β := ⟨a₁⟩
  rw [robustnessTrap_def, robustnessTrap_def]
  refine robustnessTrapOfCurve_mono fun φ _ ↦ ?_
  rw [avgSurviveProb_eq_one_sub, avgSurviveProb_eq_one_sub]
  linarith [avgExtinctProb_rewireEdge_le G hadd hsub hk φ]

/-- Rewiring `(p, a₂)` to `(p, a₁)` with `secDeg G a₁ + 1 < secDeg G a₂` strictly increases
`robustnessTrap`. -/
theorem robustnessTrap_lt_rewireEdge [Fintype β] (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂)
    (hk : secDeg G a₁ + 1 < secDeg G a₂) :
    robustnessTrap G (secDeg G) <
      robustnessTrap (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) := by
  have : Nonempty β := ⟨a₁⟩
  have hk₂le : secDeg G a₂ ≤ Fintype.card α := secDeg_le_card G a₂
  have hNp : (0 : ℝ) < (Fintype.card α : ℝ) := by
    have : 2 ≤ Fintype.card α := by omega
    positivity
  rw [robustnessTrap_def, robustnessTrapOfCurve_def, robustnessTrap_def,
    robustnessTrapOfCurve_def]
  refine div_lt_div_of_pos_right ?_ hNp
  have hle : ∀ φ, avgSurviveProb G (secDeg G) φ ≤
      avgSurviveProb (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) φ := fun φ ↦ by
    rw [avgSurviveProb_eq_one_sub, avgSurviveProb_eq_one_sub]
    linarith [avgExtinctProb_rewireEdge_le G hadd hsub hk φ]
  have h0 := hle 0
  have hN := hle (Fintype.card α)
  have hIco : ∑ φ ∈ Finset.Ico 1 (Fintype.card α), avgSurviveProb G (secDeg G) φ ≤
      ∑ φ ∈ Finset.Ico 1 (Fintype.card α),
        avgSurviveProb (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) φ :=
    Finset.sum_le_sum fun φ _ ↦ hle φ
  by_cases hk₁0 : secDeg G a₁ = 0
  · have hlt0 : avgSurviveProb G (secDeg G) 0 <
        avgSurviveProb (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) 0 :=
      avgSurviveProb_rewireEdge_lt G hadd hsub hk (by omega) (by omega)
    linarith
  · have hltIco : ∑ φ ∈ Finset.Ico 1 (Fintype.card α), avgSurviveProb G (secDeg G) φ <
        ∑ φ ∈ Finset.Ico 1 (Fintype.card α),
          avgSurviveProb (rewireEdge G p a₁ a₂) (secDeg (rewireEdge G p a₁ a₂)) φ :=
      Finset.sum_lt_sum (fun φ _ ↦ hle φ)
        ⟨secDeg G a₁, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          avgSurviveProb_rewireEdge_lt G hadd hsub hk le_rfl (by omega)⟩
    linarith

end ExtinctionMonotonicity

end DegreePreservation

section VarianceAndOptimality

variable [Fintype α] [Fintype β]

/-- Exact change in secondary degree variance under rewiring (`main.tex:147-151`, Eq. (10)). -/
theorem secDegVariance_rewireEdge_sub (G : BipartiteGraph α β) [DecidableRel G.Adj]
    {p : α} {a₁ a₂ : β} [DecidableRel (rewireEdge G p a₁ a₂).Adj]
    (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂) :
    secDegVariance (rewireEdge G p a₁ a₂) - secDegVariance G =
      (2 / (Fintype.card β : ℝ)) * ((secDeg G a₁ : ℝ) - (secDeg G a₂ : ℝ) + 1) := by
  classical
  have : Nonempty β := ⟨a₁⟩
  have hne : a₁ ≠ a₂ := fun h ↦ hadd (h ▸ hsub)
  have hk₂pos : 1 ≤ secDeg G a₂ := by
    rw [secDeg_def, Finset.one_le_card]
    exact ⟨p, (mem_botNeighborFinset G a₂ p).mpr hsub⟩
  rw [secDegVariance_eq_secondMoment_sub_sq, secDegVariance_eq_secondMoment_sub_sq,
    secDegMean_rewireEdge G hadd hsub]
  have hsum :
      ∑ b : β, (secDeg (rewireEdge G p a₁ a₂) b : ℝ) ^ 2 - ∑ b : β, (secDeg G b : ℝ) ^ 2 =
        2 * ((secDeg G a₁ : ℝ) - (secDeg G a₂ : ℝ) + 1) := by
    rw [sum_univ_two_split hne, sum_univ_two_split hne,
      secDeg_rewireEdge_add G hadd, secDeg_rewireEdge_sub G hadd hsub]
    have hrest :
        ∑ b ∈ (Finset.univ.erase a₁).erase a₂, (secDeg (rewireEdge G p a₁ a₂) b : ℝ) ^ 2 =
          ∑ b ∈ (Finset.univ.erase a₁).erase a₂, (secDeg G b : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb₂ : b ≠ a₂ := (Finset.mem_erase.mp hb).1
      have hb₁ : b ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      rw [secDeg_rewireEdge_ne G hb₁ hb₂]
    rw [hrest, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk₂pos, Nat.cast_one]
    ring
  calc
    (∑ b : β, (secDeg (rewireEdge G p a₁ a₂) b : ℝ) ^ 2) / (Fintype.card β : ℝ) -
        secDegMean G ^ 2 -
        ((∑ b : β, (secDeg G b : ℝ) ^ 2) / (Fintype.card β : ℝ) - secDegMean G ^ 2) =
      (∑ b : β, (secDeg (rewireEdge G p a₁ a₂) b : ℝ) ^ 2 -
          ∑ b : β, (secDeg G b : ℝ) ^ 2) / (Fintype.card β : ℝ) := by ring
    _ = (2 / (Fintype.card β : ℝ)) * ((secDeg G a₁ : ℝ) - (secDeg G a₂ : ℝ) + 1) := by
      rw [hsum]; ring

/-- Rewiring `(p, a₂)` to `(p, a₁)` with `secDeg G a₁ + 1 < secDeg G a₂` strictly reduces
secondary degree variance (`main.tex:153`). -/
theorem secDegVariance_rewireEdge_lt (G : BipartiteGraph α β) [DecidableRel G.Adj]
    {p : α} {a₁ a₂ : β} [DecidableRel (rewireEdge G p a₁ a₂).Adj]
    (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂) (hk : secDeg G a₁ + 1 < secDeg G a₂) :
    secDegVariance (rewireEdge G p a₁ a₂) < secDegVariance G := by
  rw [← sub_neg, secDegVariance_rewireEdge_sub G hadd hsub]
  have hβ : (0 : ℝ) < 2 / (Fintype.card β : ℝ) := by
    have : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨a₁⟩
    positivity
  have hlt : (secDeg G a₁ : ℝ) - (secDeg G a₂ : ℝ) + 1 < 0 := by
    have : (secDeg G a₁ : ℝ) + 1 < (secDeg G a₂ : ℝ) := by exact_mod_cast hk
    linarith
  exact mul_neg_of_pos_of_neg hβ hlt

/-- Counterexample to the `+ k_B^2` sign typo in `main.tex:149` (for `k_A = 0, k_B = 2, N_s = 2`,
the actual change is `-1`, whereas `+ k_B^2` gives `+3`). -/
theorem secDegVariance_line149_sign_counterexample :
    let G : BipartiteGraph (Fin 2) (Fin 2) := BipartiteGraph.ofAdj fun _ b ↦ b = 1
    secDegVariance (rewireEdge G (0 : Fin 2) 0 1) - secDegVariance G ≠
      (1 / (Fintype.card (Fin 2) : ℝ)) *
        (((secDeg G 0 : ℝ) + 1) ^ 2 - (secDeg G 0 : ℝ) ^ 2 +
          ((secDeg G 1 : ℝ) - 1) ^ 2 + (secDeg G 1 : ℝ) ^ 2) := by
  let G : BipartiteGraph (Fin 2) (Fin 2) := BipartiteGraph.ofAdj fun _ b ↦ b = 1
  have hd0 : secDeg G 0 = 0 := by rw [secDeg_def, botNeighborFinset_def]; decide
  have hd1 : secDeg G 1 = 2 := by rw [secDeg_def, botNeighborFinset_def]; decide
  have hadd : ¬G.Adj 0 0 := by decide
  have hsub : G.Adj 0 1 := by decide
  change secDegVariance (rewireEdge G 0 0 1) - secDegVariance G ≠ _
  rw [secDegVariance_rewireEdge_sub G hadd hsub, hd0, hd1]
  norm_num

end VarianceAndOptimality

end Rewiring

end Papers.arxiv_2306_15428


