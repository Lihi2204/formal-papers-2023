module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.Lattice
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submodularity of Diversity Measures and Join-Irreducibles of `L*`

Formalization of Sections 3.2–3.3, Appendices A.2–A.5, and Appendix C of Mark de Berg,
Andrés López Martínez, and Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"*
(`arXiv:2303.07290`).

## Main definitions

* `Papers.arxiv_2303_07290.joinIrredTuple`: the canonical join-irreducible tuples
  `C(i, p) = (0_L, …, 0_L, p, …, p)` of `L*`.

## Main results

* `Papers.arxiv_2303_07290.lemma_multiplicityModular`: Lemma 3.5 (`main.tex:442-444`).
* `Papers.arxiv_2303_07290.fact_edgeUnion_sup_inf`: Fact C.1 (`main.tex:1548-1550`).
* `Papers.arxiv_2303_07290.proposition_interval`: Proposition A.2 (`main.tex:1395-1397`).
* `Papers.arxiv_2303_07290.lemma_multiplicityProperty`: Lemma 3.6 (`main.tex:448-450`).
* `Papers.arxiv_2303_07290.claim_binomialSubmodular`: Claim 3.7 (`main.tex:471-474`).
* `Papers.arxiv_2303_07290.theorem_submodularityTotalSum`: Theorem 3.8 (`main.tex:484-486`).
* `Papers.arxiv_2303_07290.claim_edgeSetSizesInequality`: Claim 3.9 (`main.tex:504-506`).
* `Papers.arxiv_2303_07290.theorem_submodularityCoverage`: Theorem 3.10 (`main.tex:518-520`).
* `Papers.arxiv_2303_07290.lemma_picard_card_le`: Lemma 3.11 (`main.tex:527-534`).
* `Papers.arxiv_2303_07290.lemma_joinIrreduciblesLStar`: Lemma 3.12 (`main.tex:538-543`).
-/

public section

namespace Papers.arxiv_2303_07290

section SubmodularityAndJoinIrreducibles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 3.2: Modularity of Multiplicity and Submodularity of `d̂_sum` and `d̂_cov` -/

/-- **Lemma 3.5** (Section 3.2 & Appendix A.2, `main.tex:442-444`): the edge multiplicity function
`μ_e : U_lr^k → ℕ` is modular on `L*`. -/
theorem lemma_multiplicityModular {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C₁ C₂ : OrderedMinCutTuple G s t k) (e : V × V) :
    edgeMult (fun i => ((C₁ ⊔ C₂).cuts i).edges) e +
        edgeMult (fun i => ((C₁ ⊓ C₂).cuts i).edges) e =
      edgeMult (fun i => (C₁.cuts i).edges) e +
        edgeMult (fun i => (C₂.cuts i).edges) e := by
  simp only [edgeMult_eq_card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact minCut_indicator_sup_add_inf (C₁.cuts i) (C₂.cuts i) e

/-- **Fact C.1** (Appendix C.1, `main.tex:1548-1550`): for any `C₁, C₂ ∈ L*`,
`e ∈ E(C₁ ⊔ C₂) ∪ E(C₁ ⊓ C₂)` if and only if `e ∈ E(C₁) ∪ E(C₂)`. -/
theorem fact_edgeUnion_sup_inf {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C₁ C₂ : OrderedMinCutTuple G s t k) (e : V × V) :
    e ∈ edgeUnion (fun i => ((C₁ ⊔ C₂).cuts i).edges) ∪
        edgeUnion (fun i => ((C₁ ⊓ C₂).cuts i).edges) ↔
      e ∈ edgeUnion (fun i => (C₁.cuts i).edges) ∪
        edgeUnion (fun i => (C₂.cuts i).edges) := by
  simp only [Finset.mem_union, mem_edgeUnion_iff_pos_edgeMult]
  have hmod := lemma_multiplicityModular C₁ C₂ e
  omega

/-- **Proposition A.2** (Appendix A.3, `main.tex:1395-1397`): for any `C ∈ L*` and any edge
`e ∈ E(C)`, the set of indices `{i | e ∈ C_i}` is a contiguous interval `Finset.Icc a b` of
cardinality `μ_e(C)`. -/
theorem proposition_interval {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C : OrderedMinCutTuple G s t k) {e : V × V}
    (he : e ∈ edgeUnion (fun i => (C.cuts i).edges)) :
    ∃ a b : Fin k, a ≤ b ∧
      (Finset.univ.filter fun i : Fin k => e ∈ (C.cuts i).edges) = Finset.Icc a b ∧
      (Finset.Icc a b).card = edgeMult (fun i => (C.cuts i).edges) e := by
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k => e ∈ (C.cuts i).edges
  have hSne : S.Nonempty := by
    rw [mem_edgeUnion] at he; obtain ⟨i, hi⟩ := he
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let a := S.min' hSne
  let b := S.max' hSne
  have ha : a ∈ S := Finset.min'_mem S hSne
  have hb : b ∈ S := Finset.max'_mem S hSne
  have hab : a ≤ b := Finset.min'_le S b hb
  have hS_eq : S = Finset.Icc a b := by
    ext j
    rw [Finset.mem_Icc]
    constructor
    · intro hj; exact ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    · rintro ⟨haj, hjb⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      have hea : e ∈ (C.cuts a).edges := (Finset.mem_filter.mp ha).2
      have heb : e ∈ (C.cuts b).edges := (Finset.mem_filter.mp hb).2
      have hst : s ≠ t := fun h =>
        (isMinCut_reachSet (C.cuts a).isMin).1.2 (h ▸ (isMinCut_reachSet (C.cuts a).isMin).1.1)
      obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G hst
      obtain ⟨pi, hpi_mem⟩ := (minCut_arc_partition hP hdisj (C.cuts a).isMin).2 e hea
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hpi_mem
      obtain ⟨_, _, hex_a⟩ := cutPathIdx_spec hP hdisj (C.cuts a) pi
      obtain ⟨_, _, hex_j⟩ := cutPathIdx_spec hP hdisj (C.cuts j) pi
      obtain ⟨_, _, hex_b⟩ := cutPathIdx_spec hP hdisj (C.cuts b) pi
      have h1 := ((minCut_le_iff_forall_cutPathIdx_le hP hdisj).mp (C.mono haj)) pi
      have h2 := ((minCut_le_iff_forall_cutPathIdx_le hP hdisj).mp (C.mono hjb)) pi
      have hre_a : r = cutPathIdx hP hdisj (C.cuts a) pi := (hex_a r hr).mp (hget.symm ▸ hea)
      have hre_b : r = cutPathIdx hP hdisj (C.cuts b) pi := (hex_b r hr).mp (hget.symm ▸ heb)
      have hre_j : r = cutPathIdx hP hdisj (C.cuts j) pi := by omega
      exact hget ▸ (hex_j r hr).mpr hre_j
  exact ⟨a, b, hab, hS_eq, by rw [← hS_eq, edgeMult_eq_card_filter]⟩

/-- Arithmetic lemma behind Lemma 3.6: for two monotone sequences `a, b : Fin k → ℕ` and any
value `r : ℕ`, `max |{i | max (a i) (b i) = r}| |{i | min (a i) (b i) = r}| ≤
max |{i | a i = r}| |{i | b i = r}|`. -/
private theorem mono_max_min_level_card_le {k : ℕ} {a b : Fin k → ℕ}
    (ha : Monotone a) (hb : Monotone b) (r : ℕ) :
    max (Finset.univ.filter fun i : Fin k => max (a i) (b i) = r).card
        (Finset.univ.filter fun i : Fin k => min (a i) (b i) = r).card ≤
      max (Finset.univ.filter fun i : Fin k => a i = r).card
          (Finset.univ.filter fun i : Fin k => b i = r).card := by
  set A := Finset.univ.filter fun i : Fin k => a i = r
  set B := Finset.univ.filter fun i : Fin k => b i = r
  set U := Finset.univ.filter fun i : Fin k => max (a i) (b i) = r
  set D := Finset.univ.filter fun i : Fin k => min (a i) (b i) = r
  have hsum : U.card + D.card = A.card + B.card := by
    simp only [U, D, A, B, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : a i ≤ b i
    · rw [max_eq_right h1, min_eq_left h1]; omega
    · rw [max_eq_left (le_of_not_ge h1), min_eq_right (le_of_not_ge h1)]
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · let a1 := A.min' hA; let a2 := A.max' hA
      let b1 := B.min' hB; let b2 := B.max' hB
      have ha1 : a a1 = r := (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
      have ha2 : a a2 = r := (Finset.mem_filter.mp (Finset.max'_mem A hA)).2
      have hb1 : b b1 = r := (Finset.mem_filter.mp (Finset.min'_mem B hB)).2
      have hb2 : b b2 = r := (Finset.mem_filter.mp (Finset.max'_mem B hB)).2
      have hA_eq : A = Finset.Icc a1 a2 := by
        ext i; rw [Finset.mem_Icc]
        refine ⟨fun hi => ⟨Finset.min'_le A i hi, Finset.le_max' A i hi⟩, fun ⟨h1, h2⟩ => ?_⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, le_antisymm ?_ ?_⟩
        · exact (ha h2).trans_eq ha2
        · exact ha1.symm.trans_le (ha h1)
      have hB_eq : B = Finset.Icc b1 b2 := by
        ext i; rw [Finset.mem_Icc]
        refine ⟨fun hi => ⟨Finset.min'_le B i hi, Finset.le_max' B i hi⟩, fun ⟨h1, h2⟩ => ?_⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, le_antisymm ?_ ?_⟩
        · exact (hb h2).trans_eq hb2
        · exact hb1.symm.trans_le (hb h1)
      have ha_gt : ∀ i : Fin k, a2 < i → r < a i := fun i hi => by
        have hle : r ≤ a i := ha2 ▸ ha hi.le
        have hne : a i ≠ r := fun heq => not_lt_of_ge
          (Finset.le_max' A i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)) hi
        omega
      have ha_lt : ∀ i : Fin k, i < a1 → a i < r := fun i hi => by
        have hle : a i ≤ r := ha1 ▸ ha hi.le
        have hne : a i ≠ r := fun heq => not_lt_of_ge
          (Finset.min'_le A i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)) hi
        omega
      have hb_gt : ∀ i : Fin k, b2 < i → r < b i := fun i hi => by
        have hle : r ≤ b i := hb2 ▸ hb hi.le
        have hne : b i ≠ r := fun heq => not_lt_of_ge
          (Finset.le_max' B i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)) hi
        omega
      have hb_lt : ∀ i : Fin k, i < b1 → b i < r := fun i hi => by
        have hle : b i ≤ r := hb1 ▸ hb hi.le
        have hne : b i ≠ r := fun heq => not_lt_of_ge
          (Finset.min'_le B i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)) hi
        omega
      have hU_sub : U ⊆ Finset.Icc (min a1 b1) (min a2 b2) := by
        intro i hi
        have hmax : max (a i) (b i) = r := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_Icc, min_le_iff, le_min_iff]
        refine ⟨?_, ?_, ?_⟩
        · by_contra hnot; push Not at hnot
          have := ha_lt i hnot.1; have := hb_lt i hnot.2; omega
        · by_contra hnot; have := ha_gt i (lt_of_not_ge hnot); omega
        · by_contra hnot; have := hb_gt i (lt_of_not_ge hnot); omega
      have hD_sub : D ⊆ Finset.Icc (max a1 b1) (max a2 b2) := by
        intro i hi
        have hmin : min (a i) (b i) = r := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_Icc, max_le_iff, le_max_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · by_contra hnot; have := ha_lt i (lt_of_not_ge hnot); omega
        · by_contra hnot; have := hb_lt i (lt_of_not_ge hnot); omega
        · by_contra hnot; push Not at hnot
          have := ha_gt i hnot.1; have := hb_gt i hnot.2; omega
      have hU_le := Finset.card_le_card hU_sub
      have hD_le := Finset.card_le_card hD_sub
      change max U.card D.card ≤ max A.card B.card
      rw [hA_eq, hB_eq, Fin.card_Icc, Fin.card_Icc]
      rw [Fin.card_Icc] at hU_le hD_le
      have ha12 : a1.1 ≤ a2.1 := Finset.min'_le A a2 (Finset.max'_mem A hA)
      have hb12 : b1.1 ≤ b2.1 := Finset.min'_le B b2 (Finset.max'_mem B hB)
      have hmin1 : (min a1 b1).1 = min a1.1 b1.1 := by
        by_cases h : a1 ≤ b1
        · rw [min_eq_left h, min_eq_left (Fin.le_def.mp h)]
        · rw [min_eq_right (le_of_not_ge h), min_eq_right (Fin.le_def.mp (le_of_not_ge h))]
      have hmin2 : (min a2 b2).1 = min a2.1 b2.1 := by
        by_cases h : a2 ≤ b2
        · rw [min_eq_left h, min_eq_left (Fin.le_def.mp h)]
        · rw [min_eq_right (le_of_not_ge h), min_eq_right (Fin.le_def.mp (le_of_not_ge h))]
      have hmax1 : (max a1 b1).1 = max a1.1 b1.1 := by
        by_cases h : a1 ≤ b1
        · rw [max_eq_right h, max_eq_right (Fin.le_def.mp h)]
        · rw [max_eq_left (le_of_not_ge h), max_eq_left (Fin.le_def.mp (le_of_not_ge h))]
      have hmax2 : (max a2 b2).1 = max a2.1 b2.1 := by
        by_cases h : a2 ≤ b2
        · rw [max_eq_right h, max_eq_right (Fin.le_def.mp h)]
        · rw [max_eq_left (le_of_not_ge h), max_eq_left (Fin.le_def.mp (le_of_not_ge h))]
      rw [hmin1, hmin2] at hU_le
      rw [hmax1, hmax2] at hD_le
      by_cases hU0 : U.card = 0
      · omega
      · by_cases hD0 : D.card = 0
        · omega
        · have hU_ne : min a1.1 b1.1 ≤ min a2.1 b2.1 := by
            obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hU0)
            have hmem := hU_sub hi; rw [Finset.mem_Icc] at hmem
            have := Fin.le_def.mp (hmem.1.trans hmem.2); rwa [hmin1, hmin2] at this
          have hD_ne : max a1.1 b1.1 ≤ max a2.1 b2.1 := by
            obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hD0)
            have hmem := hD_sub hi; rw [Finset.mem_Icc] at hmem
            have := Fin.le_def.mp (hmem.1.trans hmem.2); rwa [hmax1, hmax2] at this
          omega
    · have hB0 : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB)
      omega
  · have hA0 : A.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
    omega

/-- **Lemma 3.6** (Section 3.2 & Appendix A.3, `main.tex:448-450`): for any `C₁, C₂ ∈ L*` and
every edge `e`, `max(μ_e(C₁ ⊔ C₂), μ_e(C₁ ⊓ C₂)) ≤ max(μ_e(C₁), μ_e(C₂))`. -/
theorem lemma_multiplicityProperty {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C₁ C₂ : OrderedMinCutTuple G s t k) (e : V × V) :
    max (edgeMult (fun i => ((C₁ ⊔ C₂).cuts i).edges) e)
        (edgeMult (fun i => ((C₁ ⊓ C₂).cuts i).edges) e) ≤
      max (edgeMult (fun i => (C₁.cuts i).edges) e)
          (edgeMult (fun i => (C₂.cuts i).edges) e) := by
  by_cases hmem : e ∈ edgeUnion (fun i => (C₁.cuts i).edges) ∪
      edgeUnion (fun i => (C₂.cuts i).edges)
  · have hmem' : ∃ i : Fin k, e ∈ (C₁.cuts i).edges ∨ e ∈ (C₂.cuts i).edges := by
      simp only [Finset.mem_union, mem_edgeUnion] at hmem
      rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨i, Or.inl hi⟩
      · exact ⟨i, Or.inr hi⟩
    obtain ⟨i₀, hi₀⟩ := hmem'
    have hst : s ≠ t := fun h =>
      (isMinCut_reachSet (C₁.cuts i₀).isMin).1.2 (h ▸ (isMinCut_reachSet (C₁.cuts i₀).isMin).1.1)
    obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G hst
    have heP : ∃ pi, e ∈ (P pi).zip (P pi).tail := by
      rcases hi₀ with h1 | h2
      · exact (minCut_arc_partition hP hdisj (C₁.cuts i₀).isMin).2 e h1
      · exact (minCut_arc_partition hP hdisj (C₂.cuts i₀).isMin).2 e h2
    obtain ⟨pi, hpi⟩ := heP
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hpi
    let a : Fin k → ℕ := fun i => cutPathIdx hP hdisj (C₁.cuts i) pi
    let b : Fin k → ℕ := fun i => cutPathIdx hP hdisj (C₂.cuts i) pi
    have ha : Monotone a := fun i j hij =>
      ((minCut_le_iff_forall_cutPathIdx_le hP hdisj).mp (C₁.mono hij)) pi
    have hb : Monotone b := fun i j hij =>
      ((minCut_le_iff_forall_cutPathIdx_le hP hdisj).mp (C₂.mono hij)) pi
    have h1 : edgeMult (fun i => (C₁.cuts i).edges) e =
        (Finset.univ.filter fun i : Fin k => a i = r).card := by
      rw [edgeMult_eq_card_filter]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨_, _, hex⟩ := cutPathIdx_spec hP hdisj (C₁.cuts i) pi
      rw [← hget, hex r hr, eq_comm]
    have h2 : edgeMult (fun i => (C₂.cuts i).edges) e =
        (Finset.univ.filter fun i : Fin k => b i = r).card := by
      rw [edgeMult_eq_card_filter]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨_, _, hex⟩ := cutPathIdx_spec hP hdisj (C₂.cuts i) pi
      rw [← hget, hex r hr, eq_comm]
    have h3 : edgeMult (fun i => ((C₁ ⊔ C₂).cuts i).edges) e =
        (Finset.univ.filter fun i : Fin k => max (a i) (b i) = r).card := by
      rw [edgeMult_eq_card_filter]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨_, _, hex⟩ := cutPathIdx_spec hP hdisj ((C₁ ⊔ C₂).cuts i) pi
      rw [← hget, hex r hr, orderedMinCutTuple_sup_cuts, cutPathIdx_sup, eq_comm]
    have h4 : edgeMult (fun i => ((C₁ ⊓ C₂).cuts i).edges) e =
        (Finset.univ.filter fun i : Fin k => min (a i) (b i) = r).card := by
      rw [edgeMult_eq_card_filter]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨_, _, hex⟩ := cutPathIdx_spec hP hdisj ((C₁ ⊓ C₂).cuts i) pi
      rw [← hget, hex r hr, orderedMinCutTuple_inf_cuts, cutPathIdx_inf, eq_comm]
    rw [h1, h2, h3, h4]
    exact mono_max_min_level_card_le ha hb r
  · have hmod := lemma_multiplicityModular C₁ C₂ e
    simp only [Finset.mem_union, not_or, notMem_edgeUnion_iff_edgeMult_eq_zero] at hmem
    omega

/-- **Claim 3.7** (Section 3.2 & Appendix A.4, `main.tex:471-474`): for any `C₁, C₂ ∈ L*` and
every edge `e`, `B_e(C₁ ⊔ C₂) + B_e(C₁ ⊓ C₂) ≤ B_e(C₁) + B_e(C₂)` where
`B_e(C) = Choose(μ_e(C), 2)`. -/
theorem claim_binomialSubmodular {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C₁ C₂ : OrderedMinCutTuple G s t k) (e : V × V) :
    (edgeMult (fun i => ((C₁ ⊔ C₂).cuts i).edges) e).choose 2 +
        (edgeMult (fun i => ((C₁ ⊓ C₂).cuts i).edges) e).choose 2 ≤
      (edgeMult (fun i => (C₁.cuts i).edges) e).choose 2 +
        (edgeMult (fun i => (C₂.cuts i).edges) e).choose 2 := by
  set a := edgeMult (fun i => ((C₁ ⊔ C₂).cuts i).edges) e
  set b := edgeMult (fun i => ((C₁ ⊓ C₂).cuts i).edges) e
  set c := edgeMult (fun i => (C₁.cuts i).edges) e
  set d := edgeMult (fun i => (C₂.cuts i).edges) e
  have hsum : a + b = c + d := lemma_multiplicityModular C₁ C₂ e
  have hmax : max a b ≤ max c d := lemma_multiplicityProperty C₁ C₂ e
  have hch : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := fun n => by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self n |>.two_dvd
  have hmul : c * d ≤ a * b := by
    rcases le_total c d with hcd | hdc
    · rw [max_eq_right hcd] at hmax
      have ha : a ≤ d := (le_max_left a b).trans hmax
      have hb : b ≤ d := (le_max_right a b).trans hmax
      have hc1 : c ≤ a := by omega
      nlinarith
    · rw [max_eq_left hdc] at hmax
      have ha : a ≤ c := (le_max_left a b).trans hmax
      have hb : b ≤ c := (le_max_right a b).trans hmax
      have hd1 : d ≤ a := by omega
      nlinarith
  have h2 : 2 * (a.choose 2 + b.choose 2) ≤ 2 * (c.choose 2 + d.choose 2) := by
    rw [mul_add, mul_add, hch, hch, hch, hch]
    zify
    have hsum_z : (a : ℤ) + (b : ℤ) = (c : ℤ) + (d : ℤ) := by exact_mod_cast hsum
    have hmul_z : (c : ℤ) * (d : ℤ) ≤ (a : ℤ) * (b : ℤ) := by exact_mod_cast hmul
    have hza : (a : ℤ) * ((a - 1 : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
      cases a with | zero => simp | succ m => push_cast; ring
    have hzb : (b : ℤ) * ((b - 1 : ℕ) : ℤ) = (b : ℤ) * ((b : ℤ) - 1) := by
      cases b with | zero => simp | succ m => push_cast; ring
    have hzc : (c : ℤ) * ((c - 1 : ℕ) : ℤ) = (c : ℤ) * ((c : ℤ) - 1) := by
      cases c with | zero => simp | succ m => push_cast; ring
    have hzd : (d : ℤ) * ((d - 1 : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
      cases d with | zero => simp | succ m => push_cast; ring
    rw [hza, hzb, hzc, hzd]
    nlinarith
  omega

/-- **Theorem 3.8** (Section 3.2, `main.tex:484-486`): the reformulated pairwise-sum diversity
objective `d̂_sum : U_lr^k → ℕ` is submodular on the distributive lattice `L*`. -/
theorem theorem_submodularityTotalSum (G : Digraph V) [DecidableRel G.Adj] (s t : V) (k : ℕ) :
    TauCeti.IsSubmodular (fun C : OrderedMinCutTuple G s t k =>
      dSumHat (fun i => (C.cuts i).edges)) := by
  rw [TauCeti.isSubmodular_def]
  intro C₁ C₂
  have hsub : ∀ C : OrderedMinCutTuple G s t k,
      edgeUnion (fun i => (C.cuts i).edges) ⊆ arcSet G := fun C e he => by
    rw [mem_edgeUnion] at he; obtain ⟨i, hi⟩ := he; exact (C.cuts i).isMin.isSTCut.subset_arcSet hi
  rw [dSumHat_eq_sum_superset (hsub (C₁ ⊔ C₂)), dSumHat_eq_sum_superset (hsub (C₁ ⊓ C₂)),
    dSumHat_eq_sum_superset (hsub C₁), dSumHat_eq_sum_superset (hsub C₂),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => claim_binomialSubmodular C₁ C₂ e

/-- **Claim 3.9** (Section 3.2 & Appendix A.5, `main.tex:504-506`): for any `C₁, C₂ ∈ L*`,
`|E(C₁ ⊔ C₂)| + |E(C₁ ⊓ C₂)| ≥ |E(C₁)| + |E(C₂)|`. -/
theorem claim_edgeSetSizesInequality {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C₁ C₂ : OrderedMinCutTuple G s t k) :
    (edgeUnion (fun i => (C₁.cuts i).edges)).card +
        (edgeUnion (fun i => (C₂.cuts i).edges)).card ≤
      (edgeUnion (fun i => ((C₁ ⊔ C₂).cuts i).edges)).card +
        (edgeUnion (fun i => ((C₁ ⊓ C₂).cuts i).edges)).card := by
  have hcard : ∀ C : OrderedMinCutTuple G s t k,
      (edgeUnion (fun i => (C.cuts i).edges)).card =
      ∑ e ∈ arcSet G, if 1 ≤ edgeMult (fun i => (C.cuts i).edges) e then 1 else 0 := by
    intro C
    rw [← Finset.card_filter]
    congr 1; ext e
    simp only [Finset.mem_filter, ← mem_edgeUnion_iff_pos_edgeMult]
    refine ⟨fun he => ⟨?_, he⟩, fun h => h.2⟩
    rw [mem_edgeUnion] at he; obtain ⟨i, hi⟩ := he; exact (C.cuts i).isMin.isSTCut.subset_arcSet hi
  rw [hcard C₁, hcard C₂, hcard (C₁ ⊔ C₂), hcard (C₁ ⊓ C₂),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hsum := lemma_multiplicityModular C₁ C₂ e
  have hmax := lemma_multiplicityProperty C₁ C₂ e
  split_ifs <;> omega

/-- **Theorem 3.10** (Section 3.2, `main.tex:518-520`): the reformulated coverage diversity
objective `d̂_cov : U_lr^k → ℕ` is submodular on the distributive lattice `L*`. -/
theorem theorem_submodularityCoverage (G : Digraph V) [DecidableRel G.Adj] (s t : V) (k : ℕ) :
    TauCeti.IsSubmodular (fun C : OrderedMinCutTuple G s t k =>
      dCovHat (fun i => (C.cuts i).edges)) := by
  rw [TauCeti.isSubmodular_def]
  intro C₁ C₂
  have hsub : ∀ C : OrderedMinCutTuple G s t k,
      edgeUnion (fun i => (C.cuts i).edges) ⊆ arcSet G := fun C e he => by
    rw [mem_edgeUnion] at he; obtain ⟨i, hi⟩ := he; exact (C.cuts i).isMin.isSTCut.subset_arcSet hi
  have hcov : ∀ C : OrderedMinCutTuple G s t k,
      (edgeUnion (fun i => (C.cuts i).edges)).card +
        dCovHat (fun i => (C.cuts i).edges) =
      ∑ e ∈ arcSet G, edgeMult (fun i => (C.cuts i).edges) e := by
    intro C
    have h1 := dCov_add_dCovHat (C := fun i => (C.cuts i).edges)
      (lam := minCutSize G s t) fun i => (C.cuts i).isMin.card_eq_minCutSize
    rw [dCov_eq_card_edgeUnion] at h1
    have h2 : ∑ e ∈ arcSet G, edgeMult (fun i => (C.cuts i).edges) e =
        ∑ e ∈ edgeUnion (fun i => (C.cuts i).edges), edgeMult (fun i => (C.cuts i).edges) e := by
      symm
      refine Finset.sum_subset (hsub C) fun e _ hne => ?_
      exact notMem_edgeUnion_iff_edgeMult_eq_zero.mp hne
    rw [h2, sum_edgeMult_eq_sum_card]
    have hsum_card : ∑ i : Fin k, ((C.cuts i).edges).card = k * minCutSize G s t := by
      simp [fun i => (C.cuts i).isMin.card_eq_minCutSize]
    rw [hsum_card]
    exact h1
  have hmod_sum :
      ∑ e ∈ arcSet G, edgeMult (fun i => ((C₁ ⊔ C₂).cuts i).edges) e +
        ∑ e ∈ arcSet G, edgeMult (fun i => ((C₁ ⊓ C₂).cuts i).edges) e =
      ∑ e ∈ arcSet G, edgeMult (fun i => (C₁.cuts i).edges) e +
        ∑ e ∈ arcSet G, edgeMult (fun i => (C₂.cuts i).edges) e := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => lemma_multiplicityModular C₁ C₂ e
  have heq1 := hcov (C₁ ⊔ C₂)
  have heq2 := hcov (C₁ ⊓ C₂)
  have heq3 := hcov C₁
  have heq4 := hcov C₂
  have hineq := claim_edgeSetSizesInequality C₁ C₂
  omega

/-! ### Section 3.3: Picard–Queyranne Compact Representation and Join-Irreducibles `J(L*)` -/

/-- Helper: if a join-irreducible element `x` equals the `sup'` of a nonempty finset, then `x`
already appears as a value of the finset. -/
private theorem exists_mem_of_sup'_eq_supIrred {α L : Type*} [SemilatticeSup L]
    {x : L} (hx : SupIrred x) {T : Finset α} (hT : T.Nonempty) (f : α → L)
    (hsup : T.sup' hT f = x) : ∃ a ∈ T, f a = x := by
  refine Finset.Nonempty.cons_induction (fun a h => ?_) (fun a s ha hs ih h => ?_) hT hsup
  · exact ⟨a, Finset.mem_singleton_self a, by simpa using h⟩
  · rw [Finset.sup'_cons hs] at h
    rcases hx.2 h with hfa | hrest
    · exact ⟨a, Finset.mem_cons_self a s, hfa⟩
    · obtain ⟨b, hbs, hfb⟩ := ih hrest
      exact ⟨b, Finset.mem_cons_of_mem hbs, hfb⟩

/-- **Lemma 3.11 (Picard–Queyranne compact representation bound)** (Section 3.3, `main.tex:527-534`,
citing Picard–Queyranne 1980): for `s ≠ t`, the poset `J(L)` of join-irreducible minimum `s`–`t`
cuts satisfies `|J(L) ∪ {0_L}| ≤ |V(G)|`. -/
theorem lemma_picard_card_le (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    let _ : Fintype (MinCut G s t) := Fintype.ofFinite _
    let _ : DecidablePred (SupIrred : MinCut G s t → Prop) := Classical.decPred _
    Fintype.card {X : MinCut G s t // SupIrred X} + 1 ≤ Fintype.card V := by
  classical
  let _ : Fintype (MinCut G s t) := Fintype.ofFinite _
  let _ : DecidablePred (SupIrred : MinCut G s t → Prop) := Classical.decPred _
  obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G hst
  let pred : {X : MinCut G s t // SupIrred X} → MinCut G s t := fun X =>
    let S := (Finset.univ : Finset (MinCut G s t)).filter (· < X.1)
    have hSne : S.Nonempty := by
      have hne_bot : X.1 ≠ leftmostMinCut G hst := fun h =>
        X.2.not_isMin fun Y _ => h ▸ leftmostMinCut_le hst Y
      exact ⟨leftmostMinCut G hst, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (leftmostMinCut_le hst X.1) hne_bot.symm⟩⟩
    S.sup' hSne id
  have hpred_lt : ∀ X : {X : MinCut G s t // SupIrred X}, pred X < X.1 := by
    intro X
    have hle : pred X ≤ X.1 := Finset.sup'_le _ _ fun Y hY => (Finset.mem_filter.mp hY).2.le
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨Y, hY, hYX⟩ := exists_mem_of_sup'_eq_supIrred X.2 _ id heq
    exact (Finset.mem_filter.mp hY).2.ne hYX
  have hex_witness : ∀ X : {X : MinCut G s t // SupIrred X},
      ∃ v : V, v ≠ t ∧ v ∈ reachSet G X.1.edges s ∧ v ∉ reachSet G (pred X).edges s ∧
        ∀ Z : MinCut G s t, (v ∈ reachSet G Z.edges s → X.1 ≤ Z) := by
    intro X
    have hnot : ¬ (X.1 ≤ pred X) := not_le_of_gt (hpred_lt X)
    rw [minCut_le_iff_forall_cutPathIdx_le hP hdisj] at hnot
    push Not at hnot
    obtain ⟨pi, hlt⟩ := hnot
    obtain ⟨hrx, hpx, _⟩ := cutPathIdx_spec hP hdisj X.1 pi
    obtain ⟨_, hpp, _⟩ := cutPathIdx_spec hP hdisj (pred X) pi
    have hrx_lt : cutPathIdx hP hdisj X.1 pi < (P pi).length := by
      rw [List.length_zip, List.length_tail] at hrx; omega
    let v := (P pi)[cutPathIdx hP hdisj X.1 pi]'hrx_lt
    have hv_in : v ∈ reachSet G X.1.edges s := (hpx _ hrx_lt).mpr le_rfl
    have hv_not_pred : v ∉ reachSet G (pred X).edges s := by
      rw [hpp _ hrx_lt]; omega
    have hv_ne_t : v ≠ t := fun h => by
      rw [h] at hv_in
      exact not_mem_reachSet_of_isSTCut X.1.isMin.isSTCut hv_in
    refine ⟨v, hv_ne_t, hv_in, hv_not_pred, fun Z hvZ => ?_⟩
    by_contra hnot_le
    have hlt_inf : X.1 ⊓ Z < X.1 :=
      lt_of_le_of_ne inf_le_left fun h => hnot_le (h ▸ inf_le_right)
    have hinf_le_pred : X.1 ⊓ Z ≤ pred X :=
      Finset.le_sup' (f := id) (b := X.1 ⊓ Z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_inf⟩)
    obtain ⟨_, hpz, _⟩ := cutPathIdx_spec hP hdisj Z pi
    obtain ⟨_, hpinf, _⟩ := cutPathIdx_spec hP hdisj (X.1 ⊓ Z) pi
    have hle_z : cutPathIdx hP hdisj X.1 pi ≤ cutPathIdx hP hdisj Z pi := (hpz _ hrx_lt).mp hvZ
    have hv_in_inf : v ∈ reachSet G (X.1 ⊓ Z).edges s := by
      rw [hpinf _ hrx_lt, cutPathIdx_inf]
      exact le_min le_rfl hle_z
    exact hv_not_pred ((minCut_le_iff_reachSet_subset.mp hinf_le_pred) hv_in_inf)
  let f : {X : MinCut G s t // SupIrred X} → {v : V // v ≠ t} :=
    fun X => ⟨(hex_witness X).choose, (hex_witness X).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro X Y hXY
    have hv_eq : (hex_witness X).choose = (hex_witness Y).choose := congrArg Subtype.val hXY
    have hXY_le : X.1 ≤ Y.1 :=
      (hex_witness X).choose_spec.2.2.2 Y.1 (hv_eq ▸ (hex_witness Y).choose_spec.2.1)
    have hYX_le : Y.1 ≤ X.1 :=
      (hex_witness Y).choose_spec.2.2.2 X.1 (hv_eq ▸ (hex_witness X).choose_spec.2.1)
    exact Subtype.ext (le_antisymm hXY_le hYX_le)
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  have hcard_ne : Fintype.card {v : V // v ≠ t} + 1 = Fintype.card V := by
    have h1 : Fintype.card {v : V // v ≠ t} = (Finset.univ.erase t).card := by
      rw [Fintype.card_subtype]
      congr 1; ext v; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
    omega
  omega

/-- Canonical generator `C(i, p) = (0_L, …, 0_L, p, …, p) ∈ J_i ⊆ L*` for Lemma 3.12
(Section 3.3, `main.tex:541`). -/
noncomputable def joinIrredTuple (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    {k : ℕ} (i : Fin k) (p : MinCut G s t) : OrderedMinCutTuple G s t k where
  cuts j := if i ≤ j then p else leftmostMinCut G hst
  mono := fun a b hab => by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (h1.trans hab)
    · exact leftmostMinCut_le hst p
    · exact le_rfl

/-- **Lemma 3.12** (Section 3.3, `main.tex:538-543`): the join-irreducibles of `L* = U_lr^k` are
precisely `J(L*) = ⋃_{i=1}^k J_i` where `J_i = {C(i, p) : p ∈ J(L)}`, giving an explicit bijection
`Fin k × J(L) ≃ J(L*)` and cardinality bound `|J(L*)| = k · |J(L)| ≤ k · |V(G)|`. -/
theorem lemma_joinIrreduciblesLStar (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    (k : ℕ) :
    let _ : Fintype (MinCut G s t) := Fintype.ofFinite _
    let _ : Fintype (OrderedMinCutTuple G s t k) := Fintype.ofFinite _
    let _ : DecidablePred (SupIrred : MinCut G s t → Prop) := Classical.decPred _
    let _ : DecidablePred (SupIrred : OrderedMinCutTuple G s t k → Prop) := Classical.decPred _
    (∀ C : OrderedMinCutTuple G s t k,
      SupIrred C ↔ ∃ (i : Fin k) (p : MinCut G s t), SupIrred p ∧ C = joinIrredTuple G hst i p) ∧
    Fintype.card {C : OrderedMinCutTuple G s t k // SupIrred C} =
      k * Fintype.card {p : MinCut G s t // SupIrred p} ∧
    Fintype.card {C : OrderedMinCutTuple G s t k // SupIrred C} ≤ k * Fintype.card V := by
  classical
  let _ : Fintype (MinCut G s t) := Fintype.ofFinite _
  let _ : Fintype (OrderedMinCutTuple G s t k) := Fintype.ofFinite _
  let _ : DecidablePred (SupIrred : MinCut G s t → Prop) := Classical.decPred _
  let _ : DecidablePred (SupIrred : OrderedMinCutTuple G s t k → Prop) := Classical.decPred _
  let botStar : OrderedMinCutTuple G s t k :=
    ⟨fun _ => leftmostMinCut G hst, fun _ _ _ => le_rfl⟩
  have hbotStar_le : ∀ C : OrderedMinCutTuple G s t k, botStar ≤ C :=
    fun C j => leftmostMinCut_le hst (C.cuts j)
  have hchar : ∀ C : OrderedMinCutTuple G s t k,
      SupIrred C ↔ ∃ (i : Fin k) (p : MinCut G s t), SupIrred p ∧ C = joinIrredTuple G hst i p := by
    intro C
    constructor
    · intro hC
      cases k with
      | zero =>
        exfalso
        refine hC.not_isMin fun D _ => ?_
        rw [orderedMinCutTuple_le_iff]; intro i; exact i.elim0
      | succ k' =>
        have hC_sup : (Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty
            (fun i => joinIrredTuple G hst i (C.cuts i)) = C := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun i _ => ?_
            rw [orderedMinCutTuple_le_iff]; intro j
            dsimp [joinIrredTuple]
            split_ifs with hij
            · exact C.mono hij
            · exact leftmostMinCut_le hst _
          · rw [orderedMinCutTuple_le_iff]; intro j
            have hle : joinIrredTuple G hst j (C.cuts j) ≤
                (Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty
                  (fun i => joinIrredTuple G hst i (C.cuts i)) :=
              Finset.le_sup' (fun i => joinIrredTuple G hst i (C.cuts i)) (Finset.mem_univ j)
            have hj := (orderedMinCutTuple_le_iff.mp hle) j
            simpa [joinIrredTuple] using hj
        obtain ⟨i, _, hiC⟩ := exists_mem_of_sup'_eq_supIrred hC Finset.univ_nonempty
          (fun i => joinIrredTuple G hst i (C.cuts i)) hC_sup
        refine ⟨i, C.cuts i, ?_, hiC.symm⟩
        refine ⟨fun hmin => hC.not_isMin fun D _ => ?_, fun a b hab => ?_⟩
        · rw [← hiC, orderedMinCutTuple_le_iff]
          intro j
          dsimp [joinIrredTuple]
          split_ifs
          · exact (hmin (leftmostMinCut_le hst (C.cuts i))).trans (leftmostMinCut_le hst _)
          · exact leftmostMinCut_le hst _
        · have hsup_eq : joinIrredTuple G hst i a ⊔ joinIrredTuple G hst i b = C := by
            rw [← hiC]
            apply OrderedMinCutTuple.ext
            funext j
            rw [orderedMinCutTuple_sup_cuts]
            dsimp [joinIrredTuple]
            split_ifs
            · exact hab
            · exact sup_idem _
          rcases hC.2 hsup_eq with hA | hB
          · left; have := congrArg (fun T => T.cuts i) hA; simpa [joinIrredTuple] using this
          · right; have := congrArg (fun T => T.cuts i) hB; simpa [joinIrredTuple] using this
    · rintro ⟨i, p, hp, rfl⟩
      have hp_ne_bot : p ≠ leftmostMinCut G hst := fun h =>
        hp.not_isMin fun q _ => h ▸ leftmostMinCut_le hst q
      refine ⟨fun hmin => hp_ne_bot (le_antisymm ?_ (leftmostMinCut_le hst p)), fun A B hAB => ?_⟩
      · have hle := hmin (hbotStar_le (joinIrredTuple G hst i p))
        have hi := (orderedMinCutTuple_le_iff.mp hle) i
        simpa [joinIrredTuple, botStar] using hi
      · have hAB_i : A.cuts i ⊔ B.cuts i = p := by
          have := congrArg (fun T => T.cuts i) hAB
          simpa [joinIrredTuple] using this
        rcases hp.2 hAB_i with hAi | hBi
        · left
          apply OrderedMinCutTuple.ext; funext j
          have hle_j : A.cuts j ≤ (joinIrredTuple G hst i p).cuts j := by
            have := congrArg (fun T => T.cuts j) hAB
            rw [orderedMinCutTuple_sup_cuts] at this
            exact this ▸ le_sup_left
          dsimp [joinIrredTuple] at hle_j ⊢
          by_cases hij : i ≤ j
          · simp only [hij, ↓reduceIte] at hle_j ⊢
            exact le_antisymm hle_j (hAi ▸ A.mono hij)
          · simp only [hij, ↓reduceIte] at hle_j ⊢
            exact le_antisymm hle_j (leftmostMinCut_le hst _)
        · right
          apply OrderedMinCutTuple.ext; funext j
          have hle_j : B.cuts j ≤ (joinIrredTuple G hst i p).cuts j := by
            have := congrArg (fun T => T.cuts j) hAB
            rw [orderedMinCutTuple_sup_cuts] at this
            exact this ▸ le_sup_right
          dsimp [joinIrredTuple] at hle_j ⊢
          by_cases hij : i ≤ j
          · simp only [hij, ↓reduceIte] at hle_j ⊢
            exact le_antisymm hle_j (hBi ▸ B.mono hij)
          · simp only [hij, ↓reduceIte] at hle_j ⊢
            exact le_antisymm hle_j (leftmostMinCut_le hst _)
  let Φ : Fin k × {p : MinCut G s t // SupIrred p} →
      {C : OrderedMinCutTuple G s t k // SupIrred C} :=
    fun ⟨i, p⟩ => ⟨joinIrredTuple G hst i p.1, (hchar _).mpr ⟨i, p.1, p.2, rfl⟩⟩
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ heq
      have hT : joinIrredTuple G hst i₁ p₁.1 = joinIrredTuple G hst i₂ p₂.1 :=
        congrArg Subtype.val heq
      have hp1_ne : p₁.1 ≠ leftmostMinCut G hst := fun h =>
        p₁.2.not_isMin fun q _ => h ▸ leftmostMinCut_le hst q
      have hp2_ne : p₂.1 ≠ leftmostMinCut G hst := fun h =>
        p₂.2.not_isMin fun q _ => h ▸ leftmostMinCut_le hst q
      have hi12 : i₁ = i₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h := congrArg (fun T => T.cuts i₁) hT
          simp only [joinIrredTuple, le_rfl, ↓reduceIte, not_le_of_gt hlt] at h
          exact hp1_ne h
        · have h := congrArg (fun T => T.cuts i₂) hT
          simp only [joinIrredTuple, le_rfl, ↓reduceIte, not_le_of_gt hgt] at h
          exact hp2_ne h.symm
      subst hi12
      have hp12 : p₁.1 = p₂.1 := by
        have h := congrArg (fun T => T.cuts i₁) hT
        simpa [joinIrredTuple] using h
      exact Prod.ext rfl (Subtype.ext hp12)
    · rintro ⟨C, hC⟩
      obtain ⟨i, p, hp, rfl⟩ := (hchar C).mp hC
      exact ⟨(i, ⟨p, hp⟩), rfl⟩
  have hcard : Fintype.card {C : OrderedMinCutTuple G s t k // SupIrred C} =
      k * Fintype.card {p : MinCut G s t // SupIrred p} := by
    rw [← Fintype.card_of_bijective hΦ_bij, Fintype.card_prod, Fintype.card_fin]
  have hpic := lemma_picard_card_le G hst
  exact ⟨hchar, hcard, hcard ▸ Nat.mul_le_mul_left k (by omega)⟩

end SubmodularityAndJoinIrreducibles

end Papers.arxiv_2303_07290
