module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuo Wu, Jun Yan, "Distribution of colours
   in rainbow H-free colourings", arXiv:2309.05606, https://arxiv.org/abs/2309.05606v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05606.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Bounds and Thresholds for Graphs of Minimum Degree or Degeneracy at Least 3

This module formalizes the lower bound and minimum-degree-3 upper bound from Zhuo Wu and Jun Yan,
*"Distribution of colours in rainbow $H$-free colourings"* (`arXiv:2309.05606v1`), under standard
Lean axioms:

1. **Double-counting lower bound (`linear_lower_bound`)**: if $n \ge m \ge 3$ and
   $\sum_{i=1}^k \binom{e_i}{2} < \frac{n(n-1)(n-2)}{m(m-1)(m-2)}$, then every
   $(e_1, \dots, e_k)$-colouring of $K_n$ contains a rainbow copy of $K_m$.
2. **General asymptotic lower bound (`general_lower`, `general_lower_real`)**: for every finite
   nonempty graph $H$ on $m$ vertices, $g(H, k) \ge \lceil k / m^3 \rceil$ for all sufficiently
   large $k$.
3. **Minimum degree at least 3 upper bound (`exists_rainbowFree_of_three_le_minDegree`,
   `rainbowColorThreshold_le_two_mul_of_three_le_minDegree`)**: if $\delta(H) \ge 3$, then every
   $n$-good $k$-colour distribution with $n \ge 2k$ is realized by a rainbow $H$-free colouring of
   $K_n$, so $g(H, k) \le 2k$.
4. **Degeneracy at least 3 order of magnitude (`degen3_bounds`)**: if $H$ is a finite graph with
   positive degeneracy at least $3$, then $g(H, k) \le 2k$ for all $k$, $g(H, k) \ne \top$ for
   all $k$, $g(H, k) \ge \lceil k / m^3 \rceil$ for all sufficiently large $k$, and
   $g(H, k) = \Theta_m(k)$.

## Main declarations

- `Papers.arxiv_2309_05606.linear_lower_bound`
- `Papers.arxiv_2309_05606.general_lower`,
  `Papers.arxiv_2309_05606.general_lower_real`
- `Papers.arxiv_2309_05606.exists_rainbowFree_of_three_le_minDegree`,
  `Papers.arxiv_2309_05606.rainbowColorThreshold_le_two_mul_of_three_le_minDegree`
- `Papers.arxiv_2309_05606.degen3_bounds`
- `Papers.arxiv_2309_05606.linear_lower_bound_witness`,
  `Papers.arxiv_2309_05606.degen3_witness_top_fin_four`

## Source correspondence

- `main.tex` (`arXiv:2309.05606v1`): Section 1
  and Section 3 (`\label{lemma:linearlowerbound}`, proof of `\label{degen3}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05606

open Finset Function

/-! ### 1. Double-Counting Lower Bound for Rainbow Cliques -/

section LinearLowerBound

private lemma mul_choose_three_eq {n m : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    n.choose m * (m * (m - 1) * (m - 2)) =
      n * (n - 1) * (n - 2) * (n - 3).choose (m - 3) := by
  have ha : (n - 3) + 3 = n := Nat.sub_add_cancel (hm.trans hmn)
  have hb : (m - 3) + 3 = m := Nat.sub_add_cancel hm
  rw [← ha, ← hb]
  set a := n - 3
  set b := m - 3
  have h1 : a + 3 - 1 = a + 2 := by omega
  have h2 : a + 3 - 2 = a + 1 := by omega
  have h3 : b + 3 - 1 = b + 2 := by omega
  have h4 : b + 3 - 2 = b + 1 := by omega
  rw [h1, h2, h3, h4]
  calc (a + 3).choose (b + 3) * ((b + 3) * (b + 2) * (b + 1))
      = ((a + 3).choose (b + 3) * (b + 3)) * ((b + 2) * (b + 1)) := by ring
    _ = (a + 3) * ((a + 2).choose (b + 2) * (b + 2)) * (b + 1) := by
        rw [← Nat.add_one_mul_choose_eq (a + 2) (b + 2)]; ring
    _ = (a + 3) * (a + 2) * ((a + 1).choose (b + 1) * (b + 1)) := by
        rw [← Nat.add_one_mul_choose_eq (a + 1) (b + 1)]; ring
    _ = (a + 3) * (a + 2) * (a + 1) * a.choose b := by
        rw [← Nat.add_one_mul_choose_eq a b]; ring

private lemma choose_le_choose_add (a b k : ℕ) : a.choose b ≤ (a + k).choose (b + k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    calc a.choose b ≤ (a + k).choose (b + k) := ih
      _ ≤ (a + k).choose (b + k) + (a + k).choose (b + k + 1) := Nat.le_add_right _ _
      _ = (a + k + 1).choose (b + k + 1) := (Nat.choose_succ_succ' (a + k) (b + k)).symm
      _ = (a + (k + 1)).choose (b + (k + 1)) := by rw [Nat.add_assoc, Nat.add_assoc]

private lemma card_powersetCard_filter_subset {n m : ℕ} (S : Finset (Fin n))
    (hSm : S.card ≤ m) :
    (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun U ↦ S ⊆ U).card =
      (n - S.card).choose (m - S.card) := by
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun U ↦ S ⊆ U).card =
        ((Finset.univ \ S).powersetCard (m - S.card)).card := by
    refine Finset.card_bij (fun U _ ↦ U \ S) (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ heq ↦ ?_)
      (fun V hV ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ U) le_rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hU.2, hU.1.2]
    · rw [Finset.mem_filter] at hU₁ hU₂
      rw [← Finset.sdiff_union_of_subset hU₁.2, ← Finset.sdiff_union_of_subset hU₂.2, heq]
    · rw [Finset.mem_powersetCard] at hV
      have hdisj : Disjoint V S :=
        Finset.disjoint_left.mpr fun x hxV hxS ↦ (Finset.mem_sdiff.mp (hV.1 hxV)).2 hxS
      refine ⟨V ∪ S, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hV.2, Nat.sub_add_cancel hSm]
      · rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.union_empty,
          hdisj.sdiff_eq_left]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin]

private lemma card_powersetCard_filter_subset_le {n m : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun U ↦ S ⊆ U).card ≤
      (n - 3).choose (m - 3) := by
  by_cases hSm : S.card ≤ m
  · rw [card_powersetCard_filter_subset S hSm]
    have hk : S.card ≤ n := hSm.trans hmn
    have ha : (n - S.card) + (S.card - 3) = n - 3 := by omega
    have hb : (m - S.card) + (S.card - 3) = m - 3 := by omega
    simpa [ha, hb] using choose_le_choose_add (n - S.card) (m - S.card) (S.card - 3)
  · have hemp :
        (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun U ↦ S ⊆ U) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro U hU hSU
      rw [Finset.mem_powersetCard] at hU
      exact hSm ((Finset.card_le_card hSU).trans hU.2.le)
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

private lemma sym2_toFinset_inj_of_not_isDiag {α : Type*} [DecidableEq α] {s₁ s₂ : Sym2 α}
    (h₁ : ¬ s₁.IsDiag) (h₂ : ¬ s₂.IsDiag) (heq : s₁.toFinset = s₂.toFinset) : s₁ = s₂ := by
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      simp only [Sym2.mk_isDiag_iff] at h₁ h₂
      have hc : c ∈ s(a, b).toFinset := heq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left c d)
      have hd : d ∈ s(a, b).toFinset := heq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right c d)
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact (h₂ rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (h₂ rfl).elim

private lemma three_le_card_union_toFinset {n : ℕ}
    {e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet} (hne : e₁ ≠ e₂) :
    3 ≤ (e₁.1.toFinset ∪ e₂.1.toFinset).card := by
  have h1 : e₁.1.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e₁.1 (SimpleGraph.not_isDiag_of_mem_edgeSet _ e₁.2)
  have h2 : e₂.1.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e₂.1 (SimpleGraph.not_isDiag_of_mem_edgeSet _ e₂.2)
  by_contra hlt
  push Not at hlt
  have hunion1 : e₁.1.toFinset ∪ e₂.1.toFinset = e₁.1.toFinset :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
  have hunion2 : e₁.1.toFinset ∪ e₂.1.toFinset = e₂.1.toFinset :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm
  have hfeq : e₁.1.toFinset = e₂.1.toFinset := hunion1.symm.trans hunion2
  have hseq := sym2_toFinset_inj_of_not_isDiag
    (SimpleGraph.not_isDiag_of_mem_edgeSet _ e₁.2)
    (SimpleGraph.not_isDiag_of_mem_edgeSet _ e₂.2) hfeq
  exact hne (Subtype.ext hseq)

/-- **Double-counting lower bound**: if `n ≥ m ≥ 3` and
`∑ i, (e i).choose 2 < n(n - 1)(n - 2) / (m(m - 1)(m - 2))`, then every edge colouring `c` of
`K_n` with colour distribution `e` contains a rainbow copy of `K_m`. Note that
`hc : HasColorDistribution c e` automatically entails `IsNGoodSequence n k e` via
`HasColorDistribution.isNGoodSequence`. -/
theorem linear_lower_bound {n m k : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    {e : Fin k → ℕ}
    (hbound : (∑ i : Fin k, ((e i).choose 2 : ℝ)) <
      ((n * (n - 1) * (n - 2) : ℕ) : ℝ) / ((m * (m - 1) * (m - 2) : ℕ) : ℝ))
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)}
    (hc : HasColorDistribution c e) :
    SimpleGraph.HasRainbowCopy (⊤ : SimpleGraph (Fin m)) c.labelGraph := by
  classical
  have hm_pos : 0 < m * (m - 1) * (m - 2) := by
    have h1 : 0 < m := by omega
    have h2 : 0 < m - 1 := by omega
    have h3 : 0 < m - 2 := by omega
    positivity
  have hbound_nat :
      (∑ i : Fin k, (e i).choose 2) * (m * (m - 1) * (m - 2)) < n * (n - 1) * (n - 2) := by
    have hm_posR : (0 : ℝ) < ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by exact_mod_cast hm_pos
    have hmulR :
        ((∑ i : Fin k, (e i).choose 2 : ℕ) : ℝ) * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) <
          ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact (lt_div_iff₀ hm_posR).mp hbound
    exact_mod_cast hmulR
  have hch_pos : 0 < (n - 3).choose (m - 3) := Nat.choose_pos (by omega)
  have hlt_choose : (∑ i : Fin k, (e i).choose 2) * (n - 3).choose (m - 3) < n.choose m := by
    have hmul :
        (∑ i : Fin k, (e i).choose 2) * (n - 3).choose (m - 3) * (m * (m - 1) * (m - 2)) <
          n.choose m * (m * (m - 1) * (m - 2)) := by
      rw [mul_choose_three_eq hm hmn]
      calc (∑ i : Fin k, (e i).choose 2) * (n - 3).choose (m - 3) *
              (m * (m - 1) * (m - 2))
          = ((∑ i : Fin k, (e i).choose 2) * (m * (m - 1) * (m - 2))) *
              (n - 3).choose (m - 3) := by ring
        _ < (n * (n - 1) * (n - 2)) * (n - 3).choose (m - 3) :=
            Nat.mul_lt_mul_of_pos_right hbound_nat hch_pos
        _ = n * (n - 1) * (n - 2) * (n - 3).choose (m - 3) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  let U_all : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m
  by_cases hgood : ∃ U ∈ U_all, ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet,
      e₁ ≠ e₂ → e₁.1.toFinset ⊆ U → e₂.1.toFinset ⊆ U → c e₁ ≠ c e₂
  · obtain ⟨U, hU_mem, hU_good⟩ := hgood
    have hU_card : Fintype.card U = m := by
      rw [Fintype.card_coe]
      exact (Finset.mem_powersetCard.mp hU_mem).2
    let φ : Fin m ≃ U := (Fintype.equivFinOfCardEq hU_card).symm
    let f : (⊤ : SimpleGraph (Fin m)).Copy (⊤ : SimpleGraph (Fin n)) :=
      ⟨⟨fun x ↦ (φ x).1, fun {_ _} hab ↦ Subtype.coe_ne_coe.mpr (φ.injective.ne hab)⟩,
        fun _ _ heq ↦ φ.injective (Subtype.ext heq)⟩
    rw [SimpleGraph.hasRainbowCopy_labelGraph_iff]
    refine ⟨f, fun e₁ e₂ heq ↦ ?_⟩
    by_contra hne
    have hmap_ne : f.toHom.mapEdgeSet e₁ ≠ f.toHom.mapEdgeSet e₂ :=
      (SimpleGraph.Hom.mapEdgeSet.injective f.toHom f.injective).ne hne
    have hsub : ∀ edge : (⊤ : SimpleGraph (Fin m)).edgeSet,
        (f.toHom.mapEdgeSet edge).1.toFinset ⊆ U := by
      rintro ⟨s, hs⟩ x hx
      induction s using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.Hom.mapEdgeSet_coe, Sym2.map_mk, Sym2.mem_toFinset,
          Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact (φ a).2
        · exact (φ b).2
    exact hU_good (f.toHom.mapEdgeSet e₁) (f.toHom.mapEdgeSet e₂) hmap_ne (hsub e₁) (hsub e₂) heq
  · exfalso
    push Not at hgood
    let E_col : Fin k → Finset (⊤ : SimpleGraph (Fin n)).edgeSet := fun i ↦
      Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ @id (Fin k) (c edge) = i
    let verts : Finset (⊤ : SimpleGraph (Fin n)).edgeSet → Finset (Fin n) := fun p ↦
      p.biUnion fun edge ↦ edge.1.toFinset
    have hcover : U_all ⊆ Finset.univ.biUnion fun i : Fin k ↦
        ((E_col i).powersetCard 2).biUnion fun p ↦ U_all.filter fun U ↦ verts p ⊆ U := by
      intro U hU
      obtain ⟨e₁, e₂, hne, he₁, he₂, hcol⟩ := hgood U hU
      refine Finset.mem_biUnion.mpr ⟨c e₁, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨{e₁, e₂}, ?_, Finset.mem_filter.mpr ⟨hU, ?_⟩⟩⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hne⟩
        intro edge hedge
        simp only [Finset.mem_insert, Finset.mem_singleton] at hedge
        rcases hedge with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol.symm⟩
      · intro v hv
        simp only [verts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with ⟨edge, rfl | rfl, hv'⟩
        · exact he₁ hv'
        · exact he₂ hv'
    have hcard_all : U_all.card = n.choose m := by simp [U_all]
    have hcard_le :
        U_all.card ≤ ∑ i : Fin k, ∑ p ∈ (E_col i).powersetCard 2,
          (U_all.filter fun U ↦ verts p ⊆ U).card := by
      calc U_all.card
          ≤ (Finset.univ.biUnion fun i : Fin k ↦ ((E_col i).powersetCard 2).biUnion
              fun p ↦ U_all.filter fun U ↦ verts p ⊆ U).card := Finset.card_le_card hcover
        _ ≤ ∑ i : Fin k, (((E_col i).powersetCard 2).biUnion
              fun p ↦ U_all.filter fun U ↦ verts p ⊆ U).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin k, ∑ p ∈ (E_col i).powersetCard 2,
              (U_all.filter fun U ↦ verts p ⊆ U).card :=
            Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
    have hterm_le : ∀ i : Fin k, ∀ p ∈ (E_col i).powersetCard 2,
        (U_all.filter fun U ↦ verts p ⊆ U).card ≤ (n - 3).choose (m - 3) := by
      intro i p hp
      rw [Finset.mem_powersetCard] at hp
      obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hp.2
      have hverts : verts {e₁, e₂} = e₁.1.toFinset ∪ e₂.1.toFinset := by simp [verts]
      have h3 : 3 ≤ (verts {e₁, e₂}).card := by
        rw [hverts]
        exact three_le_card_union_toFinset hne
      exact card_powersetCard_filter_subset_le hm hmn h3
    have hsum_le :
        ∑ i : Fin k, ∑ p ∈ (E_col i).powersetCard 2, (U_all.filter fun U ↦ verts p ⊆ U).card ≤
          (∑ i : Fin k, (e i).choose 2) * (n - 3).choose (m - 3) := by
      calc ∑ i : Fin k, ∑ p ∈ (E_col i).powersetCard 2, (U_all.filter fun U ↦ verts p ⊆ U).card
          ≤ ∑ i : Fin k, ∑ _ ∈ (E_col i).powersetCard 2, (n - 3).choose (m - 3) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p hp ↦ hterm_le i p hp
        _ = ∑ i : Fin k, (e i).choose 2 * (n - 3).choose (m - 3) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
              hasColorDistribution_iff.mp hc i]
        _ = (∑ i : Fin k, (e i).choose 2) * (n - 3).choose (m - 3) :=
            (Finset.sum_mul ..).symm
    omega

end LinearLowerBound

/-! ### 2. General Asymptotic Lower Bound -/

section GeneralLower

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' n.even_mul_pred_self.two_dvd]

private lemma isNGoodSequence_balanced {n k : ℕ} (hk : 0 < k) :
    IsNGoodSequence n k
      (fun i : Fin k ↦ n.choose 2 / k + if i.val < n.choose 2 % k then 1 else 0) := by
  rw [isNGoodSequence_iff]
  set q := n.choose 2 / k
  set r := n.choose 2 % k
  have hr : r < k := Nat.mod_lt _ hk
  have hsum :
      ∑ i : Fin k, (q + if i.val < r then 1 else 0) =
        ∑ _ : Fin k, q + ∑ i : Fin k, (if i.val < r then 1 else 0) :=
    Finset.sum_add_distrib
  have hconst : ∑ _ : Fin k, q = k * q := by simp
  have hind : ∑ i : Fin k, (if i.val < r then 1 else 0) = r := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hbij :
        (Finset.univ.filter fun i : Fin k ↦ i.val < r).card =
          (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, j.isLt.trans hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
    rw [hbij, Finset.card_fin]
  rw [hsum, hconst, hind, Nat.div_add_mod]

private lemma not_isRainbowFree_of_card_le_two {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hm : Fintype.card W ≤ 2) {n k : ℕ} (hn : 2 ≤ n)
    (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) : ¬ IsRainbowFree H c := by
  classical
  rw [isRainbowFree_iff]
  push Not
  have hle : Fintype.card W ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  let f : H.Copy (⊤ : SimpleGraph (Fin n)) :=
    ⟨⟨emb, fun {u v} huv ↦ emb.injective.ne (H.ne_of_adj huv)⟩, emb.injective⟩
  refine ⟨f, fun e₁ e₂ _ ↦ ?_⟩
  have hedge_le : Fintype.card H.edgeSet ≤ 1 := by
    rw [← H.edgeFinset_card]
    have h1 := H.card_edgeFinset_le_card_choose_two
    have h2 : (Fintype.card W).choose 2 ≤ 1 := by
      have : Fintype.card W = 0 ∨ Fintype.card W = 1 ∨ Fintype.card W = 2 := by omega
      rcases this with h | h | h <;> simp [h]
    omega
  have : Subsingleton H.edgeSet := Fintype.card_le_one_iff_subsingleton.mp hedge_le
  exact Subsingleton.elim e₁ e₂

/-- **General asymptotic lower bound**: for every finite nonempty graph
`H` on `m` vertices, `⌈k / m³⌉ ≤ rainbowColorThreshold H k` for all sufficiently large `k`. -/
theorem general_lower {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    ∃ K : ℕ, ∀ k ≥ K,
      ((Nat.ceil ((k : ℝ) / ((Fintype.card W : ℝ) ^ 3)) : ℕ) : ℕ∞) ≤
        rainbowColorThreshold H k := by
  set m := Fintype.card W
  have hm_pos : 0 < m := Fintype.card_pos
  by_cases hm3 : m ≤ 2
  · refine ⟨1, fun k hk ↦ ?_⟩
    have htop : rainbowColorThreshold H k = ⊤ := by
      rw [rainbowColorThreshold_eq_top_iff]
      intro N hreal
      let n := max N 2
      let e : Fin k → ℕ := fun i ↦ if i.val = 0 then n.choose 2 else 0
      have he : IsNGoodSequence n k e := by
        rw [isNGoodSequence_iff]
        have hk0 : (⟨0, hk⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase Finset.univ e hk0]
        have hsum0 : ∑ i ∈ Finset.univ.erase ⟨0, hk⟩, e i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : i ≠ ⟨0, hk⟩ := (Finset.mem_erase.mp hi).1
          have hval : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [e, hval]
        simp [e, hsum0]
      obtain ⟨c, _, hrf⟩ := hreal n (le_max_left N 2) e he
      exact not_isRainbowFree_of_card_le_two H hm3 (le_max_right N 2) c hrf
    rw [htop]
    exact le_top
  · have hm : 3 ≤ m := by omega
    refine ⟨8 * m ^ 6, fun k hk ↦ ?_⟩
    have hm3_pos : 0 < m ^ 3 := pow_pos hm_pos 3
    set n := k / m ^ 3
    have hn_ge : 8 * m ^ 3 ≤ n := by
      rw [Nat.le_div_iff_mul_le hm3_pos]
      calc 8 * m ^ 3 * m ^ 3 = 8 * m ^ 6 := by ring
        _ ≤ k := hk
    have hmn : m ≤ n := by
      have hm_le_pow : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
      omega
    have hk_pos : 0 < k := by
      have : 0 < 8 * m ^ 6 := by positivity
      omega
    have hk_lt : k < (n + 1) * m ^ 3 := by
      have hdiv : m ^ 3 * n + k % m ^ 3 = k := Nat.div_add_mod k (m ^ 3)
      have hmod := Nat.mod_lt k hm3_pos
      nlinarith
    have hn_mul_le : n * m ^ 3 ≤ k := Nat.div_mul_le_self k (m ^ 3)
    have hkn : k ≤ n.choose 2 := by
      have h2ch := two_mul_choose_two n
      have hn216 : 216 ≤ n := by
        have : 27 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
        omega
      have hmul1 : 8 * m ^ 3 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn_ge
      have hmul2 : 2 * (n + 1) ≤ 8 * (n - 1) := by omega
      have hmul3 : 2 * (n + 1) * m ^ 3 ≤ 8 * (n - 1) * m ^ 3 :=
        Nat.mul_le_mul_right (m ^ 3) hmul2
      nlinarith
    set q := n.choose 2 / k
    let e : Fin k → ℕ := fun i ↦ q + if i.val < n.choose 2 % k then 1 else 0
    have he : IsNGoodSequence n k e := isNGoodSequence_balanced hk_pos
    have hq_pos : 1 ≤ q := Nat.div_pos hkn hk_pos
    have hbound_nat :
        (∑ i : Fin k, (e i).choose 2) * (m * (m - 1) * (m - 2)) < n * (n - 1) * (n - 2) := by
      have hterm : ∀ i : Fin k, (e i).choose 2 ≤ q * q := by
        intro i
        have hei : e i ≤ q + 1 := by
          dsimp only [e]
          split_ifs <;> omega
        have hch_le : (e i).choose 2 ≤ (q + 1).choose 2 := Nat.choose_le_choose 2 hei
        have h2q : 2 * (q + 1).choose 2 = (q + 1) * q := two_mul_choose_two (q + 1)
        have hmul_le : (q + 1) * q ≤ 2 * (q * q) := by nlinarith
        omega
      have hsum_le : ∑ i : Fin k, (e i).choose 2 ≤ k * (q * q) := by
        calc ∑ i : Fin k, (e i).choose 2
            ≤ ∑ _ : Fin k, (q * q) := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = k * (q * q) := by simp
      have hk_sum_le : k * ∑ i : Fin k, (e i).choose 2 ≤ n.choose 2 * n.choose 2 := by
        have hkq : k * q ≤ n.choose 2 := Nat.mul_div_le (n.choose 2) k
        calc k * ∑ i : Fin k, (e i).choose 2
            ≤ k * (k * (q * q)) := Nat.mul_le_mul_left k hsum_le
          _ = (k * q) * (k * q) := by ring
          _ ≤ n.choose 2 * n.choose 2 := Nat.mul_le_mul hkq hkq
      have hm_lt : m * (m - 1) * (m - 2) < m ^ 3 := by
        have hm1 : m - 1 < m := by omega
        have hm2 : m - 2 < m := by omega
        have h1 : m * (m - 1) < m * m := Nat.mul_lt_mul_of_pos_left hm1 hm_pos
        have h2 : m * (m - 1) * (m - 2) < m * m * m := by nlinarith
        simpa [pow_three, mul_assoc] using h2
      have hn_lt : n - 1 < 4 * (n - 2) := by omega
      have hn_pos2 : 0 < n ^ 2 * (n - 1) := by
        have hn0 : 0 < n := by omega
        have hn1 : 0 < n - 1 := by omega
        positivity
      have h4ch : 4 * (n.choose 2 * n.choose 2) = n ^ 2 * (n - 1) * (n - 1) := by
        have h2 := two_mul_choose_two n
        calc 4 * (n.choose 2 * n.choose 2)
            = (2 * n.choose 2) * (2 * n.choose 2) := by ring
          _ = (n * (n - 1)) * (n * (n - 1)) := by rw [h2]
          _ = n ^ 2 * (n - 1) * (n - 1) := by ring
      have h4k_lt :
          4 * k * ((∑ i : Fin k, (e i).choose 2) * (m * (m - 1) * (m - 2))) <
            4 * k * (n * (n - 1) * (n - 2)) := by
        calc 4 * k * ((∑ i : Fin k, (e i).choose 2) * (m * (m - 1) * (m - 2)))
            = 4 * (k * ∑ i : Fin k, (e i).choose 2) * (m * (m - 1) * (m - 2)) := by ring
          _ ≤ 4 * (n.choose 2 * n.choose 2) * (m * (m - 1) * (m - 2)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hk_sum_le)
          _ = n ^ 2 * (n - 1) * ((n - 1) * (m * (m - 1) * (m - 2))) := by
              rw [h4ch]; ring
          _ < n ^ 2 * (n - 1) * (4 * (n - 2) * m ^ 3) := by
              refine Nat.mul_lt_mul_of_pos_left ?_ hn_pos2
              exact Nat.mul_lt_mul'' hn_lt hm_lt
          _ = 4 * (n * m ^ 3) * (n * (n - 1) * (n - 2)) := by ring
          _ ≤ 4 * k * (n * (n - 1) * (n - 2)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hn_mul_le)
      exact Nat.lt_of_mul_lt_mul_left h4k_lt
    have hm_prod_pos : (0 : ℝ) < ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by
      have hm1 : 0 < m - 1 := by omega
      have hm2 : 0 < m - 2 := by omega
      have hprod : 0 < m * (m - 1) * (m - 2) := by positivity
      exact_mod_cast hprod
    have hbound :
        (∑ i : Fin k, ((e i).choose 2 : ℝ)) <
          ((n * (n - 1) * (n - 2) : ℕ) : ℝ) / ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hm_prod_pos, ← Nat.cast_sum]
      exact_mod_cast hbound_nat
    have hnot_real : ¬ RealizesAllDistributions H k n := by
      intro hreal
      obtain ⟨c, hc_dist, hc_rf⟩ := hreal n le_rfl e he
      have hcopy := linear_lower_bound hm hmn hbound hc_dist
      let φ := Fintype.equivFin W
      let f : H.Copy (⊤ : SimpleGraph (Fin m)) :=
        ⟨⟨φ, fun {u v} huv ↦ φ.injective.ne (H.ne_of_adj huv)⟩, φ.injective⟩
      have hrf_top : IsRainbowFree (⊤ : SimpleGraph (Fin m)) c := hc_rf.mono_left f
      rw [isRainbowFree_iff] at hrf_top
      rw [SimpleGraph.hasRainbowCopy_labelGraph_iff] at hcopy
      obtain ⟨g, hg⟩ := hcopy
      exact hrf_top g hg
    have hle_thresh : ((n + 1 : ℕ) : ℕ∞) ≤ rainbowColorThreshold H k := by
      rw [le_rainbowColorThreshold_iff]
      intro N hN hrealN
      exact hnot_real (hrealN.mono (by omega))
    have hceil_le : Nat.ceil ((k : ℝ) / ((m : ℝ) ^ 3)) ≤ n + 1 := by
      rw [Nat.ceil_le]
      have hm3_real : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
      rw [div_le_iff₀ hm3_real]
      exact_mod_cast hk_lt.le
    exact (Nat.cast_le.mpr hceil_le).trans hle_thresh

/-- Real-valued formulation of `general_lower`: for all sufficiently large `k`, no `N : ℕ` with
`N < k / (Fintype.card W) ^ 3` satisfies `RealizesAllDistributions H k N`. -/
theorem general_lower_real {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ N : ℕ,
      (N : ℝ) < (k : ℝ) / ((Fintype.card W : ℝ) ^ 3) → ¬ RealizesAllDistributions H k N := by
  obtain ⟨K, hK⟩ := general_lower H
  refine ⟨K, fun k hk N hN ↦ ?_⟩
  have hceil := hK k hk
  rw [le_rainbowColorThreshold_iff] at hceil
  refine hceil N ?_
  have hlt_real : (N : ℝ) < (Nat.ceil ((k : ℝ) / ((Fintype.card W : ℝ) ^ 3)) : ℝ) :=
    hN.trans_le (Nat.le_ceil _)
  exact_mod_cast hlt_real

end GeneralLower

/-! ### 3. Upper Bound for Graphs of Minimum Degree at Least 3 -/

section MinDegreeThree

private lemma card_edgeSet_ge_six_of_three_le_minDegree {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree) :
    6 ≤ Fintype.card H.edgeSet := by
  have hne : Nonempty W := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : H.minDegree = 0 := SimpleGraph.minDegree_of_subsingleton H
    omega
  obtain ⟨v₀⟩ := hne
  have hW4 : 4 ≤ Fintype.card W := by
    have h1 : 3 ≤ H.degree v₀ := hdeg.trans (H.minDegree_le_degree v₀)
    have h2 : H.degree v₀ < Fintype.card W := H.degree_lt_card_verts v₀
    omega
  have hsum : 3 * Fintype.card W ≤ ∑ v : W, H.degree v := by
    calc 3 * Fintype.card W
        = ∑ _ : W, 3 := by simp [mul_comm]
      _ ≤ ∑ v : W, H.degree v :=
          Finset.sum_le_sum fun v _ ↦ hdeg.trans (H.minDegree_le_degree v)
  have htw := H.sum_degrees_eq_twice_card_edges
  have hcard : H.edgeFinset.card = Fintype.card H.edgeSet := H.edgeFinset_card
  omega

private lemma choose_two_add (m t : ℕ) :
    (m + t).choose 2 = m.choose 2 + t.choose 2 + t * m := by
  have h1 : 2 * (m + t).choose 2 = (m + t) * (m + t - 1) := two_mul_choose_two (m + t)
  have h2 : 2 * m.choose 2 = m * (m - 1) := two_mul_choose_two m
  have h3 : 2 * t.choose 2 = t * (t - 1) := two_mul_choose_two t
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases ht : t = 0
    · subst ht; simp
    · zify [Nat.one_le_iff_ne_zero.mpr hm, Nat.one_le_iff_ne_zero.mpr ht,
        (by omega : 1 ≤ m + t)] at h1 h2 h3 ⊢
      linarith

private lemma step_edge_diff (n t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    t.choose 2 + t * (n - t) =
      (t - 1).choose 2 + (t - 1) * (n - (t - 1)) + (n - t) := by
  have h1 : 2 * t.choose 2 = t * (t - 1) := two_mul_choose_two t
  have h2 : 2 * (t - 1).choose 2 = (t - 1) * (t - 2) := by
    simpa [Nat.sub_sub] using two_mul_choose_two (t - 1)
  zify [ht1, htn, (by omega : t - 1 ≤ n)] at h1 h2 ⊢
  by_cases ht2 : 2 ≤ t
  · zify [ht2] at h2
    linarith
  · have ht_eq : t = 1 := by omega
    subst ht_eq
    simp

private lemma div_edge_cut_bound {n k e_min : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hmin : k * e_min ≤ n.choose 2) :
    1 ≤ n / k ∧ e_min ≤ (n / k).choose 2 + (n / k) * (n - n / k) := by
  let q := n / k
  let r := n % k
  have hdiv : q * k + r = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n k
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hk).mpr (by linarith)
  have hq1 : 1 ≤ q := by omega
  have hr_lt : r < k := Nat.mod_lt n hk
  have hqn : q ≤ n := Nat.div_le_self n k
  have h1_le_n : 1 ≤ n := by omega
  have h2_q : 2 * q.choose 2 = q * (q - 1) := two_mul_choose_two q
  have h2_n : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
  have nineq_z : (n : ℤ) * ((n : ℤ) - 1) ≤
      (k : ℤ) * ((q : ℤ) * ((q : ℤ) - 1) + 2 * (q : ℤ) * ((n : ℤ) - (q : ℤ))) := by
    have hdiv_z : (n : ℤ) = (q : ℤ) * (k : ℤ) + (r : ℤ) := by exact_mod_cast hdiv.symm
    have hq_z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    have hr0_z : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    have hrk_z : (r : ℤ) ≤ (k : ℤ) - 1 := by exact_mod_cast Nat.le_sub_one_of_lt hr_lt
    have hk_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hprod_r : (r : ℤ) * ((r : ℤ) - 1) ≤ (k : ℤ) * ((k : ℤ) - 1) := by nlinarith
    have hprod_q : (k : ℤ) * ((k : ℤ) - 1) ≤ (q : ℤ) ^ 2 * (k : ℤ) * ((k : ℤ) - 1) := by
      have hqsq : (1 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
      have hkk : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) := by nlinarith
      nlinarith
    have hid :
        (k : ℤ) * ((q : ℤ) * ((q : ℤ) - 1) + 2 * (q : ℤ) * ((n : ℤ) - (q : ℤ))) -
          (n : ℤ) * ((n : ℤ) - 1) =
          (q : ℤ) ^ 2 * (k : ℤ) * ((k : ℤ) - 1) - (r : ℤ) * ((r : ℤ) - 1) := by
      rw [hdiv_z]
      ring
    linarith
  have nineq : n * (n - 1) ≤ k * (2 * (q.choose 2 + q * (n - q))) := by
    have hrhs : 2 * (q.choose 2 + q * (n - q)) = q * (q - 1) + 2 * q * (n - q) := by
      rw [Nat.mul_add, h2_q]
      ring
    rw [hrhs]
    zify [hq1, hqn, h1_le_n] at nineq_z ⊢
    exact nineq_z
  have h2k_pos : 0 < 2 * k := by omega
  have h2mul : 2 * k * e_min ≤ 2 * k * (q.choose 2 + q * (n - q)) := by
    calc 2 * k * e_min
        = 2 * (k * e_min) := by ring
      _ ≤ 2 * n.choose 2 := Nat.mul_le_mul_left 2 hmin
      _ = n * (n - 1) := h2_n
      _ ≤ k * (2 * (q.choose 2 + q * (n - q))) := nineq
      _ = 2 * k * (q.choose 2 + q * (n - q)) := by ring
  exact ⟨hq1, Nat.le_of_mul_le_mul_left h2mul h2k_pos⟩

private lemma card_fin_filter_lt {N a : ℕ} (ha : a ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ x.val < a).card = a := by
  have hbij :
      (Finset.univ.filter fun x : Fin N ↦ x.val < a).card =
        (Finset.univ : Finset (Fin a)).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
      (fun y _ ↦ ⟨⟨y.val, y.isLt.trans_le ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, Fin.ext rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_filter_ge {N a : ℕ} (ha : a ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ a ≤ x.val).card = N - a := by
  have hbij :
      (Finset.univ.filter fun x : Fin N ↦ a ≤ x.val).card =
        (Finset.univ : Finset (Fin (N - a))).card := by
    refine Finset.card_bij
      (fun x hx ↦ ⟨x.val - a, by
        have hlt := x.isLt
        have hle := (Finset.mem_filter.mp hx).2
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hv : x₁.val - a = x₂.val - a := Fin.mk.inj heq
        exact Fin.ext (by omega))
      (fun y _ ↦ by
        have hy := y.isLt
        exact ⟨⟨y.val + a, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left a y.val⟩, Fin.ext (by simp)⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma exists_rainbowFree_succ_of_zero {W : Type*} (H : SimpleGraph W) {k : ℕ}
    (ih : ∀ {n : ℕ}, 2 * k ≤ n → ∀ {e : Fin k → ℕ}, IsNGoodSequence n k e →
      ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        HasColorDistribution c e ∧ IsRainbowFree H c)
    {n : ℕ} (hn : 2 * (k + 1) ≤ n) {e : Fin (k + 1) → ℕ} (he : IsNGoodSequence n (k + 1) e)
    (i₀ : Fin (k + 1)) (hi₀ : e i₀ = 0) :
    ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin (k + 1)),
      HasColorDistribution c e ∧ IsRainbowFree H c := by
  let e' : Fin k → ℕ := e ∘ i₀.succAbove
  have he' : IsNGoodSequence n k e' := by
    rw [isNGoodSequence_iff] at he ⊢
    have hsum := Fin.sum_univ_succAbove e i₀
    have he'_sum : ∑ j : Fin k, e' j = ∑ j : Fin k, e (i₀.succAbove j) := rfl
    omega
  obtain ⟨c', hc'dist, hc'rf⟩ := ih (by omega) he'
  refine ⟨c'.compRight i₀.succAbove, fun i ↦ ?_, hc'rf.compRight i₀.succAbove⟩
  by_cases hi : i = i₀
  · rw [hi]
    have hemp : (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id (Fin (k + 1)) ((c'.compRight i₀.succAbove) edge) = i₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro edge _
      dsimp only [id_eq]
      rw [SimpleGraph.EdgeLabeling.compRight_apply]
      exact Fin.succAbove_ne i₀ _
    rw [hemp, Finset.card_empty, hi₀]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    have hfilt :
        (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin (k + 1)) ((c'.compRight i₀.succAbove) edge) = i₀.succAbove j) =
        Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k) (c' edge) = j := by
      ext edge
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, id_eq,
        SimpleGraph.EdgeLabeling.compRight_apply, Fin.succAbove_right_injective.eq_iff]
    rw [hfilt, hc'dist j]
    rfl

private lemma exists_rainbowFree_succ_of_pos {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree) {k : ℕ}
    (hk5 : 5 ≤ k)
    (ih : ∀ {n : ℕ}, 2 * k ≤ n → ∀ {e : Fin k → ℕ}, IsNGoodSequence n k e →
      ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        HasColorDistribution c e ∧ IsRainbowFree H c)
    {n : ℕ} (hn : 2 * (k + 1) ≤ n) {e : Fin (k + 1) → ℕ} (he : IsNGoodSequence n (k + 1) e)
    (hpos : ∀ i : Fin (k + 1), 0 < e i) :
    ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin (k + 1)),
      HasColorDistribution c e ∧ IsRainbowFree H c := by
  classical
  obtain ⟨i_min, _, hi_min⟩ := Finset.univ.exists_min_image e Finset.univ_nonempty
  have herase_ne : (Finset.univ.erase i_min).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨i_max, hi_max_mem, hi_max⟩ := (Finset.univ.erase i_min).exists_max_image e herase_ne
  have hne_mm : i_max ≠ i_min := (Finset.mem_erase.mp hi_max_mem).1
  have hle_all : ∀ j : Fin (k + 1), e j ≤ e i_max := by
    intro j
    by_cases hj : j = i_min
    · subst hj
      exact hi_min i_max (Finset.mem_univ i_max)
    · exact hi_max j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hsum_e : ∑ i : Fin (k + 1), e i = n.choose 2 := isNGoodSequence_iff.mp he
  have hmin_mul : (k + 1) * e i_min ≤ n.choose 2 := by
    calc (k + 1) * e i_min = ∑ _ : Fin (k + 1), e i_min := by simp
      _ ≤ ∑ i : Fin (k + 1), e i := Finset.sum_le_sum fun i _ ↦ hi_min i (Finset.mem_univ i)
      _ = n.choose 2 := hsum_e
  have hmax_mul : n.choose 2 ≤ (k + 1) * e i_max := by
    calc n.choose 2 = ∑ i : Fin (k + 1), e i := hsum_e.symm
      _ ≤ ∑ _ : Fin (k + 1), e i_max := Finset.sum_le_sum fun i _ ↦ hle_all i
      _ = (k + 1) * e i_max := by simp
  have hn1_le_max : n - 1 ≤ e i_max := by
    have h2ch := two_mul_choose_two n
    have h1 : 2 * (k + 1) * (n - 1) ≤ 2 * (k + 1) * e i_max := by
      calc 2 * (k + 1) * (n - 1)
          ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn
        _ = 2 * n.choose 2 := h2ch.symm
        _ ≤ 2 * ((k + 1) * e i_max) := Nat.mul_le_mul_left 2 hmax_mul
        _ = 2 * (k + 1) * e i_max := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hdiv_bound := div_edge_cut_bound (Nat.succ_pos k) hn hmin_mul
  have hex_t : ∃ t : ℕ, 1 ≤ t ∧ e i_min ≤ t.choose 2 + t * (n - t) := ⟨n / (k + 1), hdiv_bound⟩
  set t := Nat.find hex_t
  have ht_spec : 1 ≤ t ∧ e i_min ≤ t.choose 2 + t * (n - t) := Nat.find_spec hex_t
  have ht1 : 1 ≤ t := ht_spec.1
  have ht_ge : e i_min ≤ t.choose 2 + t * (n - t) := ht_spec.2
  have ht_le_div : t ≤ n / (k + 1) := Nat.find_min' hex_t hdiv_bound
  have hkt_le_n : (k + 1) * t ≤ n := by
    calc (k + 1) * t ≤ (k + 1) * (n / (k + 1)) := Nat.mul_le_mul_left (k + 1) ht_le_div
      _ ≤ n := Nat.mul_div_le n (k + 1)
  have htn : t ≤ n := le_trans (Nat.le_mul_of_pos_left t (Nat.succ_pos k)) hkt_le_n
  set m := n - t
  have hm_ge : 2 * k ≤ m := by
    have hmul : (k + 1) * (2 * k) ≤ (k + 1) * m := by
      have h1 : (k + 1) * (2 * k) ≤ k * n := by
        calc (k + 1) * (2 * k) = k * (2 * (k + 1)) := by ring
          _ ≤ k * n := Nat.mul_le_mul_left k hn
      have h2 : k * n ≤ (k + 1) * n - (k + 1) * t := by
        refine Nat.le_sub_of_add_le ?_
        calc k * n + (k + 1) * t ≤ k * n + n := Nat.add_le_add_left hkt_le_n (k * n)
          _ = (k + 1) * n := by ring
      have h3 : (k + 1) * n - (k + 1) * t = (k + 1) * m := (Nat.mul_sub_left_distrib _ _ _).symm
      omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
  have ht_pred : (t - 1).choose 2 + (t - 1) * (n - (t - 1)) < e i_min := by
    by_cases ht2 : 2 ≤ t
    · have hmin_fail := Nat.find_min hex_t (show t - 1 < t by omega)
      push Not at hmin_fail
      exact hmin_fail (by omega)
    · have ht_eq : t = 1 := by omega
      simpa [ht_eq] using hpos i_min
  have hstep_eq :
      t.choose 2 + t * m = (t - 1).choose 2 + (t - 1) * (n - (t - 1)) + m :=
    step_edge_diff n t ht1 htn
  set diff := t.choose 2 + t * m - e i_min
  have hdiff_lt_m : diff < m := by omega
  have hm_lt_n : m ≤ n - 1 := Nat.sub_le_sub_left ht1 n
  have hdiff_le_max : diff ≤ e i_max := by omega
  obtain ⟨j_max, hj_max⟩ := Fin.exists_succAbove_eq hne_mm
  let e' : Fin k → ℕ := fun j ↦ if j = j_max then e i_max - diff else e (i_min.succAbove j)
  have he' : IsNGoodSequence m k e' := by
    rw [isNGoodSequence_iff]
    have hsum_succ : ∑ j : Fin k, e (i_min.succAbove j) = n.choose 2 - e i_min := by
      have h := Fin.sum_univ_succAbove e i_min
      omega
    have hsum_e' : ∑ j : Fin k, e' j + diff = ∑ j : Fin k, e (i_min.succAbove j) := by
      have hj_mem : j_max ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ e' hj_mem,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ e (i_min.succAbove j)) hj_mem]
      have hrest :
          ∑ j ∈ Finset.univ.erase j_max, e' j =
            ∑ j ∈ Finset.univ.erase j_max, e (i_min.succAbove j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j_max := (Finset.mem_erase.mp hj).1
        simp [e', hne]
      rw [hrest]
      have hjv : e' j_max = e i_max - diff := by simp [e']
      rw [hjv, hj_max]
      omega
    have hch_n : n.choose 2 = m.choose 2 + t.choose 2 + t * m := by
      have hmt : m + t = n := Nat.sub_add_cancel htn
      rw [← hmt, choose_two_add m t]
    omega
  obtain ⟨c', hc'dist, hc'rf⟩ := ih hm_ge he'
  let E := (⊤ : SimpleGraph (Fin n)).edgeSet
  let E' := (⊤ : SimpleGraph (Fin m)).edgeSet
  let E_low : Finset E := Finset.univ.filter fun edge ↦ ∀ x : Fin n, x ∈ edge.1 → x.val < m
  let E_high : Finset E := Finset.univ \ E_low
  have hm_pos : 0 < m := by omega
  let emb : Fin m ↪ Fin n := Fin.castLEEmb (Nat.sub_le n t)
  let embEdge : E' → E :=
    SimpleGraph.Hom.mapEdgeSet ⟨emb, fun {_ _} hab ↦ emb.injective.ne hab⟩
  have hemb_inj : Function.Injective embEdge :=
    SimpleGraph.Hom.mapEdgeSet.injective _ emb.injective
  have hemb_mem : ∀ edge' : E', embEdge edge' ∈ E_low := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      simp only [embEdge, SimpleGraph.Hom.mapEdgeSet_coe, Sym2.map_mk, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> simp [emb]
  let clamp : Fin n → Fin m := fun x ↦ if hx : x.val < m then ⟨x.val, hx⟩ else ⟨0, hm_pos⟩
  let lowMap : ∀ edge : E, edge ∈ E_low → E' := fun edge h ↦
    ⟨edge.1.map clamp, by
      rcases edge with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        change Sym2.map clamp s(u, v) ∈ (⊤ : SimpleGraph (Fin m)).edgeSet
        rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        simp only [E_low, Finset.mem_filter, Finset.mem_univ, true_and] at h
        have hu : u.val < m := h u (Sym2.mem_mk_left u v)
        have hv : v.val < m := h v (Sym2.mem_mk_right u v)
        intro heq
        apply hs
        have hu' : (clamp u).val = u.val := by simp [clamp, hu]
        have hv' : (clamp v).val = v.val := by simp [clamp, hv]
        exact Fin.ext (hu'.symm.trans ((congrArg Fin.val heq).trans hv'))⟩
  have hlow_emb : ∀ edge' : E', lowMap (embEdge edge') (hemb_mem edge') = edge' := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      apply Subtype.ext
      simp [lowMap, embEdge, clamp, emb]
  have hemb_low : ∀ (edge : E) (h : edge ∈ E_low), embEdge (lowMap edge h) = edge := by
    rintro ⟨s, hs⟩ h
    induction s using Sym2.ind with
    | _ u v =>
      apply Subtype.ext
      simp only [E_low, Finset.mem_filter, Finset.mem_univ, true_and] at h
      have hu : u.val < m := h u (Sym2.mem_mk_left u v)
      have hv : v.val < m := h v (Sym2.mem_mk_right u v)
      have hcu : emb (clamp u) = u := Fin.ext (by simp [emb, clamp, hu])
      have hcv : emb (clamp v) = v := Fin.ext (by simp [emb, clamp, hv])
      simp [embEdge, lowMap, hcu, hcv]
  have hE_low_card : E_low.card = m.choose 2 := by
    have hbij : (Finset.univ : Finset E').card = E_low.card := by
      refine Finset.card_bij (fun edge' _ ↦ embEdge edge') (fun edge' _ ↦ hemb_mem edge')
        (fun _ _ _ _ h ↦ hemb_inj h) (fun edge h ↦ ⟨lowMap edge h, Finset.mem_univ _,
          hemb_low edge h⟩)
    rw [← hbij, Finset.card_univ, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hE_high_card : E_high.card = t.choose 2 + t * m := by
    have hsub : E_low ⊆ Finset.univ := Finset.subset_univ _
    have hE_card : (Finset.univ : Finset E).card = n.choose 2 := by
      rw [Finset.card_univ, ← SimpleGraph.edgeFinset_card,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hsdiff : E_high.card = n.choose 2 - m.choose 2 := by
      dsimp only [E_high]
      rw [Finset.card_sdiff_of_subset hsub, hE_card, hE_low_card]
    have hch_n : n.choose 2 = m.choose 2 + t.choose 2 + t * m := by
      have hmt : m + t = n := Nat.sub_add_cancel htn
      rw [← hmt, choose_two_add m t]
    omega
  let φ_high : E_high ≃ Fin E_high.card :=
    (Fintype.equivFin E_high).trans (finCongr (Fintype.card_coe E_high))
  let c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin (k + 1)) := fun edge ↦
    if h : edge ∈ E_low then
      i_min.succAbove (c' (lowMap edge h))
    else
      if (φ_high ⟨edge, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val < e i_min then
        i_min
      else
        i_max
  refine ⟨c, ?_, ?_⟩
  · intro i
    have hsplit :
        (Finset.univ.filter fun edge : E ↦ @id (Fin (k + 1)) (c edge) = i).card =
          (E_low.filter fun edge : E ↦ c edge = i).card +
            (E_high.filter fun edge : E ↦ c edge = i).card := by
      have hdisj : Disjoint (E_low.filter fun edge : E ↦ c edge = i)
          (E_high.filter fun edge : E ↦ c edge = i) :=
        Finset.disjoint_left.mpr fun edge h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext edge
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq, Finset.mem_union,
        E_high, Finset.mem_sdiff]
      by_cases h : edge ∈ E_low <;> simp [h]
    have hlow_card : ∀ j : Fin k,
        (E_low.filter fun edge : E ↦ c edge = i_min.succAbove j).card = e' j := by
      intro j
      have hbij :
          (Finset.univ.filter fun edge' : E' ↦ @id (Fin k) (c' edge') = j).card =
            (E_low.filter fun edge : E ↦ c edge = i_min.succAbove j).card := by
        refine Finset.card_bij (fun edge' _ ↦ embEdge edge')
          (fun edge' hedge' ↦ ?_) (fun _ _ _ _ h ↦ hemb_inj h) (fun edge hedge ↦ ?_)
        · rw [Finset.mem_filter] at hedge' ⊢
          refine ⟨hemb_mem edge', ?_⟩
          dsimp only [c]
          simp only [hemb_mem edge', ↓reduceDIte, hlow_emb edge']
          exact congrArg i_min.succAbove hedge'.2
        · rw [Finset.mem_filter] at hedge
          refine ⟨lowMap edge hedge.1, ?_, hemb_low edge hedge.1⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hc_eq := hedge.2
          dsimp only [c] at hc_eq
          simp only [hedge.1, ↓reduceDIte] at hc_eq
          exact Fin.succAbove_right_injective hc_eq
      rw [← hbij, hc'dist j]
    rw [hsplit]
    by_cases him : i = i_min
    · rw [him]
      have h1 : (E_low.filter fun edge : E ↦ c edge = i_min).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro edge hedge
        dsimp only [c]
        simp only [hedge, ↓reduceDIte]
        exact Fin.succAbove_ne i_min _
      have h2 : (E_high.filter fun edge : E ↦ c edge = i_min).card = e i_min := by
        have hbij :
            (E_high.filter fun edge : E ↦ c edge = i_min).card =
              (Finset.univ.filter fun x : Fin E_high.card ↦ x.val < e i_min).card := by
          refine Finset.card_bij
            (fun edge hedge ↦ φ_high ⟨edge, (Finset.mem_filter.mp hedge).1⟩)
            (fun edge hedge ↦ ?_)
            (fun edge₁ _ edge₂ _ heq ↦ congrArg Subtype.val (φ_high.injective heq))
            (fun x hx ↦ ?_)
          · rw [Finset.mem_filter] at hedge ⊢
            have hnot : edge ∉ E_low := (Finset.mem_sdiff.mp hedge.1).2
            have hceq := hedge.2
            dsimp only [c] at hceq
            simp only [hnot, ↓reduceDIte] at hceq
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hge
            simp only [hge, ↓reduceIte] at hceq
            exact hne_mm hceq
          · rw [Finset.mem_filter] at hx
            refine ⟨(φ_high.symm x).1, Finset.mem_filter.mpr ⟨(φ_high.symm x).2, ?_⟩, ?_⟩
            · have hnot : (φ_high.symm x).1 ∉ E_low :=
                (Finset.mem_sdiff.mp (φ_high.symm x).2).2
              dsimp only [c]
              simp only [hnot, ↓reduceDIte]
              have hval : (φ_high ⟨(φ_high.symm x).1,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩).val = x.val := by simp
              simp only [hval, hx.2, ↓reduceIte]
            · simp
        rw [hbij, card_fin_filter_lt (by omega)]
      rw [h1, h2, zero_add]
    · obtain ⟨j, hj_eq⟩ := Fin.exists_succAbove_eq him
      rw [← hj_eq, hlow_card j]
      by_cases hj : j = j_max
      · have h_imax : i_min.succAbove j = i_max := by rw [hj, hj_max]
        rw [h_imax]
        have he'j : e' j = e i_max - diff := by simp [e', hj]
        have h2 : (E_high.filter fun edge : E ↦ c edge = i_max).card = diff := by
          have hbij :
              (E_high.filter fun edge : E ↦ c edge = i_max).card =
                (Finset.univ.filter fun x : Fin E_high.card ↦ e i_min ≤ x.val).card := by
            refine Finset.card_bij
              (fun edge hedge ↦ φ_high ⟨edge, (Finset.mem_filter.mp hedge).1⟩)
              (fun edge hedge ↦ ?_)
              (fun edge₁ _ edge₂ _ heq ↦ congrArg Subtype.val (φ_high.injective heq))
              (fun x hx ↦ ?_)
            · rw [Finset.mem_filter] at hedge ⊢
              have hnot : edge ∉ E_low := (Finset.mem_sdiff.mp hedge.1).2
              have hceq := hedge.2
              dsimp only [c] at hceq
              simp only [hnot, ↓reduceDIte] at hceq
              refine ⟨Finset.mem_univ _, ?_⟩
              by_contra hlt
              push Not at hlt
              simp only [hlt, ↓reduceIte] at hceq
              exact hne_mm.symm hceq
            · rw [Finset.mem_filter] at hx
              refine ⟨(φ_high.symm x).1, Finset.mem_filter.mpr ⟨(φ_high.symm x).2, ?_⟩, ?_⟩
              · have hnot : (φ_high.symm x).1 ∉ E_low :=
                  (Finset.mem_sdiff.mp (φ_high.symm x).2).2
                dsimp only [c]
                simp only [hnot, ↓reduceDIte]
                have hnotlt : ¬ (φ_high ⟨(φ_high.symm x).1,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩).val < e i_min := by
                  simpa using hx.2
                simp only [hnotlt, ↓reduceIte]
              · simp
          rw [hbij, card_fin_filter_ge (by omega)]
          omega
        rw [he'j, h2]
        omega
      · have hne_max : i_min.succAbove j ≠ i_max := by
          rw [← hj_max]
          exact fun heq ↦ hj (Fin.succAbove_right_injective heq)
        have h1 : e' j = e (i_min.succAbove j) := by simp [e', hj]
        have h2 : (E_high.filter fun edge : E ↦ c edge = i_min.succAbove j).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro edge hedge
          have hnot : edge ∉ E_low := (Finset.mem_sdiff.mp hedge).2
          dsimp only [c]
          simp only [hnot, ↓reduceDIte]
          split_ifs
          · exact fun h ↦ him (h.trans hj_eq).symm
          · exact hne_max.symm
        rw [h1, h2, add_zero]
  · rw [isRainbowFree_iff]
    intro f hinj
    by_cases hlow : ∀ w : W, (f w).val < m
    · let f' : H.Copy (⊤ : SimpleGraph (Fin m)) :=
        ⟨⟨fun w ↦ ⟨(f w).val, hlow w⟩, fun {u v} huv heq ↦
            f.toHom.map_adj huv (Fin.ext (congrArg (Fin.val (n := m)) heq))⟩,
          fun u v heq ↦ f.injective (Fin.ext (congrArg (Fin.val (n := m)) heq))⟩
      rw [isRainbowFree_iff] at hc'rf
      refine hc'rf f' fun e₁ e₂ heq ↦ ?_
      have hinj_sub :
          i_min.succAbove (SimpleGraph.EdgeLabeling.pullback c' f'.toHom e₁) =
            i_min.succAbove (SimpleGraph.EdgeLabeling.pullback c' f'.toHom e₂) :=
        congrArg i_min.succAbove heq
      have hmap_eq : ∀ e0 : H.edgeSet,
          c (f.toHom.mapEdgeSet e0) = i_min.succAbove (c' (f'.toHom.mapEdgeSet e0)) := by
        rintro ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ u v =>
          have he_low : f.toHom.mapEdgeSet ⟨s(u, v), hs⟩ ∈ E_low := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
            simp only [SimpleGraph.Hom.mapEdgeSet_coe, Sym2.map_mk, Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact hlow u
            · exact hlow v
          dsimp only [c]
          simp only [he_low, ↓reduceDIte]
          congr 2
          apply Subtype.ext
          simp [lowMap, f', clamp, hlow u, hlow v]
      have h1 :
          SimpleGraph.EdgeLabeling.pullback c f.toHom e₁ =
            SimpleGraph.EdgeLabeling.pullback c f.toHom e₂ := by
        simp only [SimpleGraph.EdgeLabeling.pullback_apply] at hinj_sub ⊢
        rw [hmap_eq e₁, hmap_eq e₂]
        exact hinj_sub
      exact hinj h1
    · push Not at hlow
      obtain ⟨w, hw⟩ := hlow
      have hdeg_w : 3 ≤ (H.neighborFinset w).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hdeg.trans (H.minDegree_le_degree w)
      have hcard_pair : ({i_min, i_max} : Finset (Fin (k + 1))).card <
          (H.neighborFinset w).card := by
        have h2 : ({i_min, i_max} : Finset (Fin (k + 1))).card ≤ 2 := Finset.card_le_two
        omega
      let g : W → Fin (k + 1) := fun u ↦
        if hu : H.Adj w u then SimpleGraph.EdgeLabeling.pullback c f.toHom ⟨s(w, u), hu⟩
        else i_min
      have hmaps : Set.MapsTo g (H.neighborFinset w) ({i_min, i_max} : Finset (Fin (k + 1))) := by
        intro u hu
        have hadj : H.Adj w u := (H.mem_neighborFinset w u).mp hu
        have hnot : f.toHom.mapEdgeSet ⟨s(w, u), hadj⟩ ∉ E_low := by
          rw [Finset.mem_filter]
          push Not
          intro _
          exact ⟨f w, by simp, hw⟩
        simp only [g, hadj, ↓reduceDIte, SimpleGraph.EdgeLabeling.pullback_apply, Finset.mem_coe]
        dsimp only [c]
        simp only [hnot, ↓reduceDIte]
        split_ifs <;> simp
      obtain ⟨u₁, hu₁, u₂, hu₂, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_pair hmaps
      have hadj₁ : H.Adj w u₁ := (H.mem_neighborFinset w u₁).mp hu₁
      have hadj₂ : H.Adj w u₂ := (H.mem_neighborFinset w u₂).mp hu₂
      simp only [g, hadj₁, hadj₂, ↓reduceDIte] at heq
      have hedge_eq : (⟨s(w, u₁), hadj₁⟩ : H.edgeSet) = ⟨s(w, u₂), hadj₂⟩ := hinj heq
      have hseq : s(w, u₁) = s(w, u₂) := congrArg Subtype.val hedge_eq
      rcases Sym2.eq_iff.mp hseq with ⟨_, hu⟩ | ⟨hwu, _⟩
      · exact hne hu
      · exact (H.ne_of_adj hadj₂) hwu

/-- **Minimum degree 3 upper bound**: if `H` is a finite graph with
`3 ≤ H.minDegree`, `n ≥ 2 * k`, and `e : Fin k → ℕ` is an `n`-good sequence, then there exists a
rainbow `H`-free `k`-edge-colouring of `K_n` with colour distribution `e`. -/
theorem exists_rainbowFree_of_three_le_minDegree {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree)
    {n k : ℕ} (hn : 2 * k ≤ n) {e : Fin k → ℕ} (he : IsNGoodSequence n k e) :
    ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      HasColorDistribution c e ∧ IsRainbowFree H c := by
  induction k generalizing n with
  | zero =>
    obtain ⟨c, hc⟩ := exists_coloring_of_isNGoodSequence he
    refine ⟨c, hc, ?_⟩
    rw [isRainbowFree_iff]
    intro f hinj
    have hle : Fintype.card H.edgeSet ≤ Fintype.card (Fin 0) :=
      Fintype.card_le_of_injective (SimpleGraph.EdgeLabeling.pullback c f.toHom) hinj
    have h6 := card_edgeSet_ge_six_of_three_le_minDegree H hdeg
    rw [Fintype.card_fin] at hle
    omega
  | succ k ih =>
    by_cases hk5 : k + 1 ≤ 5
    · obtain ⟨c, hc⟩ := exists_coloring_of_isNGoodSequence he
      refine ⟨c, hc, ?_⟩
      rw [isRainbowFree_iff]
      intro f hinj
      have hle : Fintype.card H.edgeSet ≤ Fintype.card (Fin (k + 1)) :=
        Fintype.card_le_of_injective (SimpleGraph.EdgeLabeling.pullback c f.toHom) hinj
      rw [Fintype.card_fin] at hle
      have h6 := card_edgeSet_ge_six_of_three_le_minDegree H hdeg
      omega
    · by_cases hzero : ∃ i₀ : Fin (k + 1), e i₀ = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        exact exists_rainbowFree_succ_of_zero H ih hn he i₀ hi₀
      · push Not at hzero
        exact exists_rainbowFree_succ_of_pos H hdeg (by omega) ih hn he
          (fun i ↦ Nat.pos_of_ne_zero (hzero i))

/-- Threshold bound for minimum degree at least 3: if `3 ≤ H.minDegree`, then
`rainbowColorThreshold H k ≤ 2 * k` for every `k : ℕ`. -/
theorem rainbowColorThreshold_le_two_mul_of_three_le_minDegree {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : 3 ≤ H.minDegree) (k : ℕ) :
    rainbowColorThreshold H k ≤ ((2 * k : ℕ) : ℕ∞) :=
  rainbowColorThreshold_le_iff.mpr fun _ hn _ he ↦
    exists_rainbowFree_of_three_le_minDegree H hdeg hn he

end MinDegreeThree

/-! ### 4. Tight Order of Magnitude for Degeneracy at Least 3 -/

section DegeneracyThree

/-- **Main theorem for degeneracy at least 3**: if `H` is a finite graph on
`m = Fintype.card W` vertices with `3 ≤ posDegeneracy H`, then `g(H, k) ≤ 2 * k` for every `k`,
`g(H, k) ≠ ⊤` for every `k`, `⌈k / m³⌉ ≤ g(H, k)` eventually, and `g(H, k) = Θ_m(k)`. -/
theorem degen3_bounds {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hdeg : 3 ≤ posDegeneracy H) :
    (∀ k : ℕ, rainbowColorThreshold H k ≤ ((2 * k : ℕ) : ℕ∞)) ∧
    (∀ k : ℕ, rainbowColorThreshold H k ≠ ⊤) ∧
    (∀ᶠ k : ℕ in Filter.atTop,
      ((Nat.ceil ((k : ℝ) / ((Fintype.card W : ℝ) ^ 3)) : ℕ) : ℕ∞) ≤
        rainbowColorThreshold H k) ∧
    (fun k : ℕ ↦ ((rainbowColorThreshold H k).toNat : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ)) := by
  classical
  have hdeg' : 3 ≤ H.degeneracy := (le_posDegeneracy_iff_le_degeneracy (by decide)).mp hdeg
  have hne : Nonempty W := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : H.degeneracy ≤ Nat.card W - 1 := H.degeneracy_le_card_sub_one_of_finite
    have hcard0 : Nat.card W = 0 := Nat.card_of_isEmpty
    omega
  have hnot_deg2 : ¬ H.IsSubgraphDegenerate 2 := by
    intro h2
    have hle : H.degeneracy ≤ 2 := h2.degeneracy_le
    omega
  rw [H.isSubgraphDegenerate_iff_forall_induce_minDegree] at hnot_deg2
  push Not at hnot_deg2
  obtain ⟨S, hSne, hSmin⟩ := hnot_deg2
  have hupper : ∀ k : ℕ, rainbowColorThreshold H k ≤ ((2 * k : ℕ) : ℕ∞) := by
    intro k
    have hsub := rainbowColorThreshold_le_two_mul_of_three_le_minDegree
      (H.induce (S : Set W)) (by omega) k
    exact (rainbowColorThreshold_le_of_copy (SimpleGraph.Copy.induce H (S : Set W)) k).trans hsub
  have hne_top : ∀ k : ℕ, rainbowColorThreshold H k ≠ ⊤ :=
    fun k ↦ ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * k)) (hupper k)
  obtain ⟨K, hK⟩ := general_lower H
  have hlower : ∀ᶠ k : ℕ in Filter.atTop,
      ((Nat.ceil ((k : ℝ) / ((Fintype.card W : ℝ) ^ 3)) : ℕ) : ℕ∞) ≤
        rainbowColorThreshold H k :=
    Filter.eventually_atTop.mpr ⟨K, hK⟩
  have htheta :
      (fun k : ℕ ↦ ((rainbowColorThreshold H k).toNat : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ)) := by
    refine Asymptotics.IsBigO.antisymm ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun k ↦ ?_)
      have htoNat : (rainbowColorThreshold H k).toNat ≤ 2 * k := by
        rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat (hne_top k)]
        exact hupper k
      have hnonneg : (0 : ℝ) ≤ ((rainbowColorThreshold H k).toNat : ℝ) := Nat.cast_nonneg _
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hk_nonneg]
      exact_mod_cast (by omega : (rainbowColorThreshold H k).toNat ≤ 2 * k)
    · refine Asymptotics.IsBigO.of_bound ((Fintype.card W : ℝ) ^ 3) ?_
      filter_upwards [hlower] with k hk
      have hm_pos : (0 : ℝ) < (Fintype.card W : ℝ) ^ 3 := by
        have : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
        positivity
      have hceil_le : Nat.ceil ((k : ℝ) / ((Fintype.card W : ℝ) ^ 3)) ≤
          (rainbowColorThreshold H k).toNat := by
        rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat (hne_top k)]
        exact hk
      have hk_le : (k : ℝ) / ((Fintype.card W : ℝ) ^ 3) ≤
          ((rainbowColorThreshold H k).toNat : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
      have hk_mul : (k : ℝ) ≤
          ((Fintype.card W : ℝ) ^ 3) * ((rainbowColorThreshold H k).toNat : ℝ) := by
        rw [div_le_iff₀ hm_pos] at hk_le
        simpa [mul_comm] using hk_le
      have hnonneg : (0 : ℝ) ≤ ((rainbowColorThreshold H k).toNat : ℝ) := Nat.cast_nonneg _
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      rwa [Real.norm_of_nonneg hk_nonneg, Real.norm_of_nonneg hnonneg]
  exact ⟨hupper, hne_top, hlower, htheta⟩

end DegeneracyThree

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `linear_lower_bound`: the constant-1 distribution
`![1, 1, 1, 1, 1, 1]` on `K_4` with `6` colours satisfies the hypothesis of `linear_lower_bound`
for `m = 3`. -/
theorem linear_lower_bound_witness :
    (∑ i : Fin 6, ((![1, 1, 1, 1, 1, 1] i).choose 2 : ℝ)) <
      ((4 * (4 - 1) * (4 - 2) : ℕ) : ℝ) / ((3 * (3 - 1) * (3 - 2) : ℕ) : ℝ) ∧
    ∃ c : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin 6),
      HasColorDistribution c ![1, 1, 1, 1, 1, 1] ∧
        SimpleGraph.HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) c.labelGraph := by
  have hgood : IsNGoodSequence 4 6 ![1, 1, 1, 1, 1, 1] := by
    rw [isNGoodSequence_iff]
    decide
  have hbound :
      (∑ i : Fin 6, ((![1, 1, 1, 1, 1, 1] i).choose 2 : ℝ)) <
        ((4 * (4 - 1) * (4 - 2) : ℕ) : ℝ) / ((3 * (3 - 1) * (3 - 2) : ℕ) : ℝ) := by
    norm_num [Fin.sum_univ_succ]
  obtain ⟨c, hc⟩ := exists_coloring_of_isNGoodSequence hgood
  exact ⟨hbound, c, hc, linear_lower_bound (by decide) (by decide) hbound hc⟩

/-- Intended-domain witness for `exists_rainbowFree_of_three_le_minDegree` and `degen3_bounds`:
the complete graph `K_4` has `3 ≤ minDegree` and `3 ≤ posDegeneracy`, so all conclusions of
`degen3_bounds` hold on `K_4`. -/
theorem degen3_witness_top_fin_four :
    3 ≤ (⊤ : SimpleGraph (Fin 4)).minDegree ∧
    3 ≤ posDegeneracy (⊤ : SimpleGraph (Fin 4)) ∧
    (∀ k : ℕ, rainbowColorThreshold (⊤ : SimpleGraph (Fin 4)) k ≤ ((2 * k : ℕ) : ℕ∞)) := by
  have hmin : 3 ≤ (⊤ : SimpleGraph (Fin 4)).minDegree := by decide
  have hdeg : 3 ≤ posDegeneracy (⊤ : SimpleGraph (Fin 4)) := by
    rw [posDegeneracy_def, SimpleGraph.degeneracy_top_of_finite, Nat.card_fin]
    decide
  exact ⟨hmin, hdeg, (degen3_bounds hdeg).1⟩

end Witnesses

end Papers.arxiv_2309_05606
