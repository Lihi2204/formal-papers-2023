module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Matthew Cassar, Josef Lauri,
   Christina Zarb, "The Feasibility Problem -- the family ${\cal F}$$(G)$ of all induced
   $G$-free graphs", arXiv:2311.01082, https://arxiv.org/abs/2311.01082. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.Cochromatic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2311_01082.Basic

import Mathlib.Tactic

/-!
# The Universal Elimination Process (UEP) and Its Feasibility Consequences

Formalization of Section 2.2 of `inducedGfree3.tex`
(`arXiv:2311.01082`), proved under standard Lean axioms:

1. **The Universal Elimination Process (`uepGraph`)**: systematic lexicographic edge deletion from
   the complete graph `⊤ : SimpleGraph (Fin n)`, exact edge count, and the structural isomorphism
   identifying every UEP graph with `hGraph p q r` (`1 ≤ p`, `q ≤ p - 1`, `p + r = n`).
2. **Induced-subgraph freeness and feasibility via UEP**: `hGraph` and `uepGraph` exclude stars
   `K_{1, r}` (`r ≥ 3`), paths `P_r` on `r + 1` vertices (`r ≥ 3`), and matchings `r K_2`
   (`r ≥ 2`), making all three induced-free graph classes feasible.
3. **Complete split graphs `splitGraph p r` and `hGraph p 0 r`**: isomorphism identifications
   `splitGraph p 1 ≃g ⊤`, `splitGraph p 2 ≃g cliqueMinusEdge (p + 2)`, star containment
   `starGraph 0 ⊴ splitGraph p r`, and complete feasibility dichotomies for `splitGraph p r` and
   `hGraph p 0 r`.

## Main declarations

- **UEP**: `uepEdgeRank`, `uepEdgeRank_eq_sum`, `uepGraph`, `uepGraph_def`, `uepGraph_adj`,
  `uepPairEquiv`, `card_edgeFinset_uepGraph`, `natCard_edgeSet_uepGraph`,
  `exists_uepGraph_iso_hGraph`, `exists_card_edgeFinset_hGraph_eq`.
- **UEP feasibility corollaries**: `hGraph_isInducedSubgraphFree_starGraph`,
  `uepGraph_isInducedSubgraphFree_starGraph`, `isFeasible_inducedFreeClass_starGraph`,
  `hGraph_isInducedSubgraphFree_pathGraph`, `uepGraph_isInducedSubgraphFree_pathGraph`,
  `isFeasible_inducedFreeClass_pathGraph`, `hGraph_isInducedSubgraphFree_disjCliques`,
  `uepGraph_isInducedSubgraphFree_disjCliques`, `isFeasible_inducedFreeClass_disjCliques`.
- **Complete split graphs & `hGraph p 0 r`**: `splitGraphOneIsoTop`,
  `splitGraphTwoIsoCliqueMinusEdge`, `starGraph_isIndContained_splitGraph`,
  `not_isFeasible_inducedFreeClass_splitGraph_of_zero`,
  `not_isFeasible_inducedFreeClass_splitGraph_of_one_two`,
  `isFeasible_inducedFreeClass_splitGraph`,
  `not_isFeasible_inducedFreeClass_hGraph_zero_of_zero`,
  `not_isFeasible_inducedFreeClass_hGraph_zero_of_one_two`,
  `isFeasible_inducedFreeClass_hGraph_zero`.

## Source correspondence

Corresponds to `inducedGfree3.tex`, Section 2.2 (lines 183–268):
- UEP definition and Lemma (UEP structure): `uepGraph`, `card_edgeFinset_uepGraph`,
  `exists_uepGraph_iso_hGraph`, `exists_card_edgeFinset_hGraph_eq`.
- Corollary (UEP feasible classes): `isFeasible_inducedFreeClass_starGraph`,
  `isFeasible_inducedFreeClass_pathGraph`, `isFeasible_inducedFreeClass_disjCliques`.
- Lemma: `splitGraphOneIsoTop`, `splitGraphTwoIsoCliqueMinusEdge`,
  `starGraph_isIndContained_splitGraph`, `not_isFeasible_inducedFreeClass_splitGraph_of_zero`,
  `not_isFeasible_inducedFreeClass_splitGraph_of_one_two`, `isFeasible_inducedFreeClass_splitGraph`.
- Corollary: `not_isFeasible_inducedFreeClass_hGraph_zero_of_zero`,
  `not_isFeasible_inducedFreeClass_hGraph_zero_of_one_two`,
  `isFeasible_inducedFreeClass_hGraph_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_01082

open Finset SimpleGraph

/-! ### 1. The Universal Elimination Process (`uepGraph`) -/

section UniversalEliminationProcess

/-- Zero-based lexicographic rank of an ordered pair `(i, j)` with `i < j < n` among the
`n.choose 2` pairs of distinct vertices in `Fin n`, equal to
`∑ t ∈ Finset.range i, (n - 1 - t) + (j - i - 1)`. -/
def uepEdgeRank (n i j : ℕ) : ℕ :=
  (n.choose 2 - (n - i).choose 2) + (j - i - 1)

/-- Definitional unfolding of `uepEdgeRank`. -/
lemma uepEdgeRank_def (n i j : ℕ) :
    uepEdgeRank n i j = (n.choose 2 - (n - i).choose 2) + (j - i - 1) := rfl

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- For `i ≤ n`, `uepEdgeRank n i j` equals `∑ t ∈ Finset.range i, (n - 1 - t) + (j - i - 1)`. -/
theorem uepEdgeRank_eq_sum {n i j : ℕ} (hi : i ≤ n) :
    uepEdgeRank n i j = (∑ t ∈ Finset.range i, (n - 1 - t)) + (j - i - 1) := by
  rw [uepEdgeRank_def]
  congr 1
  induction i with
  | zero => simp
  | succ i ih =>
    have hprev := ih (Nat.le_of_succ_le hi)
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    have hch : (n - i).choose 2 = (n - (i + 1)).choose 2 + (n - 1 - i) := by
      conv_lhs => rw [hsub, choose_two_succ]
      omega
    have hle : (n - i).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n i)
    rw [Finset.sum_range_succ, ← hprev, hch]
    omega

/-- Strict upper bound `uepEdgeRank n i j < n.choose 2` whenever `i < j < n`. -/
lemma uepEdgeRank_lt {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    uepEdgeRank n i j < n.choose 2 := by
  rw [uepEdgeRank_def]
  have hsub : n - i = (n - i - 1) + 1 := by omega
  have hch : (n - i).choose 2 = (n - i - 1).choose 2 + (n - i - 1) := by
    conv_lhs => rw [hsub, choose_two_succ]
  have hle1 : (n - i).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n i)
  omega

private lemma uepEdgeRank_lt_of_lt_bound {n a b r p : ℕ} (hab : a < b) (hbn : b < n)
    (har : a < r) (hpr : p + r = n) :
    uepEdgeRank n a b < n.choose 2 - p.choose 2 := by
  rw [uepEdgeRank_def]
  have hsub : n - a = (n - a - 1) + 1 := by omega
  have hch : (n - a).choose 2 = (n - a - 1).choose 2 + (n - a - 1) := by
    conv_lhs => rw [hsub, choose_two_succ]
  have hle_top : (n - a).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n a)
  have hle_p : p.choose 2 ≤ (n - a - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

private lemma uepEdgeRank_strictMono_lex {n a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ < b₁) (hb₁ : b₁ < n) (ha₂ : a₂ < b₂)
    (hlex : a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂)) :
    uepEdgeRank n a₁ b₁ < uepEdgeRank n a₂ b₂ := by
  rw [uepEdgeRank_def, uepEdgeRank_def]
  rcases hlex with ha | ⟨rfl, hb⟩
  · have hsub : n - a₁ = (n - a₁ - 1) + 1 := by omega
    have hch : (n - a₁).choose 2 = (n - a₁ - 1).choose 2 + (n - a₁ - 1) := by
      conv_lhs => rw [hsub, choose_two_succ]
    have hle_top : (n - a₁).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n a₁)
    have hle_a₂ : (n - a₂).choose 2 ≤ (n - a₁ - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    omega
  · omega

private lemma uepEdgeRank_injOn (n : ℕ) :
    Function.Injective
      (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ uepEdgeRank n p.1.1.val p.1.2.val) := by
  rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
  by_contra hne
  rcases lt_trichotomy a₁.val a₂.val with ha | ha | ha
  · exact (uepEdgeRank_strictMono_lex h₁ b₁.isLt h₂ (Or.inl ha)).ne heq
  · rcases lt_trichotomy b₁.val b₂.val with hb | hb | hb
    · exact (uepEdgeRank_strictMono_lex h₁ b₁.isLt h₂ (Or.inr ⟨ha, hb⟩)).ne heq
    · exact hne (Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb)))
    · exact (uepEdgeRank_strictMono_lex h₂ b₂.isLt h₁
        (Or.inr ⟨ha.symm, hb⟩)).ne heq.symm
  · exact (uepEdgeRank_strictMono_lex h₂ b₂.isLt h₁ (Or.inl ha)).ne heq.symm

/-- The graph obtained after deleting the first `k` edges in lexicographic order from
`(⊤ : SimpleGraph (Fin n))` under the Universal Elimination Process (UEP). -/
def uepGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ k ≤ uepEdgeRank n (min u.val v.val) (max u.val v.val)
  symm.symm _ _ h := by
    rw [min_comm, max_comm]
    exact ⟨h.1.symm, h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `uepGraph` adjacency. -/
lemma uepGraph_def (n k : ℕ) :
    (uepGraph n k).Adj =
      fun u v ↦ u ≠ v ∧ k ≤ uepEdgeRank n (min u.val v.val) (max u.val v.val) := rfl

/-- Adjacency equivalence for `uepGraph`. -/
@[simp, grind =] lemma uepGraph_adj (n k : ℕ) (u v : Fin n) :
    (uepGraph n k).Adj u v ↔
      u ≠ v ∧ k ≤ uepEdgeRank n (min u.val v.val) (max u.val v.val) := Iff.rfl

/-- Decidable adjacency instance for `uepGraph`. -/
instance instDecidableRelUEPGraph (n k : ℕ) : DecidableRel (uepGraph n k).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ k ≤ uepEdgeRank n (min u.val v.val) (max u.val v.val)))

/-- Deleting `0` edges leaves the complete graph `⊤`. -/
@[simp] lemma uepGraph_zero (n : ℕ) : uepGraph n 0 = ⊤ := by
  ext u v
  simp

/-- Deleting at least `n.choose 2` edges leaves the empty graph `⊥`. -/
lemma uepGraph_eq_bot_of_le {n k : ℕ} (hk : n.choose 2 ≤ k) : uepGraph n k = ⊥ := by
  ext u v
  simp only [uepGraph_adj, bot_adj, iff_false, not_and, not_le]
  intro huv
  have hlt : min u.val v.val < max u.val v.val := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  have hmax : max u.val v.val < n := max_lt u.isLt v.isLt
  exact (uepEdgeRank_lt hlt hmax).trans_le hk

/-- Deleting more edges produces a subgraph of deleting fewer edges. -/
lemma uepGraph_anti {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : uepGraph n k₂ ≤ uepGraph n k₁ :=
  fun _ _ hadj ↦ ⟨hadj.1, h.trans hadj.2⟩

private def topEdgeFinsetEquivPair (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeFinset ≃ {p : Fin n × Fin n // p.1 < p.2} where
  toFun e :=
    ⟨Sym2.lift ⟨fun a b ↦ (min a b, max a b), fun a b ↦ Prod.ext (min_comm a b) (max_comm a b)⟩
      e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b
      rw [mem_edgeFinset, mem_edgeSet, top_adj] at he
      rcases lt_or_gt_of_ne he with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h⟩
  invFun p :=
    ⟨s(p.1.1, p.1.2), by
      rw [mem_edgeFinset, mem_edgeSet, top_adj]
      exact p.2.ne⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ a b
    apply Subtype.ext
    rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    simp [min_eq_left hab.le, max_eq_right hab.le]

/-- Equivalence between ordered pairs `(i, j)` (`i < j`) in `Fin n` and `Fin (n.choose 2)` given
by `uepEdgeRank`. -/
noncomputable def uepPairEquiv (n : ℕ) : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin (n.choose 2) :=
  Equiv.ofBijective
    (fun p ↦ ⟨uepEdgeRank n p.1.1.val p.1.2.val, uepEdgeRank_lt p.2 p.1.2.isLt⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun _ _ h ↦ uepEdgeRank_injOn n (congrArg Fin.val h), ?_⟩
      rw [← Fintype.card_congr (topEdgeFinsetEquivPair n), Fintype.card_coe,
        card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Fintype.card_fin])

@[simp] lemma uepPairEquiv_apply_val (n : ℕ) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    (uepPairEquiv n p).val = uepEdgeRank n p.1.1.val p.1.2.val := rfl

/-- For `k ≤ n.choose 2`, `uepGraph n k` has `n.choose 2 - k` edges. -/
theorem card_edgeFinset_uepGraph {n k : ℕ} (hk : k ≤ n.choose 2) :
    #(uepGraph n k).edgeFinset = n.choose 2 - k := by
  let eAll := (topEdgeFinsetEquivPair n).trans (uepPairEquiv n)
  have heAll_mem : ∀ x : (⊤ : SimpleGraph (Fin n)).edgeFinset,
      x.1 ∈ (uepGraph n k).edgeFinset ↔ k ≤ (eAll x).val := by
    rintro ⟨x, hx⟩
    induction x using Sym2.ind with | _ a b
    rw [mem_edgeFinset, mem_edgeSet, top_adj] at hx
    simp only [mem_edgeFinset, mem_edgeSet, uepGraph_adj, eAll, Equiv.trans_apply,
      uepPairEquiv_apply_val, topEdgeFinsetEquivPair, Equiv.coe_fn_mk, Sym2.lift_mk]
    have hmin : (min a b).val = min a.val b.val := by
      rcases le_total a b with h | h <;> simp [h]
    have hmax : (max a b).val = max a.val b.val := by
      rcases le_total a b with h | h <;> simp [h]
    rw [hmin, hmax]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
  let eSub : (uepGraph n k).edgeFinset ≃ {x : Fin (n.choose 2) // k ≤ x.val} :=
    { toFun := fun x ↦ ⟨eAll ⟨x.1, edgeFinset_mono le_top x.2⟩,
        (heAll_mem ⟨x.1, edgeFinset_mono le_top x.2⟩).mp x.2⟩
      invFun := fun y ↦ ⟨(eAll.symm y.1).1,
        (heAll_mem (eAll.symm y.1)).mpr (by simpa using y.2)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        dsimp only
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (eAll.symm_apply_apply ⟨x, edgeFinset_mono le_top hx⟩)
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (eAll.apply_symm_apply y) }
  let eFin : {x : Fin (n.choose 2) // k ≤ x.val} ≃ Fin (n.choose 2 - k) :=
    { toFun := fun x ↦ ⟨x.1.val - k, by omega⟩
      invFun := fun i ↦ ⟨⟨k + i.val, by omega⟩, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun i ↦ Fin.ext (by simp) }
  rw [← Fintype.card_coe (uepGraph n k).edgeFinset, Fintype.card_congr (eSub.trans eFin),
    Fintype.card_fin]

/-- For `k ≤ n.choose 2`, `Nat.card (uepGraph n k).edgeSet = n.choose 2 - k`. -/
theorem natCard_edgeSet_uepGraph {n k : ℕ} (hk : k ≤ n.choose 2) :
    Nat.card (uepGraph n k).edgeSet = n.choose 2 - k := by
  rw [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_uepGraph hk]

/-- Structural characterization of UEP graphs: for `1 ≤ n` and `k ≤ n.choose 2`, `uepGraph n k`
is isomorphic to `hGraph p q r` for some `p, q, r` with `1 ≤ p`, `q ≤ p - 1`, and `p + r = n`. -/
theorem exists_uepGraph_iso_hGraph {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n.choose 2) :
    ∃ p q r : ℕ, 1 ≤ p ∧ q ≤ p - 1 ∧ p + r = n ∧ Nonempty (uepGraph n k ≃g hGraph p q r) := by
  rcases eq_or_lt_of_le hk with rfl | hklt
  · refine ⟨1, 0, n - 1, le_rfl, Nat.le_refl 0, by omega, ⟨?_⟩⟩
    have hbot : uepGraph n (n.choose 2) = ⊥ := uepGraph_eq_bot_of_le le_rfl
    have hzero : hGraph 1 0 (n - 1) = ⊥ := by
      ext (i | i) (j | j)
      · simp [Subsingleton.elim i j]
      · simp
      · simp
      · simp
    have e : Fin n ≃ Fin 1 ⊕ Fin (n - 1) :=
      (finCongr (by omega : n = 1 + (n - 1))).trans finSumFinEquiv.symm
    exact { toEquiv := e, map_rel_iff' := fun {_ _} ↦ by simp [hbot, hzero] }
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      have h0 : n.choose 2 = 0 := by
        have : n = 1 := by omega
        simp [this]
      omega
    let S : Finset ℕ := (Finset.Icc 2 n).filter (fun p ↦ n.choose 2 - p.choose 2 ≤ k)
    have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, le_rfl⟩, by simp⟩
    let p : ℕ := S.min' ⟨n, hnS⟩
    have hp_mem : p ∈ S := Finset.min'_mem S ⟨n, hnS⟩
    have hp_Icc := (Finset.mem_filter.mp hp_mem).1
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp_Icc).1
    have hpn : p ≤ n := (Finset.mem_Icc.mp hp_Icc).2
    have hpk_le : n.choose 2 - p.choose 2 ≤ k := (Finset.mem_filter.mp hp_mem).2
    have hpk_lt : k < n.choose 2 - (p - 1).choose 2 := by
      by_contra hge
      have hle : n.choose 2 - (p - 1).choose 2 ≤ k := not_lt.mp hge
      by_cases hp_eq : p = 2
      · rw [hp_eq] at hle
        simp at hle
        omega
      · have hpmem : p - 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
        have hmin := Finset.min'_le S (p - 1) hpmem
        omega
    let r : ℕ := n - p
    let q : ℕ := k - (n.choose 2 - p.choose 2)
    have hp_sub : p = (p - 1) + 1 := by omega
    have hch_p : p.choose 2 = (p - 1).choose 2 + (p - 1) := by
      conv_lhs => rw [hp_sub, choose_two_succ]
    have hle_n : p.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hpn
    have hq_le : q ≤ p - 1 := by omega
    let e : Fin p ⊕ Fin r ≃ Fin n :=
      { toFun := fun | .inl i => ⟨r + i.val, by omega⟩ | .inr t => ⟨t.val, by omega⟩
        invFun := fun v ↦
          if hv : v.val < r then .inr ⟨v.val, hv⟩ else .inl ⟨v.val - r, by omega⟩
        left_inv := fun
          | .inl i => by
            have hnot : ¬ (r + i.val < r) := by omega
            simp [hnot]
          | .inr t => by simp [t.isLt]
        right_inv := fun v ↦ by
          dsimp only
          split_ifs with hv
          · rfl
          · exact Fin.ext (by dsimp; omega) }
    have hrel_lt : ∀ {i j : Fin p}, i < j →
        ((uepGraph n k).Adj (e (.inl i)) (e (.inl j)) ↔ (hGraph p q r).Adj (.inl i) (.inl j)) := by
      intro i j hij
      have hij_val : i.val < j.val := hij
      have hne : i ≠ j := hij.ne
      have hene : e (.inl i) ≠ e (.inl j) := e.injective.ne (by simp [hne])
      have hmin : min (e (.inl i)).val (e (.inl j)).val = r + i.val := by
        dsimp [e]
        exact min_eq_left (by omega)
      have hmax : max (e (.inl i)).val (e (.inl j)).val = r + j.val := by
        dsimp [e]
        exact max_eq_right (by omega)
      rw [uepGraph_adj, hGraph_adj_inl, hmin, hmax]
      simp only [hene, ne_eq, true_and, hne, not_false_eq_true]
      by_cases hi0 : i.val = 0
      · have hj1 : 1 ≤ j.val := by omega
        have hrank : uepEdgeRank n (r + i.val) (r + j.val) =
            (n.choose 2 - p.choose 2) + (j.val - 1) := by
          rw [uepEdgeRank_def, hi0, add_zero, show n - r = p by omega]
          congr 1
          omega
        rw [hrank]
        constructor
        · intro hk_le hbad
          rcases hbad with ⟨_, _, hjq⟩ | ⟨hj0, _⟩ <;> omega
        · intro hgood
          have : ¬ j.val ≤ q := fun hle ↦ hgood (Or.inl ⟨hi0, hj1, hle⟩)
          omega
      · have hi1 : 1 ≤ i.val := by omega
        have hnotbad : ¬ ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ q) ∨
            (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ q)) := by
          rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> omega
        simp only [hnotbad, not_false_eq_true, iff_true]
        have hle_rank : (n - (r + i.val)).choose 2 ≤ (p - 1).choose 2 :=
          Nat.choose_le_choose 2 (by omega)
        have hge : n.choose 2 - (p - 1).choose 2 ≤ uepEdgeRank n (r + i.val) (r + j.val) := by
          rw [uepEdgeRank_def]
          omega
        omega
    have hiso : hGraph p q r ≃g uepGraph n k :=
      { toEquiv := e
        map_rel_iff' := fun {x y} ↦ by
          rcases x with i | t <;> rcases y with j | s
          · rcases lt_trichotomy i j with hij | rfl | hij
            · exact hrel_lt hij
            · simp [e]
            · rw [adj_comm (uepGraph n k), adj_comm (hGraph p q r)]
              exact hrel_lt hij
          · simp only [hGraph_adj_inl_inr, iff_false, uepGraph_adj, not_and, not_le]
            intro _
            have hi_lt := i.isLt
            have hs_lt := s.isLt
            have hmin : min (e (.inl i)).val (e (.inr s)).val = s.val := by
              dsimp [e]
              exact min_eq_right (by omega)
            have hmax : max (e (.inl i)).val (e (.inr s)).val = r + i.val := by
              dsimp [e]
              exact max_eq_left (by omega)
            rw [hmin, hmax]
            have hlt_b := uepEdgeRank_lt_of_lt_bound (by omega : s.val < r + i.val)
              (by omega : r + i.val < n) hs_lt (by omega : p + r = n)
            omega
          · simp only [hGraph_adj_inr_inl, iff_false, uepGraph_adj, not_and, not_le]
            intro _
            have hj_lt := j.isLt
            have ht_lt := t.isLt
            have hmin : min (e (.inr t)).val (e (.inl j)).val = t.val := by
              dsimp [e]
              exact min_eq_left (by omega)
            have hmax : max (e (.inr t)).val (e (.inl j)).val = r + j.val := by
              dsimp [e]
              exact max_eq_right (by omega)
            rw [hmin, hmax]
            have hlt_b := uepEdgeRank_lt_of_lt_bound (by omega : t.val < r + j.val)
              (by omega : r + j.val < n) ht_lt (by omega : p + r = n)
            omega
          · simp only [hGraph_adj_inr, iff_false, uepGraph_adj, not_and, not_le]
            intro hne
            have ht_lt := t.isLt
            have hs_lt := s.isLt
            have hne_val : t.val ≠ s.val := fun h ↦ hne (congrArg (fun u ↦ e (.inr u)) (Fin.ext h))
            rcases lt_or_gt_of_ne hne_val with hts | hst
            · have hmin : min (e (.inr t)).val (e (.inr s)).val = t.val := by
                dsimp [e]
                exact min_eq_left hts.le
              have hmax : max (e (.inr t)).val (e (.inr s)).val = s.val := by
                dsimp [e]
                exact max_eq_right hts.le
              rw [hmin, hmax]
              have hlt_b := uepEdgeRank_lt_of_lt_bound hts (by omega : s.val < n) ht_lt
                (by omega : p + r = n)
              omega
            · have hmin : min (e (.inr t)).val (e (.inr s)).val = s.val := by
                dsimp [e]
                exact min_eq_right hst.le
              have hmax : max (e (.inr t)).val (e (.inr s)).val = t.val := by
                dsimp [e]
                exact max_eq_left hst.le
              rw [hmin, hmax]
              have hlt_b := uepEdgeRank_lt_of_lt_bound hst (by omega : t.val < n) hs_lt
                (by omega : p + r = n)
              omega }
    exact ⟨p, q, r, by omega, hq_le, by omega, ⟨hiso.symm⟩⟩

/-- For any `1 ≤ n` and `m ≤ n.choose 2`, there exist `p, q, r : ℕ` with `1 ≤ p`,
`q ≤ p - 1`, `p + r = n`, and `#(hGraph p q r).edgeFinset = m`. -/
theorem exists_card_edgeFinset_hGraph_eq {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) :
    ∃ p q r : ℕ, 1 ≤ p ∧ q ≤ p - 1 ∧ p + r = n ∧ #(hGraph p q r).edgeFinset = m := by
  let k : ℕ := n.choose 2 - m
  have hk : k ≤ n.choose 2 := Nat.sub_le _ _
  obtain ⟨p, q, r, hp, hq, hpr, ⟨iso⟩⟩ := exists_uepGraph_iso_hGraph hn hk
  refine ⟨p, q, r, hp, hq, hpr, ?_⟩
  rw [iso.symm.card_edgeFinset_eq, card_edgeFinset_uepGraph hk]
  omega

end UniversalEliminationProcess

/-! ### 2. Feasibility Corollaries of UEP -/

section UEPCorollaries

private lemma hGraph_inl_of_adj {p q s : ℕ} {x y : Fin p ⊕ Fin s}
    (h : (hGraph p q s).Adj x y) : ∃ i j : Fin p, x = .inl i ∧ y = .inl j := by
  rcases x with i | i <;> rcases y with j | j
  · exact ⟨i, j, rfl, rfl⟩
  · simp at h
  · simp at h
  · simp at h

private lemma hGraph_eq_zero_of_not_adj {p q s : ℕ} {i j : Fin p} (hne : i ≠ j)
    (hna : ¬ (hGraph p q s).Adj (.inl i) (.inl j)) : i.val = 0 ∨ j.val = 0 := by
  rw [hGraph_adj_inl] at hna
  push Not at hna
  rcases hna hne with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact Or.inl h0
  · exact Or.inr h0

private theorem isFeasible_inducedFreeClass_of_forall_hGraph {W : Type*} {H : SimpleGraph W}
    (hH : ∀ p q s : ℕ, 1 ≤ p → q ≤ p - 1 → (hGraph p q s).IsInducedSubgraphFree H) :
    IsFeasible (inducedFreeClass H) := by
  classical
  intro n hn m hm
  obtain ⟨p, q, r, hp, hq, hpr, hedge⟩ := exists_card_edgeFinset_hGraph_eq hn hm
  refine ⟨Fin p ⊕ Fin r, inferInstance, hGraph p q r, ?_, hH p q r hp hq, ?_⟩
  · simp [Fintype.card_sum, Fintype.card_fin, hpr]
  · rw [Nat.card_eq_fintype_card, card_edgeSet]
    convert hedge

private theorem uepGraph_isInducedSubgraphFree_of_hGraph {W : Type*} [Nonempty W]
    {H : SimpleGraph W} (hH_nonempty : H ≠ ⊥)
    (hH : ∀ p q s : ℕ, 1 ≤ p → q ≤ p - 1 → (hGraph p q s).IsInducedSubgraphFree H)
    (n k : ℕ) : (uepGraph n k).IsInducedSubgraphFree H := by
  by_cases hn : 1 ≤ n
  · by_cases hk : k ≤ n.choose 2
    · obtain ⟨p, q, r, hp, hq, _, ⟨iso⟩⟩ := exists_uepGraph_iso_hGraph hn hk
      exact (iso.isInducedSubgraphFree_iff_left H).mpr (hH p q r hp hq)
    · rw [uepGraph_eq_bot_of_le (le_of_not_ge hk), isInducedSubgraphFree_iff]
      refine ⟨fun f ↦ hH_nonempty ?_⟩
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      exact (bot_adj (f u) (f v)).mp (f.map_adj_iff.mpr huv)
  · have h0 : n = 0 := by omega
    subst h0
    rw [isInducedSubgraphFree_iff]
    exact ⟨fun f ↦ Fin.elim0 (f (Classical.arbitrary W))⟩

/-- For `3 ≤ r`, every `hGraph p q s` is induced-`starGraph 0`-free (`K_{1, r}`-free). -/
theorem hGraph_isInducedSubgraphFree_starGraph {p q s r : ℕ} (hr : 3 ≤ r) :
    (hGraph p q s).IsInducedSubgraphFree (SimpleGraph.starGraph (0 : Fin (r + 1))) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let v0 : Fin (r + 1) := 0
  let v1 : Fin (r + 1) := ⟨1, by omega⟩
  let v2 : Fin (r + 1) := ⟨2, by omega⟩
  let v3 : Fin (r + 1) := ⟨3, by omega⟩
  have hadj01 : (hGraph p q s).Adj (f v0) (f v1) :=
    f.map_adj_iff.mpr (starGraph_center_adj (by simp [v1, Fin.ext_iff]))
  have hadj02 : (hGraph p q s).Adj (f v0) (f v2) :=
    f.map_adj_iff.mpr (starGraph_center_adj (by simp [v2, Fin.ext_iff]))
  have hadj03 : (hGraph p q s).Adj (f v0) (f v3) :=
    f.map_adj_iff.mpr (starGraph_center_adj (by simp [v3, Fin.ext_iff]))
  obtain ⟨_, i1, _, hf1⟩ := hGraph_inl_of_adj hadj01
  obtain ⟨_, i2, _, hf2⟩ := hGraph_inl_of_adj hadj02
  obtain ⟨_, i3, _, hf3⟩ := hGraph_inl_of_adj hadj03
  have hne12 : i1 ≠ i2 := fun h ↦ by
    have heq : v1 = v2 := f.injective (by rw [hf1, hf2, h])
    exact absurd (congrArg Fin.val heq) (by simp [v1, v2])
  have hne13 : i1 ≠ i3 := fun h ↦ by
    have heq : v1 = v3 := f.injective (by rw [hf1, hf3, h])
    exact absurd (congrArg Fin.val heq) (by simp [v1, v3])
  have hne23 : i2 ≠ i3 := fun h ↦ by
    have heq : v2 = v3 := f.injective (by rw [hf2, hf3, h])
    exact absurd (congrArg Fin.val heq) (by simp [v2, v3])
  have hna12 : ¬ (hGraph p q s).Adj (.inl i1) (.inl i2) := by
    rw [← hf1, ← hf2, f.map_adj_iff, starGraph_adj]
    rintro ⟨_, h0 | h0⟩ <;> exact absurd (congrArg Fin.val h0) (by simp [v1, v2])
  have hna13 : ¬ (hGraph p q s).Adj (.inl i1) (.inl i3) := by
    rw [← hf1, ← hf3, f.map_adj_iff, starGraph_adj]
    rintro ⟨_, h0 | h0⟩ <;> exact absurd (congrArg Fin.val h0) (by simp [v1, v3])
  have hna23 : ¬ (hGraph p q s).Adj (.inl i2) (.inl i3) := by
    rw [← hf2, ← hf3, f.map_adj_iff, starGraph_adj]
    rintro ⟨_, h0 | h0⟩ <;> exact absurd (congrArg Fin.val h0) (by simp [v2, v3])
  have h12_val : i1.val ≠ i2.val := Fin.val_ne_of_ne hne12
  have h13_val : i1.val ≠ i3.val := Fin.val_ne_of_ne hne13
  have h23_val : i2.val ≠ i3.val := Fin.val_ne_of_ne hne23
  have hz12 := hGraph_eq_zero_of_not_adj hne12 hna12
  have hz13 := hGraph_eq_zero_of_not_adj hne13 hna13
  have hz23 := hGraph_eq_zero_of_not_adj hne23 hna23
  omega

/-- For `3 ≤ r`, every UEP graph `uepGraph n k` is induced-`starGraph 0`-free (`K_{1, r}`-free). -/
theorem uepGraph_isInducedSubgraphFree_starGraph {n k r : ℕ} (hr : 3 ≤ r) :
    (uepGraph n k).IsInducedSubgraphFree (SimpleGraph.starGraph (0 : Fin (r + 1))) := by
  refine uepGraph_isInducedSubgraphFree_of_hGraph ?_ (fun _ _ _ _ _ ↦
    hGraph_isInducedSubgraphFree_starGraph hr) n k
  intro hbot
  have hadj : (SimpleGraph.starGraph (0 : Fin (r + 1))).Adj 0 ⟨1, by omega⟩ :=
    starGraph_center_adj (by simp [Fin.ext_iff])
  rw [hbot] at hadj
  exact hadj

/-- For `3 ≤ r`, the family of induced-`K_{1, r}`-free graphs is feasible. -/
theorem isFeasible_inducedFreeClass_starGraph {r : ℕ} (hr : 3 ≤ r) :
    IsFeasible (inducedFreeClass (SimpleGraph.starGraph (0 : Fin (r + 1)))) :=
  isFeasible_inducedFreeClass_of_forall_hGraph fun _ _ _ _ _ ↦
    hGraph_isInducedSubgraphFree_starGraph hr

/-- For `3 ≤ r`, every `hGraph p q s` is induced-`pathGraph (r + 1)`-free (`P_r`-free, where `P_r`
has `r` edges and `r + 1` vertices). -/
theorem hGraph_isInducedSubgraphFree_pathGraph {p q s r : ℕ} (hr : 3 ≤ r) :
    (hGraph p q s).IsInducedSubgraphFree (SimpleGraph.pathGraph (r + 1)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let v0 : Fin (r + 1) := ⟨0, by omega⟩
  let v1 : Fin (r + 1) := ⟨1, by omega⟩
  let v2 : Fin (r + 1) := ⟨2, by omega⟩
  let v3 : Fin (r + 1) := ⟨3, by omega⟩
  have hadj01 : (hGraph p q s).Adj (f v0) (f v1) :=
    f.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
  have hadj23 : (hGraph p q s).Adj (f v2) (f v3) :=
    f.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
  obtain ⟨i0, i1, hf0, hf1⟩ := hGraph_inl_of_adj hadj01
  obtain ⟨i2, i3, hf2, hf3⟩ := hGraph_inl_of_adj hadj23
  have hne02 : i0 ≠ i2 := fun h ↦ by
    have heq : v0 = v2 := f.injective (by rw [hf0, hf2, h])
    exact absurd (congrArg Fin.val heq) (by simp [v0, v2])
  have hne13 : i1 ≠ i3 := fun h ↦ by
    have heq : v1 = v3 := f.injective (by rw [hf1, hf3, h])
    exact absurd (congrArg Fin.val heq) (by simp [v1, v3])
  have hne01 : i0 ≠ i1 := fun h ↦ by
    have heq : v0 = v1 := f.injective (by rw [hf0, hf1, h])
    exact absurd (congrArg Fin.val heq) (by simp [v0, v1])
  have hne03 : i0 ≠ i3 := fun h ↦ by
    have heq : v0 = v3 := f.injective (by rw [hf0, hf3, h])
    exact absurd (congrArg Fin.val heq) (by simp [v0, v3])
  have hne21 : i2 ≠ i1 := fun h ↦ by
    have heq : v2 = v1 := f.injective (by rw [hf2, hf1, h])
    exact absurd (congrArg Fin.val heq) (by simp [v2, v1])
  have hne23 : i2 ≠ i3 := fun h ↦ by
    have heq : v2 = v3 := f.injective (by rw [hf2, hf3, h])
    exact absurd (congrArg Fin.val heq) (by simp [v2, v3])
  have hna02 : ¬ (hGraph p q s).Adj (.inl i0) (.inl i2) := by
    rw [← hf0, ← hf2, f.map_adj_iff, pathGraph_adj]
    dsimp [v0, v2]
    omega
  have hna13 : ¬ (hGraph p q s).Adj (.inl i1) (.inl i3) := by
    rw [← hf1, ← hf3, f.map_adj_iff, pathGraph_adj]
    dsimp [v1, v3]
    omega
  rcases hGraph_eq_zero_of_not_adj hne02 hna02 with h | h <;>
    rcases hGraph_eq_zero_of_not_adj hne13 hna13 with h' | h'
  · exact hne01 (Fin.ext (h.trans h'.symm))
  · exact hne03 (Fin.ext (h.trans h'.symm))
  · exact hne21 (Fin.ext (h.trans h'.symm))
  · exact hne23 (Fin.ext (h.trans h'.symm))

/-- For `3 ≤ r`, every UEP graph `uepGraph n k` is induced-`pathGraph (r + 1)`-free (`P_r`-free).
-/
theorem uepGraph_isInducedSubgraphFree_pathGraph {n k r : ℕ} (hr : 3 ≤ r) :
    (uepGraph n k).IsInducedSubgraphFree (SimpleGraph.pathGraph (r + 1)) := by
  refine uepGraph_isInducedSubgraphFree_of_hGraph ?_ (fun _ _ _ _ _ ↦
    hGraph_isInducedSubgraphFree_pathGraph hr) n k
  intro hbot
  have hadj : (SimpleGraph.pathGraph (r + 1)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    pathGraph_adj.mpr (Or.inl rfl)
  rw [hbot] at hadj
  exact hadj

/-- For `3 ≤ r`, the family of induced-`P_r`-free graphs (`pathGraph (r + 1)`-free) is feasible. -/
theorem isFeasible_inducedFreeClass_pathGraph {r : ℕ} (hr : 3 ≤ r) :
    IsFeasible (inducedFreeClass (SimpleGraph.pathGraph (r + 1))) :=
  isFeasible_inducedFreeClass_of_forall_hGraph fun _ _ _ _ _ ↦
    hGraph_isInducedSubgraphFree_pathGraph hr

/-- For `2 ≤ r`, every `hGraph p q s` is induced-`disjCliques r 2`-free (`r K_2`-free). -/
theorem hGraph_isInducedSubgraphFree_disjCliques {p q s r : ℕ} (hr : 2 ≤ r) :
    (hGraph p q s).IsInducedSubgraphFree (SimpleGraph.disjCliques r 2) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let a0 : Fin r × Fin 2 := (⟨0, by omega⟩, 0)
  let a1 : Fin r × Fin 2 := (⟨0, by omega⟩, 1)
  let b0 : Fin r × Fin 2 := (⟨1, by omega⟩, 0)
  let b1 : Fin r × Fin 2 := (⟨1, by omega⟩, 1)
  have hadja : (hGraph p q s).Adj (f a0) (f a1) :=
    f.map_adj_iff.mpr ((disjCliques_adj r 2 a0 a1).mpr ⟨rfl, by simp [a0, a1]⟩)
  have hadjb : (hGraph p q s).Adj (f b0) (f b1) :=
    f.map_adj_iff.mpr ((disjCliques_adj r 2 b0 b1).mpr ⟨rfl, by simp [b0, b1]⟩)
  obtain ⟨u0, u1, hfa0, hfa1⟩ := hGraph_inl_of_adj hadja
  obtain ⟨v0, v1, hfb0, hfb1⟩ := hGraph_inl_of_adj hadjb
  have hneu0v0 : u0 ≠ v0 := fun h ↦ by
    have heq : a0 = b0 := f.injective (by rw [hfa0, hfb0, h])
    exact absurd (congrArg (fun x ↦ x.1.val) heq) (by simp [a0, b0])
  have hneu1v1 : u1 ≠ v1 := fun h ↦ by
    have heq : a1 = b1 := f.injective (by rw [hfa1, hfb1, h])
    exact absurd (congrArg (fun x ↦ x.1.val) heq) (by simp [a1, b1])
  have hneu0u1 : u0 ≠ u1 := fun h ↦ by
    have heq : a0 = a1 := f.injective (by rw [hfa0, hfa1, h])
    exact absurd (congrArg Prod.snd heq) (by simp [a0, a1])
  have hneu0v1 : u0 ≠ v1 := fun h ↦ by
    have heq : a0 = b1 := f.injective (by rw [hfa0, hfb1, h])
    exact absurd (congrArg (fun x ↦ x.1.val) heq) (by simp [a0, b1])
  have hnev0u1 : v0 ≠ u1 := fun h ↦ by
    have heq : b0 = a1 := f.injective (by rw [hfb0, hfa1, h])
    exact absurd (congrArg (fun x ↦ x.1.val) heq) (by simp [b0, a1])
  have hnev0v1 : v0 ≠ v1 := fun h ↦ by
    have heq : b0 = b1 := f.injective (by rw [hfb0, hfb1, h])
    exact absurd (congrArg Prod.snd heq) (by simp [b0, b1])
  have hna0 : ¬ (hGraph p q s).Adj (.inl u0) (.inl v0) := by
    rw [← hfa0, ← hfb0, f.map_adj_iff, disjCliques_adj]
    rintro ⟨h, _⟩
    exact absurd (congrArg Fin.val h) (by simp [a0, b0])
  have hna1 : ¬ (hGraph p q s).Adj (.inl u1) (.inl v1) := by
    rw [← hfa1, ← hfb1, f.map_adj_iff, disjCliques_adj]
    rintro ⟨h, _⟩
    exact absurd (congrArg Fin.val h) (by simp [a1, b1])
  rcases hGraph_eq_zero_of_not_adj hneu0v0 hna0 with h | h <;>
    rcases hGraph_eq_zero_of_not_adj hneu1v1 hna1 with h' | h'
  · exact hneu0u1 (Fin.ext (h.trans h'.symm))
  · exact hneu0v1 (Fin.ext (h.trans h'.symm))
  · exact hnev0u1 (Fin.ext (h.trans h'.symm))
  · exact hnev0v1 (Fin.ext (h.trans h'.symm))

/-- For `2 ≤ r`, every UEP graph `uepGraph n k` is induced-`disjCliques r 2`-free (`r K_2`-free).
-/
theorem uepGraph_isInducedSubgraphFree_disjCliques {n k r : ℕ} (hr : 2 ≤ r) :
    (uepGraph n k).IsInducedSubgraphFree (SimpleGraph.disjCliques r 2) := by
  have : Nonempty (Fin r × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  refine uepGraph_isInducedSubgraphFree_of_hGraph ?_ (fun _ _ _ _ _ ↦
    hGraph_isInducedSubgraphFree_disjCliques hr) n k
  intro hbot
  have hadj : (SimpleGraph.disjCliques r 2).Adj (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 1) :=
    (disjCliques_adj r 2 _ _).mpr ⟨rfl, by simp⟩
  rw [hbot] at hadj
  exact hadj

/-- For `2 ≤ r`, the family of induced-`r K_2`-free (`disjCliques r 2`-free) graphs is feasible.
-/
theorem isFeasible_inducedFreeClass_disjCliques {r : ℕ} (hr : 2 ≤ r) :
    IsFeasible (inducedFreeClass (SimpleGraph.disjCliques r 2)) :=
  isFeasible_inducedFreeClass_of_forall_hGraph fun _ _ _ _ _ ↦
    hGraph_isInducedSubgraphFree_disjCliques hr

end UEPCorollaries

/-! ### 3. Complete Split Graphs `splitGraph p r` and `hGraph p 0 r` -/

section SplitAndHZero

private lemma not_isFeasible_inducedFreeClass_of_subsingleton {W : Type*} [Subsingleton W]
    (H : SimpleGraph W) : ¬ IsFeasible (inducedFreeClass H) := by
  intro hfeas
  obtain ⟨V, _, G, hcard, hfree, _⟩ := hfeas 1 le_rfl 0 (by decide)
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine hfree ⟨⟨⟨fun _ ↦ v0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ ?_⟩⟩
  rw [Subsingleton.elim a b]
  simp

/-- Isomorphism `S(p, 1) ≃g K_{p + 1}` between `splitGraph p 1` and the complete graph on
`Fin (p + 1)`. -/
def splitGraphOneIsoTop (p : ℕ) : splitGraph p 1 ≃g (⊤ : SimpleGraph (Fin (p + 1))) where
  toEquiv := finSumFinEquiv
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j
    · simp
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, top_adj, ne_eq,
        Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, splitGraph_adj_inl_inr, iff_true]
      omega
    · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, top_adj, ne_eq,
        Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd, splitGraph_adj_inr_inl, iff_true]
      omega
    · simp [Subsingleton.elim i j]

/-- Isomorphism `S(p, 2) ≃g K_{p + 2} \ K_2` between `splitGraph p 2` and `cliqueMinusEdge (p + 2)`.
-/
def splitGraphTwoIsoCliqueMinusEdge (p : ℕ) : splitGraph p 2 ≃g cliqueMinusEdge (p + 2) where
  toEquiv := (Equiv.sumComm (Fin p) (Fin 2)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 p)))
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j
    · simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right,
        finCongr_apply, cliqueMinusEdge_adj, ne_eq, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd,
        splitGraph_adj_inl]
      constructor
      · intro h
        omega
      · intro hne
        refine ⟨by omega, ?_⟩
        rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> omega
    · simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply, cliqueMinusEdge_adj,
        ne_eq, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, splitGraph_adj_inl_inr,
        iff_true]
      refine ⟨by omega, ?_⟩
      rintro (⟨h0, _⟩ | ⟨_, h0⟩) <;> omega
    · simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr, Sum.swap_inl,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, cliqueMinusEdge_adj,
        ne_eq, Fin.ext_iff, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, splitGraph_adj_inr_inl,
        iff_true]
      refine ⟨by omega, ?_⟩
      rintro (⟨_, h0⟩ | ⟨h0, _⟩) <;> omega
    · simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
        finCongr_apply, cliqueMinusEdge_adj, ne_eq, Fin.ext_iff, Fin.val_cast, Fin.val_castAdd,
        splitGraph_adj_inr, iff_false, not_and, not_not]
      intro hne
      fin_cases i <;> fin_cases j <;> simp_all

/-- For `1 ≤ p`, the star `K_{1, r}` (`starGraph (0 : Fin (r + 1))`) is an induced subgraph of
`splitGraph p r`. -/
theorem starGraph_isIndContained_splitGraph {p r : ℕ} (hp : 1 ≤ p) :
    SimpleGraph.starGraph (0 : Fin (r + 1)) ⊴ splitGraph p r := by
  let f : Fin (r + 1) → Fin p ⊕ Fin r := fun i ↦
    if hi : i.val = 0 then .inl ⟨0, hp⟩ else .inr ⟨i.val - 1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [f, ha, hb] at hab
    · exact ha.trans hb.symm
    · have ha0 : a.val ≠ 0 := Fin.val_ne_of_ne ha
      have hb0 : b.val ≠ 0 := Fin.val_ne_of_ne hb
      exact Fin.ext (by omega)
  refine ⟨⟨⟨f, hf_inj⟩, fun {a b} ↦ ?_⟩⟩
  change (splitGraph p r).Adj (f a) (f b) ↔ (SimpleGraph.starGraph (0 : Fin (r + 1))).Adj a b
  dsimp only [f]
  split_ifs with ha hb hb
  · have ha0 : a = 0 := Fin.ext ha
    have hb0 : b = 0 := Fin.ext hb
    subst ha0 hb0
    simp
  · have ha0 : a = 0 := Fin.ext ha
    have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
    subst ha0
    simp [hne]
  · have hb0 : b = 0 := Fin.ext hb
    have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
    subst hb0
    simp [hne]
  · have ha0 : a ≠ 0 := fun h ↦ ha (congrArg Fin.val h)
    have hb0 : b ≠ 0 := fun h ↦ hb (congrArg Fin.val h)
    simp [ha0, hb0]

/-- If `p = 0` or `r = 0`, then `inducedFreeClass (splitGraph p r)` is not feasible. -/
theorem not_isFeasible_inducedFreeClass_splitGraph_of_zero {p r : ℕ} (h : p = 0 ∨ r = 0) :
    ¬ IsFeasible (inducedFreeClass (splitGraph p r)) := by
  rcases h with rfl | rfl
  · by_cases hr : 2 ≤ r
    · refine not_isFeasible_inducedFreeClass_of_inTNF ⟨r, hr, Or.inr (Or.inr (Or.inl ⟨?_⟩))⟩
      exact { toEquiv := Equiv.emptySum (Fin 0) (Fin r), map_rel_iff' := by simp }
    · have : Subsingleton (Fin 0 ⊕ Fin r) := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin]
        omega
      exact not_isFeasible_inducedFreeClass_of_subsingleton (splitGraph 0 r)
  · by_cases hp : 2 ≤ p
    · refine not_isFeasible_inducedFreeClass_of_inTNF ⟨p, hp, Or.inl ⟨?_⟩⟩
      exact { toEquiv := Equiv.sumEmpty (Fin p) (Fin 0), map_rel_iff' := by simp }
    · have : Subsingleton (Fin p ⊕ Fin 0) := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin]
        omega
      exact not_isFeasible_inducedFreeClass_of_subsingleton (splitGraph p 0)

/-- If `1 ≤ p` and `r ∈ {1, 2}`, then `inducedFreeClass (splitGraph p r)` is not feasible. -/
theorem not_isFeasible_inducedFreeClass_splitGraph_of_one_two {p r : ℕ} (hp : 1 ≤ p)
    (hr : r = 1 ∨ r = 2) : ¬ IsFeasible (inducedFreeClass (splitGraph p r)) := by
  rcases hr with rfl | rfl
  · exact not_isFeasible_inducedFreeClass_of_inTNF
      ⟨p + 1, by omega, Or.inl ⟨splitGraphOneIsoTop p⟩⟩
  · exact not_isFeasible_inducedFreeClass_of_inTNF
      ⟨p + 2, by omega, Or.inr (Or.inl ⟨splitGraphTwoIsoCliqueMinusEdge p⟩)⟩

/-- If `1 ≤ p` and `3 ≤ r`, then `inducedFreeClass (splitGraph p r)` is feasible. -/
theorem isFeasible_inducedFreeClass_splitGraph {p r : ℕ} (hp : 1 ≤ p) (hr : 3 ≤ r) :
    IsFeasible (inducedFreeClass (splitGraph p r)) :=
  (isFeasible_inducedFreeClass_starGraph hr).inducedFreeClass_of_isIndContained
    (starGraph_isIndContained_splitGraph hp)

private lemma isFeasible_inducedFreeClass_hGraph_zero_iff (p r : ℕ) :
    IsFeasible (inducedFreeClass (hGraph p 0 r)) ↔
      IsFeasible (inducedFreeClass (splitGraph r p)) := by
  rw [← isFeasible_inducedFreeClass_compl_iff (hGraph p 0 r),
    inducedFreeClass_congr (splitGraphIsoComplHGraph r p).symm]

/-- If `p = 0` or `r = 0`, then `inducedFreeClass (hGraph p 0 r)` is not feasible. -/
theorem not_isFeasible_inducedFreeClass_hGraph_zero_of_zero {p r : ℕ} (h : p = 0 ∨ r = 0) :
    ¬ IsFeasible (inducedFreeClass (hGraph p 0 r)) := by
  rw [isFeasible_inducedFreeClass_hGraph_zero_iff]
  exact not_isFeasible_inducedFreeClass_splitGraph_of_zero h.symm

/-- If `p ∈ {1, 2}` and `1 ≤ r`, then `inducedFreeClass (hGraph p 0 r)` is not feasible. -/
theorem not_isFeasible_inducedFreeClass_hGraph_zero_of_one_two {p r : ℕ} (hp : p = 1 ∨ p = 2)
    (hr : 1 ≤ r) : ¬ IsFeasible (inducedFreeClass (hGraph p 0 r)) := by
  rw [isFeasible_inducedFreeClass_hGraph_zero_iff]
  exact not_isFeasible_inducedFreeClass_splitGraph_of_one_two hr hp

/-- If `3 ≤ p` and `1 ≤ r`, then `inducedFreeClass (hGraph p 0 r)` is feasible. -/
theorem isFeasible_inducedFreeClass_hGraph_zero {p r : ℕ} (hp : 3 ≤ p) (hr : 1 ≤ r) :
    IsFeasible (inducedFreeClass (hGraph p 0 r)) := by
  rw [isFeasible_inducedFreeClass_hGraph_zero_iff]
  exact isFeasible_inducedFreeClass_splitGraph hr hp

end SplitAndHZero

end Papers.arxiv_2311_01082
