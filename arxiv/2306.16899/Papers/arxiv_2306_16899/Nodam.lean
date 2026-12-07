module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.Combs

import Mathlib.Tactic.Linarith

/-!
# Comb Decomposition Without Large Anti-Matchings (Lemma 5)

This module formalizes anti-matching construction helpers, a compiling counterexample to the
literal edge case of Lemma 5 (`lem_nodam_literal_counterexample`), and the sharp repaired
decomposition (`lem_nodam_repaired`) from Section 3.2 of Dumas and Perez (2023),
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`).
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph

universe u

/-! ### Anti-matching construction helpers -/

/-- Two disjoint, mutually non-adjacent vertex sets `A` and `B`, each of size at least `r`,
yield an `r`-sized anti-matching inside `A ∪ B`. -/
theorem exists_antiMatching_of_disjoint_nonadj {V : Type u} [Finite V]
    {G : SimpleGraph V} {A B : Set V} {r : ℕ}
    (hdisj : Disjoint A B)
    (hnonadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hA : r ≤ A.ncard) (hB : r ≤ B.ncard) :
    ∃ D : Finset (Sym2 V), IsAntiMatching G D ∧
      (∀ e ∈ D, ∀ v ∈ e, v ∈ A ∪ B) ∧ D.card = r := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Af : Finset V := Finset.univ.filter (· ∈ A)
  let Bf : Finset V := Finset.univ.filter (· ∈ B)
  have hAf_card : r ≤ Af.card := by
    have : A.ncard = Af.card := by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [Af]
    omega
  have hBf_card : r ≤ Bf.card := by
    have : B.ncard = Bf.card := by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [Bf]
    omega
  let eA : Fin Af.card ≃ Af := Af.equivFin.symm
  let eB : Fin Bf.card ≃ Bf := Bf.equivFin.symm
  let f : Fin r → Sym2 V := fun i ↦
    s((eA ⟨i.val, lt_of_lt_of_le i.isLt hAf_card⟩).1,
      (eB ⟨i.val, lt_of_lt_of_le i.isLt hBf_card⟩).1)
  have hfA : ∀ i : Fin r, (eA ⟨i.val, lt_of_lt_of_le i.isLt hAf_card⟩).1 ∈ A := fun i ↦
    (Finset.mem_filter.mp (eA ⟨i.val, lt_of_lt_of_le i.isLt hAf_card⟩).2).2
  have hfB : ∀ i : Fin r, (eB ⟨i.val, lt_of_lt_of_le i.isLt hBf_card⟩).1 ∈ B := fun i ↦
    (Finset.mem_filter.mp (eB ⟨i.val, lt_of_lt_of_le i.isLt hBf_card⟩).2).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hsub : eA ⟨i.val, lt_of_lt_of_le i.isLt hAf_card⟩ =
          eA ⟨j.val, lt_of_lt_of_le j.isLt hAf_card⟩ := Subtype.ext h1
      exact Fin.ext (Fin.mk.inj (eA.injective hsub))
    · exact (Set.disjoint_left.mp hdisj (hfA i) (h1 ▸ hfB j)).elim
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
    · rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      have hne : (eA ⟨i.val, lt_of_lt_of_le i.isLt hAf_card⟩).1 ≠
          (eB ⟨i.val, lt_of_lt_of_le i.isLt hBf_card⟩).1 := fun h ↦
        Set.disjoint_left.mp hdisj (hfA i) (h ▸ hfB i)
      exact ⟨by rw [Sym2.mk_isDiag_iff]; exact hne, hnonadj _ (hfA i) _ (hfB i)⟩
    · rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg f h)
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h2 | h2
      · have hsub : eA ⟨i.val, lt_of_lt_of_le i.isLt hAf_card⟩ =
            eA ⟨j.val, lt_of_lt_of_le j.isLt hAf_card⟩ := Subtype.ext h2
        exact hij (Fin.ext (Fin.mk.inj (eA.injective hsub)))
      · exact Set.disjoint_left.mp hdisj (hfA i) (h2 ▸ hfB j)
      · exact Set.disjoint_left.mp hdisj (hfA j) (h2.symm ▸ hfB i)
      · have hsub : eB ⟨i.val, lt_of_lt_of_le i.isLt hBf_card⟩ =
            eB ⟨j.val, lt_of_lt_of_le j.isLt hBf_card⟩ := Subtype.ext h2
        exact hij (Fin.ext (Fin.mk.inj (eB.injective hsub)))
  · intro e he v hv
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Or.inl (hfA i)
    · exact Or.inr (hfB i)
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Packing bound for disconnected graphs without an `(α + 1)`-sized anti-matching:
if every connected component of `G` has size at most `α`, then `|V(G)| ≤ 3α`. -/
theorem card_le_three_mul_of_components_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} {α : ℕ}
    (hno : ∀ D : Finset (Sym2 V), IsAntiMatching G D → D.card ≤ α)
    (hcomp : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ α) :
    Fintype.card V ≤ 3 * α := by
  classical
  by_contra hgt
  push Not at hgt
  have hα_pos : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    subst hα0
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    have h1 := hcomp (G.connectedComponentMk v)
    have hpos : 0 < (G.connectedComponentMk v).supp.ncard :=
      (Set.ncard_pos (s := (G.connectedComponentMk v).supp)).mpr ⟨v, rfl⟩
    omega
  -- List the connected components as Finsets.
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let comps : List G.ConnectedComponent := (Finset.univ : Finset G.ConnectedComponent).toList
  have hnodup : comps.Nodup := Finset.nodup_toList _
  let L : List (Finset V) := comps.map fun C ↦ Finset.univ.filter (· ∈ C.supp)
  have hL_sum : (L.map Finset.card).sum = Fintype.card V := by
    have h1 : L.map Finset.card = comps.map fun C ↦ (Finset.univ.filter (· ∈ C.supp)).card := by
      simp [L]
    rw [h1, ← List.sum_toFinset _ hnodup]
    have htoF : comps.toFinset = (Finset.univ : Finset G.ConnectedComponent) := by
      ext C; simp [comps]
    rw [htoF, ← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun C : G.ConnectedComponent ↦
          Finset.univ.filter (· ∈ C.supp)) = Finset.univ := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
          iff_true]
        exact ⟨G.connectedComponentMk v, rfl⟩
      rw [huniv, Finset.card_univ]
    · intro C₁ _ C₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hL_bound : ∀ X ∈ L, X.card ≤ α := by
    intro X hX
    rcases List.mem_map.mp hX with ⟨C, _, rfl⟩
    have hnc : C.supp.ncard = (Finset.univ.filter (· ∈ C.supp)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [← hnc]; exact hcomp C
  have htot : α + 1 ≤ (L.map Finset.card).sum := by omega
  obtain ⟨q, hq⟩ := exists_isRPacking (by omega : 1 ≤ α + 1) htot
  have hq_le : ((L.take q).map Finset.card).sum ≤ 2 * α := by
    have := obs_packing (by omega : 1 ≤ α + 1) hα_pos hL_bound hq
    omega
  let A : Set V := {v : V | G.connectedComponentMk v ∈ comps.take q}
  let B : Set V := Aᶜ
  have hdisj : Disjoint A B := disjoint_compl_right
  have hnonadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    have heq : G.connectedComponentMk a = G.connectedComponentMk b :=
      ConnectedComponent.eq.mpr (Adj.reachable hab)
    exact hb (show G.connectedComponentMk b ∈ comps.take q from heq ▸ ha)
  have hA_card : A.ncard = ((L.take q).map Finset.card).sum := by
    have h1 : (L.take q).map Finset.card =
        (comps.take q).map fun C ↦ (Finset.univ.filter (· ∈ C.supp)).card := by
      simp [L, List.map_take, Function.comp_def]
    rw [h1, ← List.sum_toFinset _ hnodup.take, ← Finset.card_biUnion]
    · rw [← Set.ncard_coe_finset]
      congr 1; ext v
      simp only [Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨G.connectedComponentMk v, h, rfl⟩,
        fun ⟨C, hC, hCv⟩ ↦ show G.connectedComponentMk v ∈ comps.take q from hCv.symm ▸ hC⟩
    · intro C₁ _ C₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hAB : A.ncard + B.ncard = Fintype.card V := by
    have h1 : (A ∪ B).ncard = A.ncard + B.ncard := Set.ncard_union_eq hdisj
    rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
    exact h1.symm
  have hA_ge : α + 1 ≤ A.ncard := by rw [hA_card]; exact hq.2.2.1
  have hB_ge : α + 1 ≤ B.ncard := by omega
  obtain ⟨D, hDam, _, hDcard⟩ := exists_antiMatching_of_disjoint_nonadj hdisj hnonadj hA_ge hB_ge
  have := hno D hDam
  omega

/-! ### Lemma 5 (`lem:nodam`): Counterexample to literal edge case & sharp repaired statement -/

/-- The 7-vertex trivially perfect graph `K_1 join (K_1 ⊕ K_5)` on `Fin 7`: vertex `0` is
universal, vertex `1` is isolated in `G \ {0}`, and `{2, 3, 4, 5, 6}` is a 5-clique. -/
@[expose] def nodamCounterexampleGraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (2 ≤ u.val ∧ 2 ≤ v.val))
  symm.symm _ _ := fun ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩
  loopless.irrefl _ := fun ⟨h, _⟩ ↦ h rfl

/-- **Formalization note witness (`lem:nodam`)**: `nodamCounterexampleGraph`
(`K_1 join (K_1 ⊕ K_5)`) is connected, trivially perfect, and has maximum anti-matching size
`α = 1`, yet admits NO comb `(C, R)` (with every tooth `R_i` nonempty, as required by
Definition 5) satisfying `V = C ∪ R` and `|R| ≤ 4α = 4`. -/
theorem lem_nodam_literal_counterexample :
    nodamCounterexampleGraph.Connected ∧
    IsTriviallyPerfect nodamCounterexampleGraph ∧
    (∀ D : Finset (Sym2 (Fin 7)), IsAntiMatching nodamCounterexampleGraph D → D.card ≤ 1) ∧
    (∀ C R : Set (Fin 7),
      IsComb nodamCounterexampleGraph C R → C ∪ R = Set.univ → 4 < R.ncard) := by
  classical
  let G := nodamCounterexampleGraph
  have h0_adj : ∀ v : Fin 7, v ≠ 0 → G.Adj 0 v := fun v hv ↦ ⟨hv.symm, Or.inl rfl⟩
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases hu : u = 0
    · subst hu
      by_cases hv : v = 0
      · subst hv; exact Reachable.refl _
      · exact Adj.reachable (h0_adj v hv)
    · by_cases hv : v = 0
      · subst hv; exact Adj.reachable (h0_adj u hu).symm
      · exact (Adj.reachable (h0_adj u hu).symm).trans (Adj.reachable (h0_adj v hv))
  have hnot_adj_cases : ∀ x y : Fin 7, x ≠ y → ¬ G.Adj x y →
      (x = 1 ∧ 2 ≤ y.val) ∨ (y = 1 ∧ 2 ≤ x.val) := by
    intro x y hne hna
    have hx0 : x ≠ 0 := fun h ↦ hna (h ▸ h0_adj y (h ▸ hne.symm))
    have hy0 : y ≠ 0 := fun h ↦ hna (h ▸ (h0_adj x (h ▸ hne)).symm)
    by_cases hx1 : x = 1
    · left; exact ⟨hx1, by have := y.isLt; omega⟩
    · right
      by_cases hy1 : y = 1
      · exact ⟨hy1, by have := x.isLt; omega⟩
      · exact (hna ⟨hne, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩).elim
  have h1_only_0 : ∀ x : Fin 7, G.Adj 1 x → x = 0 := by
    intro x ⟨hne, h⟩
    rcases h with h0 | h0 | ⟨h2, _⟩
    · exact (hne (by omega)).elim
    · exact h0
    · omega
  have htp : IsTriviallyPerfect G := by
    rw [isTriviallyPerfect_iff_isP4C4Free]
    constructor
    · intro a b c d ⟨hab, hbc, hcd, hac, had, hbd⟩
      have hne_ac : a ≠ c := fun h ↦ had (h ▸ hcd)
      have hb0 : b = 0 := by
        rcases hnot_adj_cases a c hne_ac hac with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h1_only_0 b hab
        · exact h1_only_0 b hbc.symm
      have hne_bd : b ≠ d := fun h ↦ had (h ▸ hab)
      exact hbd (hb0 ▸ h0_adj d (hb0 ▸ hne_bd.symm))
    · intro a b c d ⟨hab, hbc, _, _, hac, hbd, hne_ac, hne_bd⟩
      have hb0 : b = 0 := by
        rcases hnot_adj_cases a c hne_ac hac with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h1_only_0 b hab
        · exact h1_only_0 b hbc.symm
      exact hbd (hb0 ▸ h0_adj d (hb0 ▸ hne_bd.symm))
  have ham : ∀ D : Finset (Sym2 (Fin 7)), IsAntiMatching G D → D.card ≤ 1 := by
    intro D hD
    have hone_in : ∀ e ∈ D, (1 : Fin 7) ∈ e := by
      intro e he
      rcases e with ⟨a, b⟩
      have ⟨hnd, hnadj⟩ := hD.1 s(a, b) he
      have hne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      rcases hnot_adj_cases a b hne hnadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    by_contra hgt
    push Not at hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
    exact hD.2 he₁ he₂ hne 1 (hone_in e₁ he₁) (hone_in e₂ he₂)
  refine ⟨hconn, htp, ham, fun C R ⟨D⟩ huniv ↦ ?_⟩
  -- Every vertex in C belongs to some critical clique of G.
  -- Check that 0 is NOT true-twin to anything else, 1 is NOT true-twin to anything else,
  -- and {2,3,4,5,6} is a critical clique.
  have h1_not_2 : ∀ x : Fin 7, 2 ≤ x.val → ¬ G.Adj 1 x := by
    intro x hx h; rcases h with ⟨_, h1 | h2 | ⟨h3, _⟩⟩ <;> omega
  have h0_mem : (0 : Fin 7) ∈ C := by
    by_contra h0notC
    have h0R : (0 : Fin 7) ∈ R := by
      have : (0 : Fin 7) ∈ C ∪ R := huniv ▸ Set.mem_univ _
      exact this.resolve_left h0notC
    rw [D.R_eq] at h0R
    obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp h0R
    -- Since 0 ∈ R_{i0} is adjacent to every other vertex, no other tooth can exist (so l = 1),
    -- and every vertex of C is adjacent to 0; Wait: C_0 is nonempty, pick c ∈ C_0.
    obtain ⟨c, hc⟩ := (D.Cpart_crit ⟨0, D.hl⟩).1
    -- Every vertex of R \ {0} is adjacent to 0, hence must also lie in R_{i0}.
    -- And if c = 1, then {2..6} are non-adjacent to 1, hence cannot be in C (C is clique)
    -- and cannot be in R (since C_0 is complete to all of R)! Contradiction!
    -- If 2 ≤ c.val, then 1 is non-adjacent to c, so 1 ∉ C and 1 ∉ R! Contradiction!
    have hc_ne0 : c ≠ 0 := fun h ↦ h0notC (h ▸ D.Cpart_subset _ hc)
    by_cases hc1 : c = 1
    · subst hc1
      have h2CR : (2 : Fin 7) ∈ C ∪ R := huniv ▸ Set.mem_univ _
      rcases h2CR with h2C | h2R
      · exact h1_not_2 2 (by omega) (D.C_clique (D.Cpart_subset _ hc) h2C (by decide))
      · rw [D.R_eq] at h2R
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h2R
        exact h1_not_2 2 (by omega) ((D.adj_C_R ⟨0, D.hl⟩ 1 hc j 2 hj).mpr (Nat.zero_le j.val))
    · have hc2 : 2 ≤ c.val := by have := c.isLt; omega
      have h1CR : (1 : Fin 7) ∈ C ∪ R := huniv ▸ Set.mem_univ _
      rcases h1CR with h1C | h1R
      · exact h1_not_2 c hc2 (D.C_clique h1C (D.Cpart_subset _ hc) (Ne.symm hc1))
      · rw [D.R_eq] at h1R
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h1R
        exact h1_not_2 c hc2 ((D.adj_C_R ⟨0, D.hl⟩ c hc j 1 hj).mpr (Nat.zero_le j.val)).symm
  -- Neither 1 nor any x ≥ 2 can be in C!
  have h1_notC : (1 : Fin 7) ∉ C := by
    intro h1C
    rw [D.C_eq] at h1C
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h1C
    obtain ⟨y, hy⟩ := D.Rpart_nonempty i
    have hadj : G.Adj 1 y := (D.adj_C_R i 1 hi i y hy).mpr le_rfl
    have hy0 : y = 0 := h1_only_0 y hadj
    exact Set.disjoint_left.mp D.disj_CR h0_mem (hy0 ▸ D.Rpart_subset i hy)
  have hge2_notC : ∀ x : Fin 7, 2 ≤ x.val → x ∉ C := by
    intro x hx hxC
    rw [D.C_eq] at hxC
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxC
    obtain ⟨y, hy⟩ := D.Rpart_nonempty i
    have hadj : G.Adj x y := (D.adj_C_R i x hi i y hy).mpr le_rfl
    have hy0 : y = 0 ∨ 2 ≤ y.val := by
      rcases hadj with ⟨_, h1 | h2 | ⟨_, h3⟩⟩
      · omega
      · exact Or.inl h2
      · exact Or.inr h3
    rcases hy0 with rfl | hy2
    · exact Set.disjoint_left.mp D.disj_CR h0_mem (D.Rpart_subset i hy)
    · -- y is a true twin of x in G, so y ∈ D.Cpart i ⊆ C, contradicting Disjoint C R!
      have htwin : TrueTwinEq G x y := by
        ext z
        change (z = x ∨ G.Adj x z) ↔ (z = y ∨ G.Adj y z)
        by_cases hz0 : z = 0
        · subst hz0
          exact iff_of_true (Or.inr (h0_adj x (by omega)).symm) (Or.inr (h0_adj y (by omega)).symm)
        · by_cases hz1 : z = 1
          · subst hz1
            exact iff_of_false
              (fun h ↦ h.elim (by omega) fun h' ↦ h1_not_2 x hx h'.symm)
              (fun h ↦ h.elim (by omega) fun h' ↦ h1_not_2 y hy2 h'.symm)
          · have hz2 : 2 ≤ z.val := by have := z.isLt; omega
            exact iff_of_true
              (if h : z = x then Or.inl h else Or.inr ⟨Ne.symm h, Or.inr (Or.inr ⟨hx, hz2⟩)⟩)
              (if h : z = y then Or.inl h else Or.inr ⟨Ne.symm h, Or.inr (Or.inr ⟨hy2, hz2⟩)⟩)
      obtain ⟨u, hu⟩ := isCriticalClique_iff_exists_eq.mp (D.Cpart_crit i)
      have hux : TrueTwinEq G u x := by rw [hu] at hi; exact hi
      have hyC : y ∈ D.Cpart i := by rw [hu]; exact hux.trans htwin
      exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hyC) (D.Rpart_subset i hy)
  -- Therefore {1, 2, 3, 4, 5, 6} ⊆ R, so R.ncard ≥ 6 > 4!
  have hsub : ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) ⊆ Finset.univ.filter (· ∈ R) := by
    intro v hv
    have hv0 : v ≠ 0 := by intro h; subst h; simp at hv
    have hvnotC : v ∉ C := by
      by_cases hv1 : v = 1
      · exact hv1 ▸ h1_notC
      · exact hge2_notC v (by have := v.isLt; omega)
    have hvR : v ∈ R := (huniv ▸ Set.mem_univ v : v ∈ C ∪ R).resolve_left hvnotC
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩
  have hR_card : R.ncard = (Finset.univ.filter (· ∈ R)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  have h6 : 6 ≤ (Finset.univ.filter (· ∈ R)).card := Finset.card_le_card hsub
  omega

/-- Helper: in any graph `G`, the universal clique `universalClique G` is a critical clique of `G`
whenever it is nonempty. -/
theorem isCriticalClique_universalClique {V : Type u} {G : SimpleGraph V}
    (hne : (universalClique G).Nonempty) :
    IsCriticalClique G (universalClique G) := by
  classical
  obtain ⟨u, hu⟩ := hne
  rw [isCriticalClique_iff_exists_eq]
  refine ⟨u, ?_⟩
  ext v
  change IsUniversal G v ↔ closedNeighborSet G u = closedNeighborSet G v
  constructor
  · intro hv
    ext w
    simp only [mem_closedNeighborSet]
    exact ⟨fun _ ↦ if h : w = v then Or.inl h else Or.inr (hv w h),
      fun _ ↦ if h : w = u then Or.inl h else Or.inr (hu w h)⟩
  · intro heq w hne
    have hwu : w ∈ closedNeighborSet G u :=
      if h : w = u then Or.inl h else Or.inr (hu w h)
    rw [heq] at hwu
    exact hwu.resolve_left hne

/-- Auxiliary strong-induction step for **Lemma 5 (sharp repaired form)** (`lem:nodam`). -/
private theorem nodam_repaired_aux {V : Type u} [Fintype V]
    (n : ℕ) (hn : Fintype.card V ≤ n)
    (G : SimpleGraph V) (hconn : G.Connected) (htp : IsTriviallyPerfect G)
    (α : ℕ) (hno : ∀ D : Finset (Sym2 V), IsAntiMatching G D → D.card ≤ α) :
    G = ⊤ ∨
    ∃ (C R U_last : Set V) (D : CombDecomp G C R),
      C ∪ R ∪ U_last = Set.univ ∧
      Disjoint (C ∪ R) U_last ∧
      D.Vp = ∅ ∧ D.Vf = U_last ∧
      (U_last.Nonempty → IsCriticalClique G U_last ∧ α < U_last.ncard) ∧
      (U_last = ∅ →
        (D.Rpart ⟨D.l - 1, by have := D.hl; omega⟩).ncard ≤ 3 * α ∧
        (D.l = 1 ∨
          α < (D.Cpart ⟨D.l - 1, by have := D.hl; omega⟩ ∪
               D.Rpart ⟨D.l - 1, by have := D.hl; omega⟩).ncard)) := by
  classical
  induction n generalizing V with
  | zero =>
    left
    ext u v
    exact (Nat.not_lt_zero _ (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨u⟩) hn)).elim
  | succ m ih =>
    have : Nonempty V := hconn.nonempty
    let U₁ : Set V := universalClique G
    have hU₁_ne : U₁.Nonempty := exists_universal_of_connected_isTriviallyPerfect hconn htp
    have hU₁_crit : IsCriticalClique G U₁ := isCriticalClique_universalClique hU₁_ne
    by_cases hU₁_univ : U₁ = Set.univ
    · left
      ext u v
      simp only [top_adj]
      refine ⟨Adj.ne, fun hne ↦ ?_⟩
      have hu : IsUniversal G u := by
        have hmem : u ∈ U₁ := by rw [hU₁_univ]; exact Set.mem_univ u
        exact hmem
      exact hu v hne.symm
    · right
      have hU₁_compl_ne : U₁ᶜ.Nonempty := Set.nonempty_compl.mpr hU₁_univ
      let Grest : SimpleGraph (U₁ᶜ : Set V) := G.induce U₁ᶜ
      have hGrest_tp : IsTriviallyPerfect Grest := htp.induce_set _
      have hGrest_no : ∀ D : Finset (Sym2 (U₁ᶜ : Set V)), IsAntiMatching Grest D → D.card ≤ α := by
        intro D hD
        let D' : Finset (Sym2 V) :=
          D.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
        have hD'_am : IsAntiMatching G D' := by
          refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
          · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
            rcases e' with ⟨a, b⟩
            have h1 : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using (hD.1 s(a, b) he').1
            exact ⟨show ¬ (s(a.1, b.1) : Sym2 V).IsDiag by
              rw [Sym2.mk_isDiag_iff]; exact Subtype.val_injective.ne h1, (hD.1 s(a, b) he').2⟩
          · rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
            rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
            have hne' : a₁ ≠ a₂ := fun h ↦ hne (congrArg _ h)
            rcases Sym2.mem_map.mp hv₁ with ⟨x₁, hx₁, hx₁v⟩
            rcases Sym2.mem_map.mp hv₂ with ⟨x₂, hx₂, hx₂v⟩
            have hx_eq : x₁ = x₂ := Subtype.ext (hx₁v.trans hx₂v.symm)
            exact hD.2 ha₁ ha₂ hne' x₁ hx₁ (hx_eq ▸ hx₂)
        have := hno D' hD'_am
        simpa [D'] using this
      by_cases hex_big : ∃ K : Grest.ConnectedComponent, α < K.supp.ncard
      · -- Case B: some component K₁ of G \ U₁ has size > α!
        obtain ⟨K₁, hK₁_big⟩ := hex_big
        let K1V : Set V := Subtype.val '' K₁.supp
        let R0 : Set V := U₁ᶜ \ K1V
        have hK1V_sub : K1V ⊆ U₁ᶜ := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hK1V_card : K1V.ncard = K₁.supp.ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
        have hR0_ne : R0.Nonempty := by
          -- If R0 = ∅ then Grest is connected, so Wolk gives a universal vertex in Grest,
          -- which is universal in G, contradicting it being in U₁ᶜ!
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hK1_all : ∀ x : (U₁ᶜ : Set V), x ∈ K₁.supp := by
            intro x
            by_contra hx
            have hxR0 : x.1 ∈ R0 := ⟨x.2, fun ⟨y, hy, hyx⟩ ↦ hx (Subtype.ext hyx ▸ hy)⟩
            rw [hemp] at hxR0; exact hxR0
          have : Nonempty (U₁ᶜ : Set V) := let ⟨v, hv⟩ := hU₁_compl_ne; ⟨⟨v, hv⟩⟩
          have hGrest_conn : Grest.Connected :=
            ⟨fun a b ↦ ConnectedComponent.exact ((hK1_all a).trans (hK1_all b).symm)⟩
          obtain ⟨w, hw⟩ := exists_universal_of_connected_isTriviallyPerfect hGrest_conn hGrest_tp
          have hw_univ : IsUniversal G w.1 := by
            intro v hvw
            by_cases hvU : v ∈ U₁
            · exact (hvU w.1 hvw.symm).symm
            · exact hw ⟨v, hvU⟩ (fun h ↦ hvw (congrArg Subtype.val h))
          exact w.2 hw_univ
        have hK1_R0_nonadj : ∀ x ∈ K1V, ∀ y ∈ R0, ¬ G.Adj x y := by
          rintro x ⟨x', hx', rfl⟩ y ⟨hyU, hyK⟩ hxy
          have hreach : Grest.Reachable x' ⟨y, hyU⟩ := Adj.reachable hxy
          exact hyK ⟨⟨y, hyU⟩, (ConnectedComponent.eq.mpr hreach.symm).trans hx', rfl⟩
        -- Apply IH to G₁ = G.induce K1V (strictly smaller since U₁ nonempty!).
        have hK1V_lt : Fintype.card K1V ≤ m := by
          have hcard_lt : K1V.ncard < Fintype.card V := by
            obtain ⟨u, hu⟩ := hU₁_ne
            have hss : K1V ⊂ Set.univ :=
              ⟨Set.subset_univ _, fun h ↦ hK1V_sub (h (Set.mem_univ u)) hu⟩
            have hlt := Set.ncard_lt_ncard hss
            simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hlt
          have h1 : Fintype.card K1V = K1V.ncard := by
            rw [← Nat.card_eq_fintype_card]; rfl
          omega
        let G₁ : SimpleGraph K1V := G.induce K1V
        have hG₁_conn : G₁.Connected := by
          obtain ⟨x₀, hx₀⟩ := K₁.nonempty_supp
          have : Nonempty K1V := ⟨⟨x₀.1, ⟨x₀, hx₀, rfl⟩⟩⟩
          refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
          rcases ha with ⟨a', ha', rfl⟩
          rcases hb with ⟨b', hb', rfl⟩
          obtain ⟨p⟩ := ConnectedComponent.exact (ha'.trans hb'.symm)
          have hwalk : ∀ {x y : (U₁ᶜ : Set V)} (q : Grest.Walk x y) (hx : x ∈ K₁.supp),
              G₁.Reachable ⟨x.1, ⟨x, hx, rfl⟩⟩
                ⟨y.1, ⟨y, (ConnectedComponent.eq.mpr ⟨q.reverse⟩).trans hx, rfl⟩⟩ := by
            intro x y q
            induction q with
            | nil => intro _; exact Reachable.refl _
            | @cons x y z hxy q ih =>
              intro hx
              have hy : y ∈ K₁.supp := (ConnectedComponent.eq.mpr (Adj.reachable hxy.symm)).trans hx
              have hstep : G₁.Adj ⟨x.1, ⟨x, hx, rfl⟩⟩ ⟨y.1, ⟨y, hy, rfl⟩⟩ := hxy
              exact (Adj.reachable hstep).trans (ih hy)
          exact hwalk p ha'
        have hG₁_tp : IsTriviallyPerfect G₁ := htp.induce_set _
        have hG₁_no : ∀ D : Finset (Sym2 K1V), IsAntiMatching G₁ D → D.card ≤ α := by
          intro D hD
          let D' : Finset (Sym2 V) :=
            D.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
          have hD'_am : IsAntiMatching G D' := by
            refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
            · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
              rcases e' with ⟨a, b⟩
              have h1 : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using (hD.1 s(a, b) he').1
              exact ⟨show ¬ (s(a.1, b.1) : Sym2 V).IsDiag by
                rw [Sym2.mk_isDiag_iff]; exact Subtype.val_injective.ne h1, (hD.1 s(a, b) he').2⟩
            · rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
              rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
              have hne' : a₁ ≠ a₂ := fun h ↦ hne (congrArg _ h)
              rcases Sym2.mem_map.mp hv₁ with ⟨x₁, hx₁, hx₁v⟩
              rcases Sym2.mem_map.mp hv₂ with ⟨x₂, hx₂, hx₂v⟩
              exact hD.2 ha₁ ha₂ hne' x₁ hx₁ (Subtype.ext (hx₁v.trans hx₂v.symm) ▸ hx₂)
          have := hno D' hD'_am
          simpa [D'] using this
        have hR0_mod : G.IsModule R0 := by
          intro x hx u v hu hv
          by_cases hxU : x ∈ U₁
          · exact iff_of_true (hxU u (fun h ↦ hu.1 (h ▸ hxU))) (hxU v (fun h ↦ hv.1 (h ▸ hxU)))
          · have hxK1 : x ∈ K1V := by by_contra h; exact hx ⟨hxU, h⟩
            exact iff_of_false (hK1_R0_nonadj x hxK1 u hu) (hK1_R0_nonadj x hxK1 v hv)
        rcases ih hK1V_lt G₁ hG₁_conn hG₁_tp hG₁_no with hG₁_top |
            ⟨C₁, R₁, U_last₁, D₁, huniv₁, hdisj₁, hVp₁, hVf₁, hUl_ne₁, hUl_emp₁⟩
        · -- Subcase B1: G₁ = ⊤, so (U₁, R0) is a comb with Vf = K1V (a critical clique).
          have hK1_crit : IsCriticalClique G K1V := by
            obtain ⟨x₀, hx₀⟩ := K₁.nonempty_supp
            have hx₀K1 : x₀.1 ∈ K1V := ⟨x₀, hx₀, rfl⟩
            rw [isCriticalClique_iff_exists_eq]
            refine ⟨x₀.1, ?_⟩
            ext v
            change v ∈ K1V ↔ closedNeighborSet G x₀.1 = closedNeighborSet G v
            constructor
            · intro hv
              ext w
              simp only [mem_closedNeighborSet]
              by_cases hwU : w ∈ U₁
              · exact iff_of_true (Or.inr (hwU x₀.1 (fun h ↦ x₀.2 (h ▸ hwU))).symm)
                  (Or.inr (hwU v (fun h ↦ hK1V_sub hv (h ▸ hwU))).symm)
              · by_cases hwK1 : w ∈ K1V
                · constructor <;> intro _
                  · by_cases h : w = v; · exact Or.inl h
                    · right
                      have hadj : G₁.Adj ⟨v, hv⟩ ⟨w, hwK1⟩ := by
                        rw [hG₁_top]; exact fun h' ↦ h (congrArg Subtype.val h').symm
                      exact hadj
                  · by_cases h : w = x₀.1; · exact Or.inl h
                    · right
                      have hadj : G₁.Adj ⟨x₀.1, hx₀K1⟩ ⟨w, hwK1⟩ := by
                        rw [hG₁_top]; exact fun h' ↦ h (congrArg Subtype.val h').symm
                      exact hadj
                · have hwR0 : w ∈ R0 := ⟨hwU, hwK1⟩
                  have h1 : w ≠ x₀.1 := fun h ↦ hwK1 (h ▸ hx₀K1)
                  have h2 : w ≠ v := fun h ↦ hwK1 (h ▸ hv)
                  exact iff_of_false (fun h ↦ h.elim h1 (hK1_R0_nonadj x₀.1 hx₀K1 w hwR0))
                    (fun h ↦ h.elim h2 (hK1_R0_nonadj v hv w hwR0))
            · intro heq
              by_contra hvnot
              by_cases hvU : v ∈ U₁
              · obtain ⟨r, hr⟩ := hR0_ne
                have hr_in_v : r ∈ closedNeighborSet G v :=
                  Or.inr (hvU r (fun h ↦ hr.1 (h ▸ hvU)))
                rw [← heq] at hr_in_v
                rcases hr_in_v with rfl | hadj
                · exact hr.2 hx₀K1
                · exact hK1_R0_nonadj x₀.1 hx₀K1 r hr hadj
              · have hvR0 : v ∈ R0 := ⟨hvU, hvnot⟩
                have hv_in_v : v ∈ closedNeighborSet G v := Or.inl rfl
                rw [← heq] at hv_in_v
                rcases hv_in_v with h | hadj
                · exact hvnot (h ▸ hx₀K1)
                · exact hK1_R0_nonadj x₀.1 hx₀K1 v hvR0 hadj
          let D : CombDecomp G U₁ R0 := {
            l := 1
            hl := le_rfl
            Cpart := fun _ ↦ U₁
            Rpart := fun _ ↦ R0
            Vp := ∅
            Vf := K1V
            disj_CR := Set.disjoint_left.mpr fun _ hu hr ↦ hr.1 hu
            C_clique := hU₁_crit.isClique
            Cpart_crit := fun _ ↦ hU₁_crit
            Cpart_disj := fun i j hne ↦ (hne (Subsingleton.elim i j)).elim
            C_eq := by ext v; simp
            Rpart_nonempty := fun _ ↦ hR0_ne
            Rpart_disj := fun i j hne ↦ (hne (Subsingleton.elim i j)).elim
            Rpart_nonadj := fun hne ↦ (hne (Subsingleton.elim _ _)).elim
            Rpart_tp := fun _ ↦ htp.induce_set _
            Rpart_mod := fun _ ↦ hR0_mod
            R_eq := by ext v; simp
            adj_C_R := fun _ x hx _ y hy ↦
              iff_of_true (hx y (fun h ↦ hy.1 (h ▸ hx))) (le_of_eq (Subsingleton.elim _ _))
            disj_Vp_Vf := Set.empty_disjoint _
            disj_Vp_CR := Set.empty_disjoint _
            disj_Vf_CR := Set.disjoint_left.mpr fun _ hx h ↦ h.elim (hK1V_sub hx) (fun hr ↦ hr.2 hx)
            ext_C := fun x hx ↦ by
              ext w
              simp only [Set.mem_ofPred_eq, Set.empty_union, Set.mem_union, not_or]
              constructor
              · rintro ⟨⟨hwU, hwR0⟩, _⟩
                by_contra hwK1; exact hwR0 ⟨hwU, hwK1⟩
              · intro hwK1
                exact ⟨⟨hK1V_sub hwK1, fun hr ↦ hr.2 hwK1⟩, hx w (fun h ↦ hK1V_sub hwK1 (h ▸ hx))⟩
            ext_R := fun y hy ↦ by
              ext w
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro hwCR
              have hwK1 : w ∈ K1V := by
                by_contra h; exact hwCR (Or.inr ⟨fun hu ↦ hwCR (Or.inl hu), h⟩)
              exact fun h ↦ hK1_R0_nonadj w hwK1 y hy h.symm }
          refine ⟨U₁, R0, K1V, D, ?_, D.disj_Vf_CR.symm, rfl, rfl,
            fun _ ↦ ⟨hK1_crit, by rw [hK1V_card]; exact hK₁_big⟩,
            fun h ↦ by
              obtain ⟨x₀, hx₀⟩ := K₁.nonempty_supp
              have : x₀.1 ∈ K1V := ⟨x₀, hx₀, rfl⟩
              rw [h] at this; exact this.elim⟩
          ext v; simp only [Set.mem_univ, iff_true, Set.mem_union, R0]
          by_cases hU : v ∈ U₁
          · exact Or.inl (Or.inl hU)
          · by_cases hK : v ∈ K1V
            · exact Or.inr hK
            · exact Or.inl (Or.inr ⟨hU, hK⟩)
        · -- Subcase B2: Prepend `(U₁, R0)` to `D₁` (from `G₁ = G.induce K1V`)!
          let C' : Set V := U₁ ∪ Subtype.val '' C₁
          let R' : Set V := R0 ∪ Subtype.val '' R₁
          let Ul' : Set V := Subtype.val '' U_last₁
          have hCpart_lift_crit :
              ∀ i : Fin D₁.l, IsCriticalClique G (Subtype.val '' D₁.Cpart i) := by
            intro i
            obtain ⟨u, hu⟩ := isCriticalClique_iff_exists_eq.mp (D₁.Cpart_crit i)
            rw [isCriticalClique_iff_exists_eq]
            refine ⟨u.1, ?_⟩
            ext v
            constructor
            · rintro ⟨v', hv', rfl⟩
              have htwin₁ : TrueTwinEq G₁ u v' := by rw [hu] at hv'; exact hv'
              ext w
              simp only [mem_closedNeighborSet]
              by_cases hwU : w ∈ U₁
              · exact iff_of_true (Or.inr (hwU u.1 (fun h ↦ hK1V_sub u.2 (h ▸ hwU))).symm)
                  (Or.inr (hwU v'.1 (fun h ↦ hK1V_sub v'.2 (h ▸ hwU))).symm)
              · by_cases hwK1 : w ∈ K1V
                · have hmem : (⟨w, hwK1⟩ : K1V) ∈ closedNeighborSet G₁ u ↔
                      (⟨w, hwK1⟩ : K1V) ∈ closedNeighborSet G₁ v' := by rw [htwin₁]
                  simpa [mem_closedNeighborSet, Subtype.ext_iff, G₁] using hmem
                · have hwR0 : w ∈ R0 := ⟨hwU, hwK1⟩
                  exact iff_of_false
                    (fun h ↦ h.elim (fun heq ↦ hwK1 (heq ▸ u.2)) (hK1_R0_nonadj u.1 u.2 w hwR0))
                    (fun h ↦ h.elim (fun heq ↦ hwK1 (heq ▸ v'.2)) (hK1_R0_nonadj v'.1 v'.2 w hwR0))
            · intro htwin
              have hvK1 : v ∈ K1V := by
                by_contra hvnot
                by_cases hvU : v ∈ U₁
                · obtain ⟨r, hr⟩ := hR0_ne
                  have hr_v : r ∈ closedNeighborSet G v := Or.inr (hvU r (fun h ↦ hr.1 (h ▸ hvU)))
                  rw [← htwin] at hr_v
                  rcases hr_v with rfl | hadj
                  · exact hr.2 u.2
                  · exact hK1_R0_nonadj u.1 u.2 r hr hadj
                · have hvR0 : v ∈ R0 := ⟨hvU, hvnot⟩
                  have hv_v : v ∈ closedNeighborSet G v := Or.inl rfl
                  rw [← htwin] at hv_v
                  rcases hv_v with h | hadj
                  · exact hvnot (h ▸ u.2)
                  · exact hK1_R0_nonadj u.1 u.2 v hvR0 hadj
              refine ⟨⟨v, hvK1⟩, ?_, rfl⟩
              rw [hu]
              ext w
              have hmem : w.1 ∈ closedNeighborSet G u.1 ↔ w.1 ∈ closedNeighborSet G v := by
                rw [htwin]
              simpa [mem_closedNeighborSet, Subtype.ext_iff, G₁] using hmem
          have hRpart_lift_mod : ∀ i : Fin D₁.l, G.IsModule (Subtype.val '' D₁.Rpart i) := by
            intro i x hx u v hu hv
            rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
            by_cases hxU : x ∈ U₁
            · exact iff_of_true (hxU u'.1 (fun h ↦ hK1V_sub u'.2 (h ▸ hxU)))
                (hxU v'.1 (fun h ↦ hK1V_sub v'.2 (h ▸ hxU)))
            · by_cases hxK1 : x ∈ K1V
              · have hxnot : (⟨x, hxK1⟩ : K1V) ∉ D₁.Rpart i := fun h ↦ hx ⟨_, h, rfl⟩
                exact (D₁.Rpart_mod i).adj_iff hxnot hu' hv'
              · have hxR0 : x ∈ R0 := ⟨hxU, hxK1⟩
                exact iff_of_false (fun h ↦ hK1_R0_nonadj u'.1 u'.2 x hxR0 h.symm)
                  (fun h ↦ hK1_R0_nonadj v'.1 v'.2 x hxR0 h.symm)
          let Cpart' : Fin (D₁.l + 1) → Set V := Fin.cases U₁ (fun i ↦ Subtype.val '' D₁.Cpart i)
          let Rpart' : Fin (D₁.l + 1) → Set V := Fin.cases R0 (fun i ↦ Subtype.val '' D₁.Rpart i)
          have hC_eq' : C' = ⋃ i : Fin (D₁.l + 1), Cpart' i := by
            ext v
            simp only [C', Set.mem_union, Set.mem_image, Set.mem_iUnion, Cpart']
            constructor
            · rintro (hvU | ⟨x, hx, rfl⟩)
              · exact ⟨0, hvU⟩
              · rw [D₁.C_eq] at hx
                rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
                exact ⟨i.succ, ⟨x, hi, rfl⟩⟩
            · rintro ⟨i, hi⟩
              cases i using Fin.cases with
              | zero => exact Or.inl hi
              | succ j => rcases hi with ⟨x, hx, rfl⟩; exact Or.inr ⟨x, D₁.Cpart_subset j hx, rfl⟩
          have hR_eq' : R' = ⋃ i : Fin (D₁.l + 1), Rpart' i := by
            ext v
            simp only [R', Set.mem_union, Set.mem_image, Set.mem_iUnion, Rpart']
            constructor
            · rintro (hvR | ⟨x, hx, rfl⟩)
              · exact ⟨0, hvR⟩
              · rw [D₁.R_eq] at hx
                rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
                exact ⟨i.succ, ⟨x, hi, rfl⟩⟩
            · rintro ⟨i, hi⟩
              cases i using Fin.cases with
              | zero => exact Or.inl hi
              | succ j => rcases hi with ⟨x, hx, rfl⟩; exact Or.inr ⟨x, D₁.Rpart_subset j hx, rfl⟩
          have hdisj_CR' : Disjoint C' R' := by
            rw [Set.disjoint_left]
            rintro v (hvU | ⟨x, hxC, rfl⟩) (hvR0 | ⟨y, hyR, hyx⟩)
            · exact hvR0.1 hvU
            · exact hK1V_sub y.2 (hyx ▸ hvU)
            · exact hvR0.2 x.2
            · exact Set.disjoint_left.mp D₁.disj_CR hxC (Subtype.ext hyx ▸ hyR)
          have huniv' : C' ∪ R' ∪ Ul' = Set.univ := by
            ext v; simp only [Set.mem_univ, iff_true, Set.mem_union, C', R', Ul']
            by_cases hvU : v ∈ U₁
            · exact Or.inl (Or.inl (Or.inl hvU))
            · by_cases hvK1 : v ∈ K1V
              · have h1 : (⟨v, hvK1⟩ : K1V) ∈ C₁ ∪ R₁ ∪ U_last₁ := huniv₁ ▸ Set.mem_univ _
                rcases h1 with (hC | hR) | hU
                · exact Or.inl (Or.inl (Or.inr ⟨⟨v, hvK1⟩, hC, rfl⟩))
                · exact Or.inl (Or.inr (Or.inr ⟨⟨v, hvK1⟩, hR, rfl⟩))
                · exact Or.inr ⟨⟨v, hvK1⟩, hU, rfl⟩
              · exact Or.inl (Or.inr (Or.inl ⟨hvU, hvK1⟩))
          have hdisj_Ul' : Disjoint (C' ∪ R') Ul' := by
            rw [Set.disjoint_left]
            rintro v ((hvU | ⟨x, hx, rfl⟩) | (hvR0 | ⟨x, hx, rfl⟩)) ⟨y, hy, hyx⟩
            · exact hK1V_sub y.2 (hyx ▸ hvU)
            · exact Set.disjoint_left.mp hdisj₁ (Or.inl hx) (Subtype.ext hyx ▸ hy)
            · exact hvR0.2 (hyx ▸ y.2)
            · exact Set.disjoint_left.mp hdisj₁ (Or.inr hx) (Subtype.ext hyx ▸ hy)
          let D : CombDecomp G C' R' := {
            l := D₁.l + 1
            hl := Nat.succ_le_succ (Nat.zero_le _)
            Cpart := Cpart'
            Rpart := Rpart'
            Vp := ∅
            Vf := Ul'
            disj_CR := hdisj_CR'
            C_clique := by
              rintro x (hxU | ⟨x', hx', rfl⟩) y (hyU | ⟨y', hy', rfl⟩) hne
              · exact hxU y hne.symm
              · exact hxU y'.1 hne.symm
              · exact (hyU x'.1 hne).symm
              · exact D₁.C_clique hx' hy' (fun h ↦ hne (congrArg Subtype.val h))
            Cpart_crit := fun i ↦ Fin.cases hU₁_crit hCpart_lift_crit i
            Cpart_disj := by
              intro i j hne
              refine Fin.cases (motive := fun i ↦ i ≠ j → Disjoint (Cpart' i) (Cpart' j))
                (fun hne ↦ Fin.cases (motive := fun j ↦ 0 ≠ j → Disjoint U₁ (Cpart' j))
                  (fun h ↦ (h rfl).elim)
                  (fun j _ ↦ Set.disjoint_left.mpr fun _ hu ⟨x, _, hxu⟩ ↦ hK1V_sub x.2 (hxu ▸ hu))
                  j hne)
                (fun i hne ↦ Fin.cases (motive := fun j ↦ i.succ ≠ j →
                    Disjoint (Subtype.val '' D₁.Cpart i) (Cpart' j))
                  (fun _ ↦ Set.disjoint_left.mpr fun _ ⟨x, _, hxu⟩ hu ↦ hK1V_sub x.2 (hxu ▸ hu))
                  (fun j hne ↦ Set.disjoint_image_of_injective Subtype.val_injective
                    (D₁.Cpart_disj fun h ↦ hne (congrArg Fin.succ h)))
                  j hne)
                i hne
            C_eq := hC_eq'
            Rpart_nonempty := fun i ↦ Fin.cases hR0_ne (fun j ↦ (D₁.Rpart_nonempty j).image _) i
            Rpart_disj := by
              intro i j hne
              refine Fin.cases (motive := fun i ↦ i ≠ j → Disjoint (Rpart' i) (Rpart' j))
                (fun hne ↦ Fin.cases (motive := fun j ↦ 0 ≠ j → Disjoint R0 (Rpart' j))
                  (fun h ↦ (h rfl).elim)
                  (fun j _ ↦ Set.disjoint_left.mpr fun _ hr ⟨x, _, hxr⟩ ↦ hr.2 (hxr ▸ x.2))
                  j hne)
                (fun i hne ↦ Fin.cases (motive := fun j ↦ i.succ ≠ j →
                    Disjoint (Subtype.val '' D₁.Rpart i) (Rpart' j))
                  (fun _ ↦ Set.disjoint_left.mpr fun _ ⟨x, _, hxr⟩ hr ↦ hr.2 (hxr ▸ x.2))
                  (fun j hne ↦ Set.disjoint_image_of_injective Subtype.val_injective
                    (D₁.Rpart_disj fun h ↦ hne (congrArg Fin.succ h)))
                  j hne)
                i hne
            Rpart_nonadj := by
              intro i j hne
              cases i using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => exact (hne rfl).elim
                | succ j =>
                  rintro u hu _ ⟨v', _, rfl⟩ hadj
                  exact hK1_R0_nonadj v'.1 v'.2 u hu hadj.symm
              | succ i =>
                cases j using Fin.cases with
                | zero =>
                  rintro _ ⟨u', _, rfl⟩ v hv hadj
                  exact hK1_R0_nonadj u'.1 u'.2 v hv hadj
                | succ j =>
                  rintro _ ⟨u', hu', rfl⟩ _ ⟨v', hv', rfl⟩ hadj
                  exact D₁.Rpart_nonadj (fun h ↦ hne (congrArg Fin.succ h)) u' hu' v' hv' hadj
            Rpart_tp := fun _ ↦ htp.induce_set _
            Rpart_mod := fun i ↦ Fin.cases hR0_mod hRpart_lift_mod i
            R_eq := hR_eq'
            adj_C_R := by
              intro i x hx j y hy
              cases i using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => exact iff_of_true (hx y (fun h ↦ hy.1 (h ▸ hx))) le_rfl
                | succ j =>
                  rcases hy with ⟨y', _, rfl⟩
                  exact iff_of_true (hx y'.1 (fun h ↦ hK1V_sub y'.2 (h ▸ hx))) (Fin.zero_le _)
              | succ i =>
                rcases hx with ⟨x', hx', rfl⟩
                cases j using Fin.cases with
                | zero =>
                  exact iff_of_false (hK1_R0_nonadj x'.1 x'.2 y hy)
                    (not_le_of_gt (Fin.succ_pos i))
                | succ j =>
                  rcases hy with ⟨y', hy', rfl⟩
                  have := D₁.adj_C_R i x' hx' j y' hy'
                  simpa [Fin.succ_le_succ_iff, G₁] using this
            disj_Vp_Vf := Set.empty_disjoint _
            disj_Vp_CR := Set.empty_disjoint _
            disj_Vf_CR := hdisj_Ul'.symm
            ext_C := fun x hx ↦ by
              ext w
              simp only [Set.mem_ofPred_eq, Set.empty_union]
              constructor
              · rintro ⟨hwCR, _⟩
                have hw : w ∈ C' ∪ R' ∪ Ul' := huniv' ▸ Set.mem_univ _
                exact hw.resolve_left hwCR
              · rintro ⟨w', hw', rfl⟩
                refine ⟨fun h ↦ Set.disjoint_left.mp hdisj_Ul' h ⟨w', hw', rfl⟩, ?_⟩
                rcases hx with hxU | ⟨x', hx', rfl⟩
                · exact hxU w'.1 (fun h ↦ hK1V_sub w'.2 (h ▸ hxU))
                · have hmem : w' ∈ {z : K1V | z ∉ C₁ ∪ R₁ ∧ G₁.Adj x' z} := by
                    rw [D₁.ext_C x' hx', hVp₁, hVf₁, Set.empty_union]; exact hw'
                  exact hmem.2
            ext_R := fun y hy ↦ by
              ext w
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro hwCR
              have hwUl : w ∈ Ul' := (huniv' ▸ Set.mem_univ w : w ∈ C' ∪ R' ∪ Ul').resolve_left hwCR
              rcases hwUl with ⟨w', hw', rfl⟩
              rcases hy with hyR0 | ⟨y', hy', rfl⟩
              · exact fun h ↦ hK1_R0_nonadj w'.1 w'.2 y hyR0 h.symm
              · intro hadj
                have hmem : w' ∈ {z : K1V | z ∉ C₁ ∪ R₁ ∧ G₁.Adj y' z} :=
                  ⟨fun h ↦ Set.disjoint_left.mp hdisj₁ h hw', hadj⟩
                rw [D₁.ext_R y' hy', hVp₁] at hmem
                exact hmem }
          refine ⟨C', R', Ul', D, huniv', hdisj_Ul', rfl, rfl, ?_, ?_⟩
          · intro hUl_ne
            have hUl1_ne : U_last₁.Nonempty := by
              rcases hUl_ne with ⟨_, x, hx, rfl⟩; exact ⟨x, hx⟩
            obtain ⟨hcrit₁, hcard₁⟩ := hUl_ne₁ hUl1_ne
            refine ⟨?_, by rwa [Set.ncard_image_of_injective _ Subtype.val_injective]⟩
            obtain ⟨u, hu⟩ := isCriticalClique_iff_exists_eq.mp hcrit₁
            rw [isCriticalClique_iff_exists_eq]
            refine ⟨u.1, ?_⟩
            ext v
            constructor
            · rintro ⟨v', hv', rfl⟩
              have htwin₁ : TrueTwinEq G₁ u v' := by rw [hu] at hv'; exact hv'
              ext w
              simp only [mem_closedNeighborSet]
              by_cases hwU : w ∈ U₁
              · exact iff_of_true (Or.inr (hwU u.1 (fun h ↦ hK1V_sub u.2 (h ▸ hwU))).symm)
                  (Or.inr (hwU v'.1 (fun h ↦ hK1V_sub v'.2 (h ▸ hwU))).symm)
              · by_cases hwK1 : w ∈ K1V
                · have hmem : (⟨w, hwK1⟩ : K1V) ∈ closedNeighborSet G₁ u ↔
                      (⟨w, hwK1⟩ : K1V) ∈ closedNeighborSet G₁ v' := by rw [htwin₁]
                  simpa [mem_closedNeighborSet, Subtype.ext_iff, G₁] using hmem
                · have hwR0 : w ∈ R0 := ⟨hwU, hwK1⟩
                  exact iff_of_false
                    (fun h ↦ h.elim (fun heq ↦ hwK1 (heq ▸ u.2)) (hK1_R0_nonadj u.1 u.2 w hwR0))
                    (fun h ↦ h.elim (fun heq ↦ hwK1 (heq ▸ v'.2)) (hK1_R0_nonadj v'.1 v'.2 w hwR0))
            · intro htwin
              have hvK1 : v ∈ K1V := by
                by_contra hvnot
                by_cases hvU : v ∈ U₁
                · obtain ⟨r, hr⟩ := hR0_ne
                  have hr_v : r ∈ closedNeighborSet G v := Or.inr (hvU r (fun h ↦ hr.1 (h ▸ hvU)))
                  rw [← htwin] at hr_v
                  rcases hr_v with rfl | hadj
                  · exact hr.2 u.2
                  · exact hK1_R0_nonadj u.1 u.2 r hr hadj
                · have hvR0 : v ∈ R0 := ⟨hvU, hvnot⟩
                  have hv_v : v ∈ closedNeighborSet G v := Or.inl rfl
                  rw [← htwin] at hv_v
                  rcases hv_v with h | hadj
                  · exact hvnot (h ▸ u.2)
                  · exact hK1_R0_nonadj u.1 u.2 v hvR0 hadj
              refine ⟨⟨v, hvK1⟩, ?_, rfl⟩
              rw [hu]
              ext w
              have hmem : w.1 ∈ closedNeighborSet G u.1 ↔ w.1 ∈ closedNeighborSet G v := by
                rw [htwin]
              simpa [mem_closedNeighborSet, Subtype.ext_iff, G₁] using hmem
          · intro hUl_emp
            have hUl1_emp : U_last₁ = ∅ := by
              ext x; simp only [Set.mem_empty_iff_false, iff_false]
              intro hx
              have : x.1 ∈ Ul' := ⟨x, hx, rfl⟩
              rw [hUl_emp] at this; exact this
            obtain ⟨hlast_le, hlast_big⟩ := hUl_emp₁ hUl1_emp
            have hidx_eq : (⟨D₁.l + 1 - 1, by omega⟩ : Fin (D₁.l + 1)) =
                Fin.succ ⟨D₁.l - 1, by have := D₁.hl; omega⟩ := by
              ext; simp; have := D₁.hl; omega
            have hRlast_eq : D.Rpart ⟨D.l - 1, by have := D.hl; omega⟩ =
                Subtype.val '' D₁.Rpart ⟨D₁.l - 1, by have := D₁.hl; omega⟩ := by
              change Rpart' ⟨D₁.l + 1 - 1, _⟩ = _
              rw [hidx_eq]; rfl
            have hClast_eq : D.Cpart ⟨D.l - 1, by have := D.hl; omega⟩ =
                Subtype.val '' D₁.Cpart ⟨D₁.l - 1, by have := D₁.hl; omega⟩ := by
              change Cpart' ⟨D₁.l + 1 - 1, _⟩ = _
              rw [hidx_eq]; rfl
            refine ⟨by rw [hRlast_eq, Set.ncard_image_of_injective _ Subtype.val_injective]
                       exact hlast_le, Or.inr ?_⟩
            rw [hClast_eq, hRlast_eq, ← Set.image_union,
              Set.ncard_image_of_injective _ Subtype.val_injective]
            rcases hlast_big with hl1 | hbig
            · -- When D₁.l = 1, Cpart 0 ∪ Rpart 0 = C₁ ∪ R₁ = Set.univ (in K1V), which has size > α!
              have hfull : D₁.Cpart ⟨D₁.l - 1, by have := D₁.hl; omega⟩ ∪
                  D₁.Rpart ⟨D₁.l - 1, by have := D₁.hl; omega⟩ = Set.univ := by
                ext x
                simp only [Set.mem_univ, iff_true, Set.mem_union]
                have hx : x ∈ C₁ ∪ R₁ ∪ U_last₁ := huniv₁ ▸ Set.mem_univ x
                rw [hUl1_emp, Set.union_empty] at hx
                rcases hx with hC | hR
                · left; rw [D₁.C_eq] at hC
                  rcases Set.mem_iUnion.mp hC with ⟨i, hi⟩
                  have heq : i = ⟨D₁.l - 1, by have := D₁.hl; omega⟩ := by ext; omega
                  exact heq ▸ hi
                · right; rw [D₁.R_eq] at hR
                  rcases Set.mem_iUnion.mp hR with ⟨i, hi⟩
                  have heq : i = ⟨D₁.l - 1, by have := D₁.hl; omega⟩ := by ext; omega
                  exact heq ▸ hi
              rw [hfull, Set.ncard_univ, Nat.card_coe_set_eq, hK1V_card]
              exact hK₁_big
            · exact hbig
      · -- Case A: every component K of G \ U₁ has size ≤ α!
        push Not at hex_big
        have hR_card : U₁ᶜ.ncard ≤ 3 * α := by
          have h1 := card_le_three_mul_of_components_le hGrest_no hex_big
          rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
        have hU₁c_mod : G.IsModule U₁ᶜ := by
          intro x hx u v hu hv
          have hxU : x ∈ U₁ := by by_contra h; exact hx h
          exact iff_of_true (hxU u (fun h ↦ hu (h ▸ hxU))) (hxU v (fun h ↦ hv (h ▸ hxU)))
        let D : CombDecomp G U₁ U₁ᶜ := {
          l := 1
          hl := le_rfl
          Cpart := fun _ ↦ U₁
          Rpart := fun _ ↦ U₁ᶜ
          Vp := ∅
          Vf := ∅
          disj_CR := disjoint_compl_right
          C_clique := hU₁_crit.isClique
          Cpart_crit := fun _ ↦ hU₁_crit
          Cpart_disj := fun i j hne ↦ (hne (Subsingleton.elim i j)).elim
          C_eq := by ext v; simp
          Rpart_nonempty := fun _ ↦ hU₁_compl_ne
          Rpart_disj := fun i j hne ↦ (hne (Subsingleton.elim i j)).elim
          Rpart_nonadj := fun hne ↦ (hne (Subsingleton.elim _ _)).elim
          Rpart_tp := fun _ ↦ hGrest_tp
          Rpart_mod := fun _ ↦ hU₁c_mod
          R_eq := by ext v; simp
          adj_C_R := fun _ x hx _ y hy ↦
            iff_of_true (hx y (fun h ↦ hy (h ▸ hx))) (le_of_eq (Subsingleton.elim _ _))
          disj_Vp_Vf := Set.empty_disjoint _
          disj_Vp_CR := Set.empty_disjoint _
          disj_Vf_CR := Set.empty_disjoint _
          ext_C := fun _ _ ↦ by ext w; simp
          ext_R := fun _ _ ↦ by ext w; simp }
        refine ⟨U₁, U₁ᶜ, ∅, D, by simp, Set.disjoint_empty _, rfl, rfl,
          fun h ↦ (Set.not_nonempty_empty h).elim, fun _ ↦ ⟨hR_card, Or.inl rfl⟩⟩

/-- **Lemma 5 (sharp repaired form)** (`lem:nodam`): Let `G` be a connected finite trivially
perfect graph with no `(α + 1)`-sized anti-matching. Then either `G` is complete (`⊤`), or there
exist a genuine comb `(C, R)` (with all teeth nonempty) and a (possibly empty) terminal critical
clique `U_last = V_f` such that `V = C ∪ R ∪ U_last`, `V_p = ∅`, `|R| ≤ 4α` when `U_last = ∅`, and
`|R| ≤ α` when `U_last ≠ ∅`. -/
theorem lem_nodam_repaired {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (htp : IsTriviallyPerfect G)
    {α : ℕ} (hno : ∀ D : Finset (Sym2 V), IsAntiMatching G D → D.card ≤ α) :
    G = ⊤ ∨
    ∃ (C R U_last : Set V) (D : CombDecomp G C R),
      C ∪ R ∪ U_last = Set.univ ∧
      Disjoint (C ∪ R) U_last ∧
      D.Vp = ∅ ∧ D.Vf = U_last ∧
      (U_last = ∅ → R.ncard ≤ 4 * α) ∧
      (U_last.Nonempty → IsCriticalClique G U_last ∧ R.ncard ≤ α) := by
  have : Fintype V := Fintype.ofFinite V
  rcases nodam_repaired_aux (Fintype.card V) le_rfl G hconn htp α hno with
    h | ⟨C, R, U_last, D, huniv, hdisj, hVp, hVf, hne, hemp⟩
  · exact Or.inl h
  · right
    refine ⟨C, R, U_last, D, huniv, hdisj, hVp, hVf, ?_, ?_⟩
    · intro hU
      obtain ⟨hlast_le, hlast_big⟩ := hemp hU
      let last : Fin D.l := ⟨D.l - 1, by have := D.hl; omega⟩
      have hlast_le' : (D.Rpart last).ncard ≤ 3 * α := hlast_le
      rcases hlast_big with hl1 | hbig
      · have hR_eq : R = D.Rpart last := by
          ext v
          have hmem : v ∈ R ↔ ∃ i, v ∈ D.Rpart i := by
            conv_lhs => rw [D.R_eq]
            exact Set.mem_iUnion
          rw [hmem]
          refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ⟨last, h⟩⟩
          have h : i = last := by ext; omega
          exact h ▸ hi
        rw [hR_eq]; omega
      · let Rprev : Set V := ⋃ (i : Fin D.l) (_ : i < last), D.Rpart i
        let Slast : Set V := D.Cpart last ∪ D.Rpart last
        have hbig' : α < Slast.ncard := hbig
        have hdisj_RS : Disjoint Rprev Slast := by
          rw [Set.disjoint_left]
          intro v hvR hvS
          simp only [Rprev, Set.mem_iUnion, exists_prop] at hvR
          rcases hvR with ⟨i, hi, hvi⟩
          rcases hvS with hvC | hvR'
          · exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset last hvC) (D.Rpart_subset i hvi)
          · exact Set.disjoint_left.mp (D.Rpart_disj (ne_of_lt hi)) hvi hvR'
        have hnonadj_RS : ∀ a ∈ Rprev, ∀ b ∈ Slast, ¬ G.Adj a b := by
          intro a ha b hb hab
          simp only [Rprev, Set.mem_iUnion, exists_prop] at ha
          rcases ha with ⟨i, hi, hai⟩
          rcases hb with hbC | hbR
          · exact not_le_of_gt hi ((D.adj_C_R last b hbC i a hai).mp hab.symm)
          · exact D.Rpart_nonadj (ne_of_lt hi) a hai b hbR hab
        have hRprev_le : Rprev.ncard ≤ α := by
          by_contra hgt; push Not at hgt
          obtain ⟨M, hMam, _, hMcard⟩ :=
            exists_antiMatching_of_disjoint_nonadj hdisj_RS hnonadj_RS hgt hbig'
          have := hno M hMam; omega
        have hR_sub : R ⊆ Rprev ∪ D.Rpart last := by
          intro v hv
          rw [D.R_eq] at hv
          rcases Set.mem_iUnion.mp hv with ⟨i, hi⟩
          by_cases hlt : i < last
          · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hi⟩⟩)
          · have heq : i = last := by
              ext; simp [last]; have := i.isLt; simp [Fin.lt_def, last] at hlt; omega
            exact Or.inr (heq ▸ hi)
        have h1 := (Set.ncard_le_ncard hR_sub).trans (Set.ncard_union_le Rprev (D.Rpart last))
        omega
    · intro hUne
      obtain ⟨hcrit, hbig⟩ := hne hUne
      refine ⟨hcrit, ?_⟩
      by_contra hgt; push Not at hgt
      have hdisj_RU : Disjoint R U_last :=
        Set.disjoint_left.mpr fun _ hr hu ↦ Set.disjoint_left.mp hdisj (Or.inr hr) hu
      have hnonadj_RU : ∀ a ∈ R, ∀ b ∈ U_last, ¬ G.Adj a b := by
        intro a ha b hb hab
        have hbnotCR : b ∉ C ∪ R := fun h ↦ Set.disjoint_left.mp hdisj h hb
        have hmem : b ∈ {w | w ∉ C ∪ R ∧ G.Adj a w} := ⟨hbnotCR, hab⟩
        rw [D.ext_R a ha, hVp] at hmem
        exact hmem
      obtain ⟨M, hMam, _, hMcard⟩ :=
        exists_antiMatching_of_disjoint_nonadj hdisj_RU hnonadj_RU hgt hbig
      have := hno M hMam; omega


end Papers.arxiv_2306_16899

end
