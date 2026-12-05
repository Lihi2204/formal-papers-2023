module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Dürr, Mathieu Mari, Ulrike
   Schmidt-Kraepelin, "On price-induced minmax matchings", arXiv:2302.11902,
   https://arxiv.org/abs/2302.11902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Papers.arxiv_2302_11902.Keepable

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Upper Bound on the Competitive Ratio via the Petersen Graph (Section 3)

Formalization of Section 3 (`sec:upper`, Proposition 1, `main.tex:330-571`) of
*On price-induced minmax matchings* (Christoph Dürr, Mathieu Mari, Ulrike Schmidt-Kraepelin,
`arXiv:2302.11902`), reusing `SimpleGraph.petersenGraph` from
`PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic`.

## Main results

- `matchingNumber_petersenGraph`: the Petersen graph has maximum matching size `5`.
- `minmaxMatchingSize_petersenGraph`: the Petersen graph has minmax matching size `3`.
- `petersenGraph_minmax_le_three`: for every real vertex pricing `p : (Fin 5 × Bool) → ℝ`, the
  minmax matching size of `priceSubgraph petersenGraph p` is at most `3`.
- `petersenGraph_upper_bound` (Proposition 1, `main.tex:330-333`): the Petersen graph has minmax
  matching size `3`, no vertex pricing `p : (Fin 5 × Bool) → [0, 1]` yields a price-induced
  subgraph with minmax matching size larger than `3`, and its competitive ratio is `3 / 5`.
-/

public section

namespace Papers.arxiv_2302_11902

open SimpleGraph

/-! ### 1. Maximum and Minmax Matchings of the Petersen Graph -/

section PetersenBasic

/-- The Petersen graph has a maximum matching of size `5` (the `5` spoke edges). -/
theorem matchingNumber_petersenGraph : matchingNumber petersenGraph = 5 := by
  apply le_antisymm
  · have h := two_mul_matchingNumber_le_card petersenGraph
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    omega
  · let M : petersenGraph.Subgraph :=
      { verts := Set.univ
        Adj := fun x y ↦ x.1 = y.1 ∧ x.2 ≠ y.2
        adj_sub := fun {x y} ⟨h1, h2⟩ ↦ by
          rcases x with ⟨i, b1⟩
          rcases y with ⟨j, b2⟩
          cases b1 <;> cases b2 <;> simp_all [petersenGraph_adj]
        edge_vert := fun _ ↦ Set.mem_univ _
        symm.symm := fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩ }
    have hM : M.IsMatching := by
      intro x _
      rcases x with ⟨i, b⟩
      refine ⟨(i, !b), ⟨rfl, by cases b <;> simp⟩, fun y ⟨h1, h2⟩ ↦ ?_⟩
      rcases y with ⟨j, b'⟩
      dsimp only at h1 h2
      subst h1
      cases b <;> cases b' <;> simp_all
    have hcard : M.edgeSet.ncard = 5 := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
      have hv : M.verts.ncard = 10 := by
        simp [M]
      omega
    have hle := ncard_edgeSet_le_matchingNumber hM
    omega

/-- The Petersen graph has minmax matching size `3` (`fig:petersen-matching`, `main.tex:331`). -/
theorem minmaxMatchingSize_petersenGraph : minmaxMatchingSize petersenGraph = 3 := by
  apply le_antisymm
  · let V3 : Set (Fin 5 × Bool) :=
      {(0, false), (0, true), (2, false), (3, false), (1, true), (4, true)}
    let M : petersenGraph.Subgraph :=
      { verts := V3
        Adj := fun x y ↦
          (x = (0, false) ∧ y = (0, true)) ∨ (x = (0, true) ∧ y = (0, false)) ∨
          (x = (2, false) ∧ y = (3, false)) ∨ (x = (3, false) ∧ y = (2, false)) ∨
          (x = (1, true) ∧ y = (4, true)) ∨ (x = (4, true) ∧ y = (1, true))
        adj_sub := fun h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        edge_vert := fun h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V3]
        symm.symm := fun _ _ h ↦ by tauto }
    have hM : M.IsMatching := by
      intro x hx
      simp only [M, V3, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨(0, true), by simp [M], fun y hy ↦ ?_⟩
        rcases hy with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rfl
        all_goals exact absurd h (by decide)
      · refine ⟨(0, false), by simp [M], fun y hy ↦ ?_⟩
        rcases hy with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h (by decide)
        · rfl
        all_goals exact absurd h (by decide)
      · refine ⟨(3, false), by simp [M], fun y hy ↦ ?_⟩
        rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl
        all_goals exact absurd h (by decide)
      · refine ⟨(2, false), by simp [M], fun y hy ↦ ?_⟩
        rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl
        all_goals exact absurd h (by decide)
      · refine ⟨(4, true), by simp [M], fun y hy ↦ ?_⟩
        rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl
        · exact absurd h (by decide)
      · refine ⟨(1, true), by simp [M], fun y hy ↦ ?_⟩
        rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl
    have hMax : IsMaximalMatching M := by
      rw [isMaximalMatching_iff]
      refine ⟨hM, fun u v huv ↦ ?_⟩
      by_contra hcov
      push Not at hcov
      have hcheck : ∀ a b : Fin 5 × Bool,
          a ∉ ({(0, false), (0, true), (2, false), (3, false), (1, true), (4, true)} :
            Finset (Fin 5 × Bool)) →
          b ∉ ({(0, false), (0, true), (2, false), (3, false), (1, true), (4, true)} :
            Finset (Fin 5 × Bool)) →
          ¬ petersenGraph.Adj a b := by decide
      exact hcheck u v (by simpa [M, V3] using hcov.1) (by simpa [M, V3] using hcov.2) huv
    have hcard : M.edgeSet.ncard = 3 := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
      have hv : M.verts.ncard = 6 := by
        let F : Finset (Fin 5 × Bool) :=
          {(0, false), (0, true), (2, false), (3, false), (1, true), (4, true)}
        have hF : F.card = 6 := by decide
        have hcoe : (F : Set (Fin 5 × Bool)) = M.verts := by
          simp [F, M, V3]
        rw [← hcoe, Set.ncard_coe_finset, hF]
      omega
    exact hcard ▸ minmaxMatchingSize_le_ncard_edgeSet hMax
  · have h := matchingNumber_le_two_mul_minmaxMatchingSize petersenGraph
    rw [matchingNumber_petersenGraph] at h
    omega

end PetersenBasic

/-! ### 2. $S_5$ Automorphisms and 4-Matching Orbit Reduction -/

section PetersenSymmetry

private def petPair : Fin 5 × Bool → Fin 5 × Fin 5
  | (0, false) => (0, 1)
  | (1, false) => (2, 3)
  | (2, false) => (4, 0)
  | (3, false) => (1, 2)
  | (4, false) => (3, 4)
  | (0, true) => (2, 4)
  | (1, true) => (1, 4)
  | (2, true) => (1, 3)
  | (3, true) => (0, 3)
  | (4, true) => (0, 2)

private def petOfPair (a b : Fin 5) : Fin 5 × Bool :=
  let lo := if a.val ≤ b.val then a else b
  let hi := if a.val ≤ b.val then b else a
  match lo.val, hi.val with
  | 0, 1 => (0, false)
  | 2, 3 => (1, false)
  | 0, 4 => (2, false)
  | 1, 2 => (3, false)
  | 3, 4 => (4, false)
  | 2, 4 => (0, true)
  | 1, 4 => (1, true)
  | 1, 3 => (2, true)
  | 0, 3 => (3, true)
  | 0, 2 => (4, true)
  | _, _ => (0, false)

private lemma petPair_ne (v : Fin 5 × Bool) : (petPair v).1 ≠ (petPair v).2 := by
  revert v; decide

private lemma petOfPair_petPair (v : Fin 5 × Bool) :
    petOfPair (petPair v).1 (petPair v).2 = v := by
  revert v; decide

private lemma petOfPair_comm (a b : Fin 5) : petOfPair a b = petOfPair b a := by
  revert a b; decide

private lemma petPair_petOfPair (a b : Fin 5) (hab : a ≠ b) :
    petPair (petOfPair a b) = (a, b) ∨ petPair (petOfPair a b) = (b, a) := by
  revert a b hab; decide

private lemma petersenGraph_adj_iff_petPair (u v : Fin 5 × Bool) :
    petersenGraph.Adj u v ↔
      (petPair u).1 ≠ (petPair v).1 ∧ (petPair u).1 ≠ (petPair v).2 ∧
      (petPair u).2 ≠ (petPair v).1 ∧ (petPair u).2 ≠ (petPair v).2 := by
  revert u v; decide

private def petAutFun (σ : Equiv.Perm (Fin 5)) (v : Fin 5 × Bool) : Fin 5 × Bool :=
  petOfPair (σ (petPair v).1) (σ (petPair v).2)

private lemma petAutFun_inv (σ : Equiv.Perm (Fin 5)) (v : Fin 5 × Bool) :
    petAutFun σ.symm (petAutFun σ v) = v := by
  dsimp only [petAutFun]
  have hne : σ (petPair v).1 ≠ σ (petPair v).2 := fun h ↦ petPair_ne v (σ.injective h)
  rcases petPair_petOfPair (σ (petPair v).1) (σ (petPair v).2) hne with h | h
  · rw [h]
    simp only [Equiv.symm_apply_apply]
    exact petOfPair_petPair v
  · rw [h]
    simp only [Equiv.symm_apply_apply]
    rw [petOfPair_comm]
    exact petOfPair_petPair v

private lemma petAutFun_adj (σ : Equiv.Perm (Fin 5)) (u v : Fin 5 × Bool) :
    petersenGraph.Adj (petAutFun σ u) (petAutFun σ v) ↔ petersenGraph.Adj u v := by
  rw [petersenGraph_adj_iff_petPair, petersenGraph_adj_iff_petPair]
  dsimp only [petAutFun]
  have hnu : σ (petPair u).1 ≠ σ (petPair u).2 := fun h ↦ petPair_ne u (σ.injective h)
  have hnv : σ (petPair v).1 ≠ σ (petPair v).2 := fun h ↦ petPair_ne v (σ.injective h)
  rcases petPair_petOfPair _ _ hnu with hu | hu <;>
    rcases petPair_petOfPair _ _ hnv with hv | hv <;>
    rw [hu, hv] <;>
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq] <;>
    tauto

private def petAut (σ : Equiv.Perm (Fin 5)) : petersenGraph ≃g petersenGraph where
  toFun := petAutFun σ
  invFun := petAutFun σ.symm
  left_inv := petAutFun_inv σ
  right_inv v := by simpa using petAutFun_inv σ.symm v
  map_rel_iff' := fun {u v} ↦ petAutFun_adj σ u v

private lemma fin5_eq_fifth {a b c d e x : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) : x = e := by
  have huniv : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, Ne.symm hea]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, Ne.symm heb]),
      Finset.card_insert_of_notMem (by simp [hcd, Ne.symm hec]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hed]),
      Finset.card_singleton]
    rfl
  have hx : x ∈ ({a, b, c, d, e} : Finset (Fin 5)) := by
    rw [huniv]; exact Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hxa
  · exact absurd rfl hxb
  · exact absurd rfl hxc
  · exact absurd rfl hxd
  · rfl

private lemma fin5_cases (t : Fin 5) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by
  revert t; decide

private lemma exists_perm_of_four_distinct (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin 5), σ a = 3 ∧ σ b = 4 ∧ σ c = 0 ∧ σ d = 2 := by
  have hex : ∃ e : Fin 5, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
    revert a b c d hab hac had hbc hbd hcd; decide
  obtain ⟨e, hea, heb, hec, hed⟩ := hex
  let f : Fin 5 → Fin 5 := fun x ↦
    if x = a then 3 else if x = b then 4 else if x = c then 0 else if x = d then 2 else 1
  have hf : ∀ z, (f z = 3 ↔ z = a) ∧ (f z = 4 ↔ z = b) ∧ (f z = 0 ↔ z = c) ∧
      (f z = 2 ↔ z = d) ∧ (f z = 1 ↔ z = e) := by
    intro z
    dsimp only [f]
    split_ifs with h1 h2 h3 h4
    · subst h1; simp [hab, hac, had, Ne.symm hea]
    · subst h2; simp [Ne.symm hab, hbc, hbd, Ne.symm heb]
    · subst h3; simp [Ne.symm hac, Ne.symm hbc, hcd, Ne.symm hec]
    · subst h4; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, Ne.symm hed]
    · have hze := fin5_eq_fifth hab hac had hbc hbd hcd hea heb hec hed h1 h2 h3 h4
      subst hze; simp [hea, heb, hec, hed]
  have hinj : Function.Injective f := by
    intro x y hxy
    have hfx := hf x
    have hfy := hf y
    rcases fin5_cases (f x) with h | h | h | h | h
    · rw [(hfx.2.2.1).mp h, (hfy.2.2.1).mp (hxy.symm.trans h)]
    · rw [(hfx.2.2.2.2).mp h, (hfy.2.2.2.2).mp (hxy.symm.trans h)]
    · rw [(hfx.2.2.2.1).mp h, (hfy.2.2.2.1).mp (hxy.symm.trans h)]
    · rw [(hfx.1).mp h, (hfy.1).mp (hxy.symm.trans h)]
    · rw [(hfx.2.1).mp h, (hfy.2.1).mp (hxy.symm.trans h)]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_, ?_, ?_, ?_⟩
  · simp [f]
  · simp [f, Ne.symm hab]
  · simp [f, Ne.symm hac, Ne.symm hbc]
  · simp [f, Ne.symm had, Ne.symm hbd, Ne.symm hcd]

private lemma exists_perm_of_three_distinct (x y z : Fin 5)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ σ : Equiv.Perm (Fin 5), σ x = 0 ∧ σ y = 3 ∧ σ z = 2 := by
  have hex : ∃ p q : Fin 5, p ≠ q ∧ p ≠ x ∧ p ≠ y ∧ p ≠ z ∧ q ≠ x ∧ q ≠ y ∧ q ≠ z := by
    revert x y z hxy hxz hyz; decide
  obtain ⟨p, q, hpq, hpx, hpy, hpz, hqx, hqy, hqz⟩ := hex
  let f : Fin 5 → Fin 5 := fun t ↦
    if t = x then 0 else if t = y then 3 else if t = z then 2 else if t = p then 1 else 4
  have hf : ∀ t, (f t = 0 ↔ t = x) ∧ (f t = 3 ↔ t = y) ∧ (f t = 2 ↔ t = z) ∧
      (f t = 1 ↔ t = p) ∧ (f t = 4 ↔ t = q) := by
    intro t
    dsimp only [f]
    split_ifs with h1 h2 h3 h4
    · subst h1; simp [hxy, hxz, Ne.symm hpx, Ne.symm hqx]
    · subst h2; simp [Ne.symm hxy, hyz, Ne.symm hpy, Ne.symm hqy]
    · subst h3; simp [Ne.symm hxz, Ne.symm hyz, Ne.symm hpz, Ne.symm hqz]
    · subst h4; simp [hpx, hpy, hpz, hpq]
    · have htq := fin5_eq_fifth hxy hxz (Ne.symm hpx) hyz (Ne.symm hpy) (Ne.symm hpz)
        hqx hqy hqz (Ne.symm hpq) h1 h2 h3 h4
      subst htq; simp [hqx, hqy, hqz, Ne.symm hpq]
  have hinj : Function.Injective f := by
    intro u v huv
    have hfu := hf u
    have hfv := hf v
    rcases fin5_cases (f u) with h | h | h | h | h
    · rw [(hfu.1).mp h, (hfv.1).mp (huv.symm.trans h)]
    · rw [(hfu.2.2.2.1).mp h, (hfv.2.2.2.1).mp (huv.symm.trans h)]
    · rw [(hfu.2.2.1).mp h, (hfv.2.2.1).mp (huv.symm.trans h)]
    · rw [(hfu.2.1).mp h, (hfv.2.1).mp (huv.symm.trans h)]
    · rw [(hfu.2.2.2.2).mp h, (hfv.2.2.2.2).mp (huv.symm.trans h)]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_, ?_, ?_⟩
  · simp [f]
  · simp [f, Ne.symm hxy]
  · simp [f, Ne.symm hxz, Ne.symm hyz]

private lemma pet_adj_pair_to_canon (u v : Fin 5 × Bool) (huv : petersenGraph.Adj u v) :
    ∃ σ : Equiv.Perm (Fin 5), petAut σ u = (4, false) ∧ petAut σ v = (4, true) := by
  have hdisj := (petersenGraph_adj_iff_petPair u v).mp huv
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_perm_of_four_distinct
    (petPair u).1 (petPair u).2 (petPair v).1 (petPair v).2
    (petPair_ne u) hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2 (petPair_ne v)
  refine ⟨σ, ?_, ?_⟩
  · change petOfPair (σ (petPair u).1) (σ (petPair u).2) = (4, false)
    rw [h1, h2]; decide
  · change petOfPair (σ (petPair v).1) (σ (petPair v).2) = (4, true)
    rw [h3, h4]; decide

private lemma pet_nonadj_pair_to_canon (u v : Fin 5 × Bool) (hne : u ≠ v)
    (hnadj : ¬ petersenGraph.Adj u v) :
    ∃ σ : Equiv.Perm (Fin 5), petAut σ u = (3, true) ∧ petAut σ v = (4, true) := by
  have hshare : ∃ x y z : Fin 5, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ((petPair u = (x, y) ∨ petPair u = (y, x)) ∧
       (petPair v = (x, z) ∨ petPair v = (z, x))) := by
    revert u v hne hnadj; decide
  obtain ⟨x, y, z, hxy, hxz, hyz, hu, hv⟩ := hshare
  obtain ⟨σ, hx, hy, hz⟩ := exists_perm_of_three_distinct x y z hxy hxz hyz
  refine ⟨σ, ?_, ?_⟩
  · change petOfPair (σ (petPair u).1) (σ (petPair u).2) = (3, true)
    rcases hu with hu | hu <;> rw [hu] <;> dsimp only <;> rw [hx, hy] <;> decide
  · change petOfPair (σ (petPair v).1) (σ (petPair v).2) = (4, true)
    rcases hv with hv | hv <;> rw [hv] <;> dsimp only <;> rw [hx, hz] <;> decide

/-- Canonical enumeration of the `15` edges of `SimpleGraph.petersenGraph`:
`0..4` are the spokes, `5..9` are the outer 5-cycle, and `10..14` are the inner pentagram. -/
private def petEdge (e : Fin 15) : (Fin 5 × Bool) × (Fin 5 × Bool) :=
  if h5 : e.val < 5 then
    let i : Fin 5 := ⟨e.val, h5⟩
    ((i, false), (i, true))
  else if h10 : e.val < 10 then
    let i : Fin 5 := ⟨e.val - 5, by omega⟩
    ((i, false), (i + 1, false))
  else
    let i : Fin 5 := ⟨e.val - 10, by omega⟩
    ((i, true), (i + 2, true))

private lemma petEdge_adj (e : Fin 15) :
    petersenGraph.Adj (petEdge e).1 (petEdge e).2 := by
  revert e; decide

private def petEdgeOf (u v : Fin 5 × Bool) : Option (Fin 15) :=
  (List.finRange 15).find? fun e ↦
    ((petEdge e).1 = u && (petEdge e).2 = v) || ((petEdge e).1 = v && (petEdge e).2 = u)

private lemma petEdgeOf_eq_some_iff (u v : Fin 5 × Bool) (e : Fin 15) :
    petEdgeOf u v = some e ↔ s(u, v) = s((petEdge e).1, (petEdge e).2) := by
  revert u v e; decide

private lemma exists_petEdge_of_adj (u v : Fin 5 × Bool) (h : petersenGraph.Adj u v) :
    ∃ e : Fin 15, s(u, v) = s((petEdge e).1, (petEdge e).2) := by
  revert u v h; decide

private lemma pet_adj_case1_pm {M : petersenGraph.Subgraph} (hM : M.IsMatching)
    (hverts : ∀ x : Fin 5 × Bool, x ∈ M.verts ↔ x ≠ (4, false) ∧ x ≠ (4, true)) :
    (M.Adj (0, false) (0, true) ∧ M.Adj (1, false) (1, true) ∧
      M.Adj (2, false) (2, true) ∧ M.Adj (3, false) (3, true)) ∨
    (M.Adj (0, false) (1, false) ∧ M.Adj (2, false) (3, false) ∧
      M.Adj (0, true) (2, true) ∧ M.Adj (1, true) (3, true)) := by
  have hpartner : ∀ x : Fin 5 × Bool, x ≠ (4, false) → x ≠ (4, true) →
      ∃ y : Fin 5 × Bool, M.Adj x y ∧ petersenGraph.Adj x y ∧ y ≠ (4, false) ∧ y ≠ (4, true) := by
    intro x h1 h2
    obtain ⟨y, hy⟩ := exists_adj_of_isMatching hM ((hverts x).mpr ⟨h1, h2⟩)
    exact ⟨y, hy, M.adj_sub hy, ((hverts y).mp hy.snd_mem).1, ((hverts y).mp hy.snd_mem).2⟩
  obtain ⟨y0, h0F, h0Fadj, h0Fn1, h0Fn2⟩ := hpartner (0, false) (by decide) (by decide)
  have hy0_cases : y0 = (0, true) ∨ y0 = (1, false) :=
    (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (0, false) y →
      y ≠ (4, false) → y ≠ (4, true) → y = (0, true) ∨ y = (1, false)) y0 h0Fadj h0Fn1 h0Fn2
  rcases hy0_cases with rfl | rfl
  · left
    obtain ⟨y1, h1F, h1Fadj, h1Fn1, h1Fn2⟩ := hpartner (1, false) (by decide) (by decide)
    have hy1_cases : y1 = (1, true) ∨ y1 = (2, false) := by
      have hne0F : y1 ≠ (0, false) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h1F.symm h0F) (by decide)
      exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (1, false) y →
        y ≠ (4, false) → y ≠ (4, true) → y ≠ (0, false) →
        y = (1, true) ∨ y = (2, false)) y1 h1Fadj h1Fn1 h1Fn2 hne0F
    rcases hy1_cases with rfl | rfl
    · obtain ⟨y2, h2F, h2Fadj, h2Fn1, h2Fn2⟩ := hpartner (2, false) (by decide) (by decide)
      have hy2_cases : y2 = (2, true) ∨ y2 = (3, false) := by
        have hne1F : y2 ≠ (1, false) := fun h ↦ by
          subst h
          exact absurd (hM.eq_of_adj_left h2F.symm h1F) (by decide)
        exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (2, false) y →
          y ≠ (4, false) → y ≠ (4, true) → y ≠ (1, false) →
          y = (2, true) ∨ y = (3, false)) y2 h2Fadj h2Fn1 h2Fn2 hne1F
      rcases hy2_cases with rfl | rfl
      · obtain ⟨y3, h3F, h3Fadj, h3Fn1, h3Fn2⟩ := hpartner (3, false) (by decide) (by decide)
        have hy3_eq : y3 = (3, true) := by
          have hne2F : y3 ≠ (2, false) := fun h ↦ by
            subst h
            exact absurd (hM.eq_of_adj_left h3F.symm h2F) (by decide)
          exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (3, false) y →
            y ≠ (4, false) → y ≠ (4, true) → y ≠ (2, false) →
            y = (3, true)) y3 h3Fadj h3Fn1 h3Fn2 hne2F
        subst hy3_eq
        exact ⟨h0F, h1F, h2F, h3F⟩
      · exfalso
        obtain ⟨y2T, h2T, h2Tadj, _, h2Tn2⟩ := hpartner (2, true) (by decide) (by decide)
        have hne0T : y2T ≠ (0, true) := fun h ↦ by
          subst h
          exact absurd (hM.eq_of_adj_left h2T.symm h0F.symm) (by decide)
        have hne2F : y2T ≠ (2, false) := fun h ↦ by
          subst h
          exact absurd (hM.eq_of_adj_left h2T.symm h2F) (by decide)
        exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (2, true) y →
          y ≠ (0, true) → y ≠ (2, false) → y ≠ (4, true) → False) y2T h2Tadj hne0T hne2F h2Tn2
    · exfalso
      obtain ⟨y3, h3F, h3Fadj, h3Fn1, h3Fn2⟩ := hpartner (3, false) (by decide) (by decide)
      have hy3_eq : y3 = (3, true) := by
        have hne2F : y3 ≠ (2, false) := fun h ↦ by
          subst h
          exact absurd (hM.eq_of_adj_left h3F.symm h1F.symm) (by decide)
        exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (3, false) y →
          y ≠ (4, false) → y ≠ (4, true) → y ≠ (2, false) →
          y = (3, true)) y3 h3Fadj h3Fn1 h3Fn2 hne2F
      subst hy3_eq
      obtain ⟨y1T, h1T, h1Tadj, _, h1Tn2⟩ := hpartner (1, true) (by decide) (by decide)
      have hne1F : y1T ≠ (1, false) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h1T.symm h1F) (by decide)
      have hne3T : y1T ≠ (3, true) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h1T.symm h3F.symm) (by decide)
      exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (1, true) y →
        y ≠ (1, false) → y ≠ (3, true) → y ≠ (4, true) → False) y1T h1Tadj hne1F hne3T h1Tn2
  · right
    obtain ⟨y1T, h1T, h1Tadj, h1Tn1, h1Tn2⟩ := hpartner (1, true) (by decide) (by decide)
    have hy1T_eq : y1T = (3, true) := by
      have hne1F : y1T ≠ (1, false) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h1T.symm h0F.symm) (by decide)
      exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (1, true) y →
        y ≠ (1, false) → y ≠ (4, false) → y ≠ (4, true) →
        y = (3, true)) y1T h1Tadj hne1F h1Tn1 h1Tn2
    subst hy1T_eq
    obtain ⟨y0T, h0T, h0Tadj, _, _⟩ := hpartner (0, true) (by decide) (by decide)
    have hy0T_eq : y0T = (2, true) := by
      have hne0F : y0T ≠ (0, false) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h0T.symm h0F) (by decide)
      have hne3T : y0T ≠ (3, true) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h0T.symm h1T.symm) (by decide)
      exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (0, true) y →
        y ≠ (0, false) → y ≠ (3, true) → y = (2, true)) y0T h0Tadj hne0F hne3T
    subst hy0T_eq
    obtain ⟨y2F, h2F, h2Fadj, _, _⟩ := hpartner (2, false) (by decide) (by decide)
    have hy2F_eq : y2F = (3, false) := by
      have hne1F : y2F ≠ (1, false) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h2F.symm h0F.symm) (by decide)
      have hne2T : y2F ≠ (2, true) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h2F.symm h0T.symm) (by decide)
      exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (2, false) y →
        y ≠ (1, false) → y ≠ (2, true) → y = (3, false)) y2F h2Fadj hne1F hne2T
    subst hy2F_eq
    exact ⟨h0F, h2F, h0T, h1T⟩

private lemma pet_nonadj_case2_pm {M : petersenGraph.Subgraph} (hM : M.IsMatching)
    (hverts : ∀ x : Fin 5 × Bool, x ∈ M.verts ↔ x ≠ (3, true) ∧ x ≠ (4, true)) :
    (M.Adj (0, false) (0, true) ∧ M.Adj (1, false) (1, true) ∧
      M.Adj (2, false) (2, true) ∧ M.Adj (3, false) (4, false)) ∨
    (M.Adj (1, false) (1, true) ∧ M.Adj (2, false) (3, false) ∧
      M.Adj (4, false) (0, false) ∧ M.Adj (0, true) (2, true)) := by
  have hpartner : ∀ x : Fin 5 × Bool, x ≠ (3, true) → x ≠ (4, true) →
      ∃ y : Fin 5 × Bool, M.Adj x y ∧ petersenGraph.Adj x y ∧ y ≠ (3, true) ∧ y ≠ (4, true) := by
    intro x h1 h2
    obtain ⟨y, hy⟩ := exists_adj_of_isMatching hM ((hverts x).mpr ⟨h1, h2⟩)
    exact ⟨y, hy, M.adj_sub hy, ((hverts y).mp hy.snd_mem).1, ((hverts y).mp hy.snd_mem).2⟩
  obtain ⟨y1T, h1T, h1Tadj, h1Tn1, h1Tn2⟩ := hpartner (1, true) (by decide) (by decide)
  have hy1T_eq : y1T = (1, false) :=
    (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (1, true) y →
      y ≠ (3, true) → y ≠ (4, true) → y = (1, false)) y1T h1Tadj h1Tn1 h1Tn2
  subst hy1T_eq
  obtain ⟨y0T, h0T, h0Tadj, h0Tn1, h0Tn2⟩ := hpartner (0, true) (by decide) (by decide)
  have hy0T_cases : y0T = (0, false) ∨ y0T = (2, true) :=
    (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (0, true) y →
      y ≠ (3, true) → y ≠ (4, true) → y = (0, false) ∨ y = (2, true)) y0T h0Tadj h0Tn1 h0Tn2
  rcases hy0T_cases with rfl | rfl
  · left
    obtain ⟨y2T, h2T, h2Tadj, h2Tn1, h2Tn2⟩ := hpartner (2, true) (by decide) (by decide)
    have hy2T_eq : y2T = (2, false) := by
      have hne0T : y2T ≠ (0, true) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h2T.symm h0T) (by decide)
      exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (2, true) y →
        y ≠ (0, true) → y ≠ (3, true) → y ≠ (4, true) →
        y = (2, false)) y2T h2Tadj hne0T h2Tn1 h2Tn2
    subst hy2T_eq
    obtain ⟨y3F, h3F, h3Fadj, h3Fn1, h3Fn2⟩ := hpartner (3, false) (by decide) (by decide)
    have hy3F_eq : y3F = (4, false) := by
      have hne2F : y3F ≠ (2, false) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h3F.symm h2T.symm) (by decide)
      exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (3, false) y →
        y ≠ (2, false) → y ≠ (3, true) → y ≠ (4, true) →
        y = (4, false)) y3F h3Fadj hne2F h3Fn1 h3Fn2
    subst hy3F_eq
    exact ⟨h0T.symm, h1T.symm, h2T.symm, h3F⟩
  · right
    obtain ⟨y2F, h2F, h2Fadj, _, _⟩ := hpartner (2, false) (by decide) (by decide)
    have hy2F_eq : y2F = (3, false) := by
      have hne1F : y2F ≠ (1, false) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h2F.symm h1T.symm) (by decide)
      have hne2T : y2F ≠ (2, true) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h2F.symm h0T.symm) (by decide)
      exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (2, false) y →
        y ≠ (1, false) → y ≠ (2, true) → y = (3, false)) y2F h2Fadj hne1F hne2T
    subst hy2F_eq
    obtain ⟨y4F, h4F, h4Fadj, h4Fn1, h4Fn2⟩ := hpartner (4, false) (by decide) (by decide)
    have hy4F_eq : y4F = (0, false) := by
      have hne3F : y4F ≠ (3, false) := fun h ↦ by
        subst h
        exact absurd (hM.eq_of_adj_left h4F.symm h2F.symm) (by decide)
      exact (by decide : ∀ y : Fin 5 × Bool, petersenGraph.Adj (4, false) y →
        y ≠ (3, false) → y ≠ (3, true) → y ≠ (4, true) →
        y = (0, false)) y4F h4Fadj hne3F h4Fn1 h4Fn2
    subst hy4F_eq
    exact ⟨h1T.symm, h2F, h4F, h0T⟩

private lemma exists_perm_orbit_of_matching_ge_four {p : (Fin 5 × Bool) → ℝ}
    {M : (priceSubgraph petersenGraph p).Subgraph} (hM : M.IsMatching)
    (hcard : 4 ≤ M.edgeSet.ncard) :
    ∃ σ : Equiv.Perm (Fin 5),
      let q : (Fin 5 × Bool) → ℝ := p ∘ (petAut σ).symm
      ((∀ e ∈ ([0, 1, 2, 3] : List (Fin 15)),
        (priceSubgraph petersenGraph q).Adj (petEdge e).1 (petEdge e).2) ∨
       (∀ e ∈ ([0, 1, 2, 8] : List (Fin 15)),
        (priceSubgraph petersenGraph q).Adj (petEdge e).1 (petEdge e).2)) := by
  classical
  -- First trim M down to a matching M4 of exact size 4 in `priceSubgraph petersenGraph p`.
  have hexM4 : ∃ M4 : (priceSubgraph petersenGraph p).Subgraph,
      M4.IsMatching ∧ M4.edgeSet.ncard = 4 := by
    have hle5 : M.edgeSet.ncard ≤ 5 := by
      have h2 := two_mul_ncard_edgeSet_le_card hM
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
      omega
    by_cases h4 : M.edgeSet.ncard = 4
    · exact ⟨M, hM, h4⟩
    · have h5 : M.edgeSet.ncard = 5 := by omega
      have hne : M.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨e₀, he₀⟩ := hne
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hab : M.Adj a b := he₀
        have hab_ne : a ≠ b := (M.adj_sub hab).ne
        let M4 : (priceSubgraph petersenGraph p).Subgraph :=
          { verts := M.verts \ {a, b}
            Adj := fun x y ↦ M.Adj x y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b
            adj_sub := fun h ↦ M.adj_sub h.1
            edge_vert := fun h ↦ ⟨h.1.fst_mem, fun hx ↦ by
              rcases hx with rfl | rfl
              · exact h.2.1 rfl
              · exact h.2.2.1 rfl⟩
            symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩ }
        have hM4 : M4.IsMatching := by
          intro x ⟨hxM, hxab⟩
          have hxa : x ≠ a := fun h ↦ hxab (Or.inl h)
          have hxb : x ≠ b := fun h ↦ hxab (Or.inr h)
          obtain ⟨y, hy, huniq⟩ := hM hxM
          have hya : y ≠ a := fun h ↦ by
            subst h
            exact hxb (hM.eq_of_adj_left hy.symm hab)
          have hyb : y ≠ b := fun h ↦ by
            subst h
            exact hxa (hM.eq_of_adj_left hy.symm hab.symm)
          exact ⟨y, ⟨hy, hxa, hxb, hya, hyb⟩, fun z hz ↦ huniq z hz.1⟩
        have hV4 : M4.verts.ncard = 8 := by
          have hV10 : M.verts.ncard = 10 := by
            rw [← two_mul_ncard_edgeSet_eq_ncard_verts hM, h5]
          have hsub : ({a, b} : Set (Fin 5 × Bool)) ⊆ M.verts := by
            intro x hx
            rcases hx with rfl | rfl
            · exact hab.fst_mem
            · exact hab.snd_mem
          have hpair : ({a, b} : Set (Fin 5 × Bool)).ncard = 2 := by
            rw [Set.ncard_pair hab_ne]
          have hdiff := Set.ncard_sdiff hsub (Set.toFinite _)
          change (M.verts \ {a, b}).ncard = 8
          omega
        have hcard4 : M4.edgeSet.ncard = 4 := by
          have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM4
          omega
        exact ⟨M4, hM4, hcard4⟩
  obtain ⟨M4, hM4, hM4card⟩ := hexM4
  have hV8 : M4.verts.ncard = 8 := by
    rw [← two_mul_ncard_edgeSet_eq_ncard_verts hM4, hM4card]
  have hcompl2 : M4.vertsᶜ.ncard = 2 := by
    have hadd := Set.ncard_add_ncard_compl M4.verts
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hadd
    omega
  obtain ⟨u, v, huv_ne, hcomplEq⟩ := Set.ncard_eq_two.mp hcompl2
  have hverts4 : ∀ x : Fin 5 × Bool, x ∈ M4.verts ↔ x ≠ u ∧ x ≠ v := by
    intro x
    have hx : x ∈ M4.vertsᶜ ↔ x = u ∨ x = v := by
      rw [hcomplEq]
      simp [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Set.mem_compl_iff] at hx
    tauto
  -- Map M4 along petAut σ into one of the two canonical 8-vertex subgraphs
  have hmapM : ∀ (σ : Equiv.Perm (Fin 5)),
      let M' := (M4.map (Hom.ofLE (priceSubgraph_le petersenGraph p))).map (petAut σ).toHom
      M'.IsMatching ∧
        (∀ x y, M'.Adj x y → (priceSubgraph petersenGraph (p ∘ (petAut σ).symm)).Adj x y) ∧
        (∀ x, x ∈ M'.verts ↔ x ≠ petAut σ u ∧ x ≠ petAut σ v) := by
    intro σ
    dsimp only
    have h1 : (M4.map (Hom.ofLE (priceSubgraph_le petersenGraph p))).IsMatching :=
      hM4.map_ofLE (priceSubgraph_le petersenGraph p)
    refine ⟨(Subgraph.Iso.isMatching_map (petAut σ)).mpr h1, ?_, ?_⟩
    · intro x y hxy
      rcases hxy with ⟨a, b, ⟨a', b', hab', rfl, rfl⟩, rfl, rfl⟩
      have hadj : (priceSubgraph petersenGraph p).Adj a' b' := M4.adj_sub hab'
      have hpa := priceSubgraph_adj.mp hadj
      rw [priceSubgraph_adj]
      refine ⟨(petAut σ).map_rel_iff.mpr hpa.1, ?_⟩
      simp [Function.comp_apply, hpa.2]
    · intro x
      simp only [Subgraph.map_verts, Set.mem_image, Hom.ofLE_apply]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        have hbn := (hverts4 b).mp hb
        exact ⟨fun h ↦ hbn.1 ((petAut σ).injective h), fun h ↦ hbn.2 ((petAut σ).injective h)⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨(petAut σ).symm x, ⟨(petAut σ).symm x, (hverts4 _).mpr ⟨?_, ?_⟩, rfl⟩,
          (petAut σ).apply_symm_apply x⟩
        · intro h; exact hx1 (by rw [← h, (petAut σ).apply_symm_apply])
        · intro h; exact hx2 (by rw [← h, (petAut σ).apply_symm_apply])
  by_cases hadj : petersenGraph.Adj u v
  · obtain ⟨σ, hσu, hσv⟩ := pet_adj_pair_to_canon u v hadj
    obtain ⟨hM', hM'sub, hM'verts⟩ := hmapM σ
    rw [hσu, hσv] at hM'verts
    rcases pet_adj_case1_pm hM' hM'verts with ⟨h0, h1, h2, h3⟩ | ⟨h5, h7, h10, h11⟩
    · refine ⟨σ, Or.inl ?_⟩
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hM'sub _ _ h0
      · exact hM'sub _ _ h1
      · exact hM'sub _ _ h2
      · exact hM'sub _ _ h3
    · -- Apply tau1 = Equiv.swap 3 4 on top of σ!
      let τ : Equiv.Perm (Fin 5) := Equiv.swap 3 4
      refine ⟨σ.trans τ, Or.inl ?_⟩
      have hpull : ∀ a b : Fin 5 × Bool,
          (priceSubgraph petersenGraph (p ∘ (petAut σ).symm)).Adj a b →
          (priceSubgraph petersenGraph (p ∘ (petAut (σ.trans τ)).symm)).Adj
            (petAut τ a) (petAut τ b) := by
        intro a b hab
        have hpa := priceSubgraph_adj.mp hab
        rw [priceSubgraph_adj]
        refine ⟨(petAut τ).map_rel_iff.mpr hpa.1, ?_⟩
        have hcomp : ∀ x : Fin 5 × Bool,
            (petAut (σ.trans τ)).symm (petAut τ x) = (petAut σ).symm x := by
          intro x
          apply (petAut (σ.trans τ)).injective
          rw [(petAut (σ.trans τ)).apply_symm_apply]
          have hact : ∀ y : Fin 5 × Bool,
              petAut (σ.trans τ) y = petAut τ (petAut σ y) := by
            intro y
            change petOfPair (τ (σ (petPair y).1)) (τ (σ (petPair y).2)) =
              petOfPair (τ (petPair (petOfPair (σ (petPair y).1) (σ (petPair y).2))).1)
                (τ (petPair (petOfPair (σ (petPair y).1) (σ (petPair y).2))).2)
            have hne : σ (petPair y).1 ≠ σ (petPair y).2 :=
              fun h ↦ petPair_ne y (σ.injective h)
            rcases petPair_petOfPair _ _ hne with h | h
            · rw [h]
            · rw [h, petOfPair_comm]
          rw [hact, (petAut σ).apply_symm_apply]
        simpa [Function.comp_apply, hcomp] using hpa.2
      have hp5 := hpull _ _ (hM'sub _ _ h5)
      have hp7 := hpull _ _ (hM'sub _ _ h7)
      have hp10 := hpull _ _ (hM'sub _ _ h10)
      have hp11 := hpull _ _ (hM'sub _ _ h11)
      have hv0 : petAut τ (0, false) = (0, false) := by decide
      have hv1 : petAut τ (1, false) = (0, true) := by decide
      have hv2 : petAut τ (2, false) = (3, true) := by decide
      have hv3 : petAut τ (3, false) = (3, false) := by decide
      have hv4 : petAut τ (0, true) = (1, false) := by decide
      have hv5 : petAut τ (2, true) = (1, true) := by decide
      have hv6 : petAut τ (1, true) = (2, true) := by decide
      have hv7 : petAut τ (3, true) = (2, false) := by decide
      rw [hv0, hv1] at hp5
      rw [hv2, hv3] at hp7
      rw [hv4, hv5] at hp10
      rw [hv6, hv7] at hp11
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hp5
      · exact hp10
      · exact hp11.symm
      · exact hp7.symm
  · obtain ⟨σ, hσu, hσv⟩ := pet_nonadj_pair_to_canon u v huv_ne hadj
    obtain ⟨hM', hM'sub, hM'verts⟩ := hmapM σ
    rw [hσu, hσv] at hM'verts
    rcases pet_nonadj_case2_pm hM' hM'verts with ⟨h0, h1, h2, h8⟩ | ⟨h1, h7, h9, h10⟩
    · refine ⟨σ, Or.inr ?_⟩
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hM'sub _ _ h0
      · exact hM'sub _ _ h1
      · exact hM'sub _ _ h2
      · exact hM'sub _ _ h8
    · -- Apply tau2 = Equiv.swap 2 3 on top of σ!
      let τ : Equiv.Perm (Fin 5) := Equiv.swap 2 3
      refine ⟨σ.trans τ, Or.inr ?_⟩
      have hpull : ∀ a b : Fin 5 × Bool,
          (priceSubgraph petersenGraph (p ∘ (petAut σ).symm)).Adj a b →
          (priceSubgraph petersenGraph (p ∘ (petAut (σ.trans τ)).symm)).Adj
            (petAut τ a) (petAut τ b) := by
        intro a b hab
        have hpa := priceSubgraph_adj.mp hab
        rw [priceSubgraph_adj]
        refine ⟨(petAut τ).map_rel_iff.mpr hpa.1, ?_⟩
        have hcomp : ∀ x : Fin 5 × Bool,
            (petAut (σ.trans τ)).symm (petAut τ x) = (petAut σ).symm x := by
          intro x
          apply (petAut (σ.trans τ)).injective
          rw [(petAut (σ.trans τ)).apply_symm_apply]
          have hact : ∀ y : Fin 5 × Bool,
              petAut (σ.trans τ) y = petAut τ (petAut σ y) := by
            intro y
            change petOfPair (τ (σ (petPair y).1)) (τ (σ (petPair y).2)) =
              petOfPair (τ (petPair (petOfPair (σ (petPair y).1) (σ (petPair y).2))).1)
                (τ (petPair (petOfPair (σ (petPair y).1) (σ (petPair y).2))).2)
            have hne : σ (petPair y).1 ≠ σ (petPair y).2 :=
              fun h ↦ petPair_ne y (σ.injective h)
            rcases petPair_petOfPair _ _ hne with h | h
            · rw [h]
            · rw [h, petOfPair_comm]
          rw [hact, (petAut σ).apply_symm_apply]
        simpa [Function.comp_apply, hcomp] using hpa.2
      have hp1 := hpull _ _ (hM'sub _ _ h1)
      have hp7 := hpull _ _ (hM'sub _ _ h7)
      have hp9 := hpull _ _ (hM'sub _ _ h9)
      have hp10 := hpull _ _ (hM'sub _ _ h10)
      have hv0 : petAut τ (1, false) = (1, false) := by decide
      have hv1 : petAut τ (1, true) = (1, true) := by decide
      have hv2 : petAut τ (2, false) = (2, false) := by decide
      have hv3 : petAut τ (3, false) = (2, true) := by decide
      have hv4 : petAut τ (4, false) = (0, true) := by decide
      have hv5 : petAut τ (0, false) = (0, false) := by decide
      have hv6 : petAut τ (0, true) = (4, false) := by decide
      have hv7 : petAut τ (2, true) = (3, false) := by decide
      rw [hv0, hv1] at hp1
      rw [hv2, hv3] at hp7
      rw [hv4, hv5] at hp9
      rw [hv6, hv7] at hp10
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hp9.symm
      · exact hp1
      · exact hp7
      · exact hp10.symm

end PetersenSymmetry

/-! ### 3. Certified Even-Cycle & Size-3 Matching Refutation of Minmax Size ≥ 4 -/

section PetersenRefutation

private def petEdgeDisj (e₁ e₂ : Fin 15) : Bool :=
  let (a, b) := petEdge e₁
  let (c, d) := petEdge e₂
  a != c && a != d && b != c && b != d

private lemma petEdgeDisj_eq_true_iff (e₁ e₂ : Fin 15) :
    petEdgeDisj e₁ e₂ = true ↔
      (petEdge e₁).1 ≠ (petEdge e₂).1 ∧ (petEdge e₁).1 ≠ (petEdge e₂).2 ∧
      (petEdge e₁).2 ≠ (petEdge e₂).1 ∧ (petEdge e₁).2 ≠ (petEdge e₂).2 := by
  simp only [petEdgeDisj, Bool.and_eq_true, bne_iff_ne]
  tauto

private inductive PetTree : Type
  | m3 (k : Fin 22)
  | cyc (k : Fin 18)
  | br (e : Fin 15) (tIn tOut : PetTree)

private def petM3 (k : Fin 22) : Fin 15 × Fin 15 × Fin 15 :=
  match k.val with
  | 0 => (3, 5, 12)
  | 1 => (4, 6, 13)
  | 2 => (1, 8, 10)
  | 3 => (0, 7, 14)
  | 4 => (1, 7, 9)
  | 5 => (4, 5, 7)
  | 6 => (2, 9, 11)
  | 7 => (3, 6, 9)
  | 8 => (2, 5, 8)
  | 9 => (0, 6, 8)
  | 10 => (4, 10, 11)
  | 11 => (3, 10, 14)
  | 12 => (1, 12, 13)
  | 13 => (0, 11, 12)
  | 14 => (2, 13, 14)
  | 15 => (0, 2, 11)
  | 16 => (2, 3, 5)
  | 17 => (0, 1, 7)
  | 18 => (1, 3, 10)
  | 19 => (1, 2, 9)
  | 20 => (5, 8, 12)
  | _ => (0, 4, 6)

private def petCyc (k : Fin 18) : List (Fin 5 × Bool) :=
  match k.val with
  | 0 => [(2, true), (4, true), (4, false), (3, false), (3, true), (0, true)]
  | 1 => [(0, true), (3, true), (1, true), (4, true), (4, false), (0, false)]
  | 2 => [(1, true), (3, true), (3, false), (2, false), (2, true), (4, true)]
  | 3 =>
      [(0, true), (3, true), (3, false), (2, false), (2, true), (4, true), (4, false), (0, false)]
  | 4 => [(0, true), (2, true), (2, false), (1, false), (1, true), (3, true)]
  | 5 =>
      [(1, true), (3, true), (3, false), (4, false), (4, true), (2, true), (2, false), (1, false)]
  | 6 => [(1, false), (2, false), (2, true), (4, true), (4, false), (0, false)]
  | 7 => [(0, true), (2, true), (4, true), (1, true), (1, false), (0, false)]
  | 8 =>
      [(0, true), (3, true), (3, false), (4, false), (4, true), (1, true), (1, false), (0, false)]
  | 9 => [(0, true), (3, true), (3, false), (2, false), (1, false), (0, false)]
  | 10 => [(1, true), (4, true), (4, false), (3, false), (2, false), (1, false)]
  | 11 => [(0, false), (1, false), (1, true), (3, true), (3, false), (4, false)]
  | 12 =>
      [(0, true), (2, true), (2, false), (1, false), (1, true), (4, true), (4, false), (0, false)]
  | 13 => [(0, true), (2, true), (2, false), (3, false), (4, false), (0, false)]
  | 14 =>
      [(0, true), (2, true), (2, false), (3, false), (3, true), (1, true), (1, false), (0, false)]
  | 15 => [(0, true), (2, true), (4, true), (4, false), (3, false), (3, true)]
  | 16 =>
      [(0, true), (2, true), (4, true), (1, true), (3, true), (3, false), (4, false), (0, false)]
  | _ =>
      [(0, true), (2, true), (2, false), (3, false), (4, false), (4, true), (1, true), (3, true)]

private def petCycFalsified (pos neg : List (Fin 15)) (vs : List (Fin 5 × Bool)) : Bool :=
  let n := vs.length
  (2 ≤ n) && (n % 2 == 0) &&
    (List.finRange n).all fun i ↦
      let u := vs[i.val]!
      let v := vs[(i.val + 1) % n]!
      match petEdgeOf u v with
      | none => false
      | some e => if i.val % 2 == 0 then neg.contains e else pos.contains e

private def petM3Falsified (pos neg : List (Fin 15)) (k : Fin 22) : Bool :=
  let (e₁, e₂, e₃) := petM3 k
  pos.contains e₁ && pos.contains e₂ && pos.contains e₃ &&
    (List.finRange 15).all fun e ↦
      !(petEdgeDisj e e₁ && petEdgeDisj e e₂ && petEdgeDisj e e₃) || neg.contains e

private def PetTree.check (pos neg : List (Fin 15)) : PetTree → Bool
  | .m3 k => petM3Falsified pos neg k
  | .cyc k => petCycFalsified pos neg (petCyc k)
  | .br e tIn tOut => tIn.check (e :: pos) neg && tOut.check pos (e :: neg)

private def petTree1 : PetTree :=
  .br 4 (.br 5 (.br 12 (.m3 0) (.br 6 (.br 13 (.m3 1) (.br 10 (.br 8 (.m3 2) (.cyc 0)) (.br 7
    (.br 14 (.m3 3) (.br 9 (.m3 4) (.br 11 (.cyc 1) (.m3 5)))) (.br 9 (.br 11 (.m3 6) (.br 14
    (.cyc 2) (.m3 7))) (.cyc 3))))) (.br 9 (.br 11 (.m3 6) (.br 8 (.br 10 (.m3 2) (.br 13 (.cyc
    4) (.br 7 (.m3 4) (.br 14 (.cyc 2) (.m3 8))))) (.cyc 5))) (.cyc 6)))) (.br 6 (.br 13 (.m3 1)
    (.br 7 (.br 14 (.m3 3) (.br 8 (.br 10 (.m3 2) (.br 12 (.cyc 7) (.br 11 (.br 9 (.m3 4) (.cyc
    1)) (.m3 9)))) (.cyc 8))) (.cyc 9))) (.br 10 (.br 8 (.m3 2) (.br 7 (.br 14 (.m3 3) (.cyc
    10)) (.br 11 (.m3 10) (.br 9 (.cyc 11) (.br 14 (.m3 11) (.br 13 (.br 12 (.m3 12) (.cyc 5))
    (.cyc 8))))))) (.br 7 (.br 14 (.m3 3) (.br 9 (.br 11 (.m3 6) (.br 12 (.cyc 7) (.br 13 (.cyc
    4) (.m3 4)))) (.cyc 12))) (.br 11 (.br 9 (.m3 6) (.br 14 (.br 8 (.cyc 13) (.br 12 (.m3 13)
    (.br 13 (.m3 14) (.cyc 3)))) (.cyc 12))) (.cyc 14)))))) (.br 5 (.br 14 (.br 7 (.m3 3) (.br
    12 (.m3 0) (.br 11 (.br 8 (.br 10 (.m3 2) (.br 9 (.m3 6) (.cyc 13))) (.m3 15)) (.cyc 2))))
    (.m3 16)) (.br 9 (.br 11 (.m3 6) (.br 8 (.br 10 (.m3 2) (.br 7 (.br 12 (.br 14 (.m3 3) (.cyc
    7)) (.m3 17)) (.cyc 14))) (.cyc 11))) (.br 10 (.m3 18) (.br 7 (.br 12 (.br 14 (.m3 3) (.cyc
    7)) (.m3 17)) (.br 11 (.br 8 (.cyc 13) (.m3 15)) (.cyc 14))))))

private def petTree2 : PetTree :=
  .br 10 (.m3 2) (.br 12 (.br 13 (.br 3 (.br 5 (.m3 0) (.br 14 (.br 7 (.m3 3) (.br 11 (.br 9
    (.m3 6) (.cyc 13)) (.cyc 14))) (.cyc 7))) (.br 4 (.br 6 (.m3 1) (.br 11 (.br 9 (.m3 6) (.br
    14 (.br 7 (.m3 3) (.cyc 13)) (.cyc 12))) (.cyc 4))) (.cyc 15))) (.br 5 (.br 3 (.m3 0) (.br 9
    (.m3 19) (.br 11 (.br 7 (.br 14 (.m3 3) (.cyc 16)) (.cyc 13)) (.m3 20)))) (.br 14 (.br 7
    (.m3 3) (.br 9 (.br 3 (.br 11 (.m3 6) (.cyc 14)) (.m3 19)) (.cyc 13))) (.cyc 7)))) (.br 7
    (.br 4 (.br 14 (.m3 3) (.br 6 (.br 11 (.br 9 (.m3 6) (.br 13 (.m3 1) (.cyc 1))) (.m3 9))
    (.br 9 (.br 13 (.br 11 (.m3 6) (.cyc 4)) (.m3 4)) (.cyc 12)))) (.m3 17)) (.br 9 (.br 11 (.m3
    6) (.br 3 (.br 5 (.br 14 (.cyc 2) (.br 6 (.m3 9) (.br 4 (.br 13 (.cyc 4) (.m3 8)) (.m3
    16)))) (.cyc 14)) (.br 13 (.br 6 (.br 4 (.m3 21) (.br 14 (.cyc 17) (.m3 9))) (.cyc 4)) (.m3
    19)))) (.cyc 13))))

private lemma petM3_disj (k : Fin 22) :
    let (e₁, e₂, e₃) := petM3 k
    petEdgeDisj e₁ e₂ = true ∧ petEdgeDisj e₁ e₃ = true ∧ petEdgeDisj e₂ e₃ = true := by
  revert k; decide

private lemma petTree1_valid : petTree1.check [0, 1, 2, 3] [] = true := by decide

private lemma petTree2_valid : petTree2.check [0, 1, 2, 8] [] = true := by decide

private lemma minmaxMatchingSize_le_three_of_triple {V : Type*} [Finite V] {G : SimpleGraph V}
    {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (hadj1 : G.Adj a₁ b₁) (hadj2 : G.Adj a₂ b₂) (hadj3 : G.Adj a₃ b₃)
    (hd12 : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂)
    (hd13 : a₁ ≠ a₃ ∧ a₁ ≠ b₃ ∧ b₁ ≠ a₃ ∧ b₁ ≠ b₃)
    (hd23 : a₂ ≠ a₃ ∧ a₂ ≠ b₃ ∧ b₂ ≠ a₃ ∧ b₂ ≠ b₃)
    (hcov : ∀ u v : V, G.Adj u v →
      u ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Set V) ∨ v ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Set V)) :
    minmaxMatchingSize G ≤ 3 := by
  classical
  have hne1 : a₁ ≠ b₁ := hadj1.ne
  have hne2 : a₂ ≠ b₂ := hadj2.ne
  have hne3 : a₃ ≠ b₃ := hadj3.ne
  let V6 : Set V := {a₁, b₁, a₂, b₂, a₃, b₃}
  let M : G.Subgraph :=
    { verts := V6
      Adj := fun x y ↦
        (x = a₁ ∧ y = b₁) ∨ (x = b₁ ∧ y = a₁) ∨
        (x = a₂ ∧ y = b₂) ∨ (x = b₂ ∧ y = a₂) ∨
        (x = a₃ ∧ y = b₃) ∨ (x = b₃ ∧ y = a₃)
      adj_sub := fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj1
        · exact hadj1.symm
        · exact hadj2
        · exact hadj2.symm
        · exact hadj3
        · exact hadj3.symm
      edge_vert := fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V6]
      symm.symm := fun _ _ h ↦ by tauto }
  have hM : M.IsMatching := by
    intro x hx
    simp only [M, V6, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨b₁, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
      rcases hy with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rfl
      · exact (hne1 h).elim
      · exact (hd12.1 h).elim
      · exact (hd12.2.1 h).elim
      · exact (hd13.1 h).elim
      · exact (hd13.2.1 h).elim
    · refine ⟨a₁, Or.inr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
      rcases hy with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact (hne1 h.symm).elim
      · rfl
      · exact (hd12.2.2.1 h).elim
      · exact (hd12.2.2.2 h).elim
      · exact (hd13.2.2.1 h).elim
      · exact (hd13.2.2.2 h).elim
    · refine ⟨b₂, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun y hy ↦ ?_⟩
      rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact (hd12.1 h.symm).elim
      · exact (hd12.2.2.1 h.symm).elim
      · rfl
      · exact (hne2 h).elim
      · exact (hd23.1 h).elim
      · exact (hd23.2.1 h).elim
    · refine ⟨a₂, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), fun y hy ↦ ?_⟩
      rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact (hd12.2.1 h.symm).elim
      · exact (hd12.2.2.2 h.symm).elim
      · exact (hne2 h.symm).elim
      · rfl
      · exact (hd23.2.2.1 h).elim
      · exact (hd23.2.2.2 h).elim
    · refine ⟨b₃, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), fun y hy ↦ ?_⟩
      rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
      · exact (hd13.1 h.symm).elim
      · exact (hd13.2.2.1 h.symm).elim
      · exact (hd23.1 h.symm).elim
      · exact (hd23.2.2.1 h.symm).elim
      · rfl
      · exact (hne3 h).elim
    · refine ⟨a₃, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), fun y hy ↦ ?_⟩
      rcases hy with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
      · exact (hd13.2.1 h.symm).elim
      · exact (hd13.2.2.2 h.symm).elim
      · exact (hd23.2.1 h.symm).elim
      · exact (hd23.2.2.2 h.symm).elim
      · exact (hne3 h.symm).elim
      · rfl
  have hMax : IsMaximalMatching M := isMaximalMatching_iff.mpr ⟨hM, fun _ _ huv ↦ hcov _ _ huv⟩
  have hcard : M.edgeSet.ncard = 3 := by
    have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
    have hv : M.verts.ncard = 6 := by
      let F : Finset V := {a₁, b₁, a₂, b₂, a₃, b₃}
      have hF : F.card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hd12.1, hd12.2.1, hd13.1, hd13.2.1]),
          Finset.card_insert_of_notMem (by simp [hd12.2.2.1, hd12.2.2.2, hd13.2.2.1, hd13.2.2.2]),
          Finset.card_insert_of_notMem (by simp [hne2, hd23.1, hd23.2.1]),
          Finset.card_insert_of_notMem (by simp [hd23.2.2.1, hd23.2.2.2]),
          Finset.card_insert_of_notMem (by simp [hne3]),
          Finset.card_singleton]
      have hcoe : (F : Set V) = M.verts := by simp [F, M, V6]
      rw [← hcoe, Set.ncard_coe_finset, hF]
    omega
  exact hcard ▸ minmaxMatchingSize_le_ncard_edgeSet hMax

private lemma petM3Falsified_sound {p : (Fin 5 × Bool) → ℝ}
    (hmin4 : 4 ≤ minmaxMatchingSize (priceSubgraph petersenGraph p))
    {pos neg : List (Fin 15)}
    (hpos : ∀ e ∈ pos, (priceSubgraph petersenGraph p).Adj (petEdge e).1 (petEdge e).2)
    (hneg : ∀ e ∈ neg, ¬ (priceSubgraph petersenGraph p).Adj (petEdge e).1 (petEdge e).2)
    {k : Fin 22} (hchk : petM3Falsified pos neg k = true) : False := by
  rcases hdisj : petM3 k with ⟨e₁, e₂, e₃⟩
  have hD := petM3_disj k
  rw [hdisj] at hD
  dsimp only [petM3Falsified] at hchk
  rw [hdisj] at hchk
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true', forall_const] at hchk
  rcases hchk with ⟨⟨⟨he1, he2⟩, he3⟩, hext⟩
  have hd12 := (petEdgeDisj_eq_true_iff e₁ e₂).mp hD.1
  have hd13 := (petEdgeDisj_eq_true_iff e₁ e₃).mp hD.2.1
  have hd23 := (petEdgeDisj_eq_true_iff e₂ e₃).mp hD.2.2
  have hle3 : minmaxMatchingSize (priceSubgraph petersenGraph p) ≤ 3 := by
    refine minmaxMatchingSize_le_three_of_triple
      (hpos e₁ he1) (hpos e₂ he2) (hpos e₃ he3) hd12 hd13 hd23 (fun u v huv ↦ ?_)
    by_contra hcov
    push Not at hcov
    obtain ⟨e, heq⟩ := exists_petEdge_of_adj u v (priceSubgraph_adj.mp huv).1
    have hdisjE : petEdgeDisj e e₁ = true ∧ petEdgeDisj e e₂ = true ∧ petEdgeDisj e e₃ = true := by
      have hu := hcov.1
      have hv := hcov.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hv
      rcases Sym2.eq_iff.mp heq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(petEdgeDisj_eq_true_iff e e₁).mpr ⟨h1 ▸ hu.1, h1 ▸ hu.2.1, h2 ▸ hv.1, h2 ▸ hv.2.1⟩,
          (petEdgeDisj_eq_true_iff e e₂).mpr
            ⟨h1 ▸ hu.2.2.1, h1 ▸ hu.2.2.2.1, h2 ▸ hv.2.2.1, h2 ▸ hv.2.2.2.1⟩,
          (petEdgeDisj_eq_true_iff e e₃).mpr
            ⟨h1 ▸ hu.2.2.2.2.1, h1 ▸ hu.2.2.2.2.2, h2 ▸ hv.2.2.2.2.1, h2 ▸ hv.2.2.2.2.2⟩⟩
      · exact ⟨(petEdgeDisj_eq_true_iff e e₁).mpr ⟨h1 ▸ hv.1, h1 ▸ hv.2.1, h2 ▸ hu.1, h2 ▸ hu.2.1⟩,
          (petEdgeDisj_eq_true_iff e e₂).mpr
            ⟨h1 ▸ hv.2.2.1, h1 ▸ hv.2.2.2.1, h2 ▸ hu.2.2.1, h2 ▸ hu.2.2.2.1⟩,
          (petEdgeDisj_eq_true_iff e e₃).mpr
            ⟨h1 ▸ hv.2.2.2.2.1, h1 ▸ hv.2.2.2.2.2, h2 ▸ hu.2.2.2.2.1, h2 ▸ hu.2.2.2.2.2⟩⟩
    have hnegE : e ∈ neg := by
      rcases hext e with hfalse | hin
      · simp [hdisjE.1, hdisjE.2.1, hdisjE.2.2] at hfalse
      · exact hin
    have hkeptE : (priceSubgraph petersenGraph p).Adj (petEdge e).1 (petEdge e).2 := by
      rcases Sym2.eq_iff.mp heq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact huv
      · rw [h1, h2]; exact huv.symm
    exact hneg e hnegE hkeptE
  omega

private lemma walkOfList_aux {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (u v : V),
      (∀ (i : ℕ) (hi : i < l.length),
        G.Adj (if _h : i = 0 then u else l[i - 1]'(by omega)) l[i]) →
      (l = [] → u = v) →
      (∀ h : l ≠ [], l.getLast h = v) →
      ∃ w : G.Walk u v, ∃ hlen : w.length = l.length,
        ∀ (i : ℕ) (hi : i < l.length),
          w.edges[i]'(by rw [Walk.length_edges, hlen]; exact hi) =
            s(if _h : i = 0 then u else l[i - 1]'(by omega), l[i]) := by
  intro l
  induction l with
  | nil =>
    intro u v _ hnil _
    have huv : u = v := hnil rfl
    subst huv
    exact ⟨.nil, rfl, fun i hi ↦ by simp at hi⟩
  | cons a t ih =>
    intro u v hadj _ hlast
    have hua : G.Adj u a := by
      have h0 := hadj 0 (by simp)
      simpa using h0
    cases t with
    | nil =>
      have hav : a = v := hlast (List.cons_ne_nil a [])
      subst hav
      refine ⟨Walk.cons hua .nil, rfl, fun i hi ↦ ?_⟩
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      simp
    | cons b t' =>
      have htadj : ∀ (i : ℕ) (hi : i < (b :: t').length),
          G.Adj (if h : i = 0 then a else (b :: t')[i - 1]'(by omega)) (b :: t')[i] := by
        intro i hi
        have hstep := hadj (i + 1) (Nat.succ_lt_succ hi)
        cases i with
        | zero => simpa using hstep
        | succ j => simpa using hstep
      have htlast : ∀ h : (b :: t') ≠ [], (b :: t').getLast h = v := fun _ ↦ by
        simpa using hlast (List.cons_ne_nil a (b :: t'))
      obtain ⟨w', hw'len, hw'edges⟩ := ih a v htadj (fun h ↦ (List.cons_ne_nil b t' h).elim) htlast
      refine ⟨Walk.cons hua w', by simp [hw'len], fun i hi ↦ ?_⟩
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < (b :: t').length := Nat.lt_of_succ_lt_succ hi
        have hget := hw'edges j hj
        simp only [Walk.edges_cons, List.getElem_cons_succ, hget]
        cases j with
        | zero => simp
        | succ k => simp

private lemma petCycFalsified_sound {p : (Fin 5 × Bool) → ℝ}
    {pos neg : List (Fin 15)}
    (hpos : ∀ e ∈ pos, (priceSubgraph petersenGraph p).Adj (petEdge e).1 (petEdge e).2)
    (hneg : ∀ e ∈ neg, ¬ (priceSubgraph petersenGraph p).Adj (petEdge e).1 (petEdge e).2)
    {k : Fin 18} (hchk : petCycFalsified pos neg (petCyc k) = true) : False := by
  set vs := petCyc k
  set n := vs.length
  dsimp only [petCycFalsified] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hchk
  rcases hchk with ⟨⟨hn2, hneven⟩, hall⟩
  have hstep : ∀ i : Fin n,
      let u := vs[i.val]
      let v := vs[(i.val + 1) % n]'(Nat.mod_lt _ (by omega))
      petersenGraph.Adj u v ∧
        (s(u, v) ∈ (priceSubgraph petersenGraph p).edgeSet ↔ Odd i.val) := by
    intro i
    have hi := hall i
    have hu_eq : vs[i.val]! = vs[i.val] := getElem!_pos vs i.val i.isLt
    have hv_eq : vs[(i.val + 1) % n]! = vs[(i.val + 1) % n]'(Nat.mod_lt _ (by omega)) :=
      getElem!_pos vs ((i.val + 1) % n) (Nat.mod_lt _ (by omega))
    rw [hu_eq, hv_eq] at hi
    cases hopt : petEdgeOf vs[i.val] (vs[(i.val + 1) % n]'(Nat.mod_lt _ (by omega))) with
    | none => simp [hopt] at hi
    | some e =>
      rw [hopt] at hi
      have heq := (petEdgeOf_eq_some_iff _ _ e).mp hopt
      have hadj : petersenGraph.Adj vs[i.val] (vs[(i.val + 1) % n]'(Nat.mod_lt _ (by omega))) := by
        have hpe := petEdge_adj e
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hpe
        · rw [h1, h2]; exact hpe.symm
      refine ⟨hadj, ?_⟩
      simp only [mem_edgeSet]
      by_cases hp0 : i.val % 2 = 0
      · simp only [hp0, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hi
        have hnotK : ¬ (priceSubgraph petersenGraph p).Adj
            vs[i.val] (vs[(i.val + 1) % n]'(Nat.mod_lt _ (by omega))) := by
          intro hK
          apply hneg e hi
          rcases Sym2.eq_iff.mp heq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hK
          · rw [h1, h2]; exact hK.symm
        exact iff_of_false hnotK (by rw [Nat.odd_iff]; omega)
      · simp only [hp0, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hi
        have hK : (priceSubgraph petersenGraph p).Adj
            vs[i.val] (vs[(i.val + 1) % n]'(Nat.mod_lt _ (by omega))) := by
          have hKe := hpos e hi
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hKe
          · rw [h1, h2]; exact hKe.symm
        exact iff_of_true hK (by rw [Nat.odd_iff]; omega)
  -- Build closed alternating walk from vs[0] to vs[0] of length n using walkOfList_aux
  let v₀ : Fin 5 × Bool := vs[0]'(by omega)
  let tail : List (Fin 5 × Bool) := (List.finRange n).map fun i ↦
    vs[(i.val + 1) % n]'(Nat.mod_lt _ (by omega))
  have htlen : tail.length = n := by simp [tail]
  have htget : ∀ (i : ℕ) (hi : i < tail.length),
      tail[i] = vs[(i + 1) % n]'(Nat.mod_lt _ (by omega)) := by
    intro i hi
    simp [tail]
  have htadj : ∀ (i : ℕ) (hi : i < tail.length),
      petersenGraph.Adj (if h : i = 0 then v₀ else tail[i - 1]'(by omega)) tail[i] := by
    intro i hi
    have hi' : i < n := htlen ▸ hi
    rw [htget i hi]
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceDIte, v₀]
      exact (hstep ⟨0, by omega⟩).1
    · simp only [h0, ↓reduceDIte]
      rw [htget (i - 1) (by omega)]
      have hmod : (i - 1 + 1) % n = i := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Nat.mod_eq_of_lt hi']
      have hprev : vs[(i - 1 + 1) % n]'(Nat.mod_lt _ (by omega)) = vs[i]'hi' := by
        congr 1
      rw [hprev]
      exact (hstep ⟨i, hi'⟩).1
  have htlast : ∀ h : tail ≠ [], tail.getLast h = v₀ := by
    intro hne
    rw [List.getLast_eq_getElem]
    have hidx : tail.length - 1 < tail.length := by omega
    rw [htget (tail.length - 1) hidx]
    have hmod : (tail.length - 1 + 1) % n = 0 := by
      rw [htlen, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [v₀]
    congr 1
  obtain ⟨w, hwlen, hwedges⟩ := walkOfList_aux tail v₀ v₀ htadj (fun _ ↦ rfl) htlast
  have hno := not_hasAlternatingWalk_of_real_prices (G := petersenGraph)
    (S := (priceSubgraph petersenGraph p).edgeSet) (p := p) (fun u v huv ↦ by
      simp only [mem_edgeSet, priceSubgraph_adj, huv, true_and])
  apply hno
  rw [hasAlternatingWalk_iff]
  refine ⟨v₀, w, isAlternatingWalk_iff.mpr ⟨by omega, ⟨n / 2, by omega⟩, fun i hi ↦ ?_⟩⟩
  have hi_t : i < tail.length := by
    rw [Walk.length_edges, hwlen] at hi
    exact hi
  have hi_n : i < n := htlen ▸ hi_t
  rw [hwedges i hi_t, htget i hi_t]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceDIte, v₀]
    exact (hstep ⟨0, by omega⟩).2
  · simp only [h0, ↓reduceDIte]
    rw [htget (i - 1) (by rw [htlen]; omega)]
    have hmod : (i - 1 + 1) % n = i := by
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Nat.mod_eq_of_lt hi_n]
    have hprev : vs[(i - 1 + 1) % n]'(Nat.mod_lt _ (by omega)) = vs[i]'hi_n := by
      congr 1
    rw [hprev]
    exact (hstep ⟨i, hi_n⟩).2

private lemma PetTree.sound {p : (Fin 5 × Bool) → ℝ}
    (hmin4 : 4 ≤ minmaxMatchingSize (priceSubgraph petersenGraph p)) :
    ∀ (t : PetTree) (pos neg : List (Fin 15)),
      t.check pos neg = true →
      (∀ e ∈ pos, (priceSubgraph petersenGraph p).Adj (petEdge e).1 (petEdge e).2) →
      (∀ e ∈ neg, ¬ (priceSubgraph petersenGraph p).Adj (petEdge e).1 (petEdge e).2) →
      False
  | .m3 k, pos, neg, hchk, hpos, hneg =>
      petM3Falsified_sound hmin4 hpos hneg hchk
  | .cyc k, pos, neg, hchk, hpos, hneg =>
      petCycFalsified_sound hpos hneg hchk
  | .br e tIn tOut, pos, neg, hchk, hpos, hneg => by
      simp only [PetTree.check, Bool.and_eq_true] at hchk
      by_cases he : (priceSubgraph petersenGraph p).Adj (petEdge e).1 (petEdge e).2
      · refine PetTree.sound hmin4 tIn (e :: pos) neg hchk.1 ?_ hneg
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact he
        · exact hpos x hx'
      · refine PetTree.sound hmin4 tOut pos (e :: neg) hchk.2 hpos ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact he
        · exact hneg x hx'

/-- Under any real vertex pricing `p` of the Petersen graph, the price-induced subgraph has minmax
matching size at most `3` (Proposition 1, `main.tex:330-333`). -/
theorem petersenGraph_minmax_le_three (p : (Fin 5 × Bool) → ℝ) :
    minmaxMatchingSize (priceSubgraph petersenGraph p) ≤ 3 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨M, hM, hcard⟩ := exists_isMinmaxMatching (priceSubgraph petersenGraph p)
  have hge4 : 4 ≤ M.edgeSet.ncard := by omega
  obtain ⟨σ, horb⟩ := exists_perm_orbit_of_matching_ge_four hM.isMaximalMatching.isMatching hge4
  let q : (Fin 5 × Bool) → ℝ := p ∘ (petAut σ).symm
  have hq_min4 : 4 ≤ minmaxMatchingSize (priceSubgraph petersenGraph q) := by
    have hiso : priceSubgraph petersenGraph p ≃g priceSubgraph petersenGraph q := by
      have hcomp : priceSubgraph petersenGraph p =
          priceSubgraph petersenGraph (q ∘ petAut σ) := by
        ext u v
        simp [q, Function.comp_apply]
      exact hcomp ▸ Iso.priceSubgraphIso (petAut σ) q
    rw [← Iso.minmaxMatchingSize_eq hiso]
    exact hgt
  rcases horb with horb1 | horb2
  · exact PetTree.sound hq_min4 petTree1 [0, 1, 2, 3] [] petTree1_valid horb1 (by simp)
  · exact PetTree.sound hq_min4 petTree2 [0, 1, 2, 8] [] petTree2_valid horb2 (by simp)

/-- The competitive ratio of the Petersen graph is `3 / 5` (Proposition 1, `main.tex:332`). -/
theorem competitiveRatio_petersenGraph : competitiveRatio petersenGraph = 3 / 5 := by
  rw [competitiveRatio_eq_iff, matchingNumber_petersenGraph]
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩, fun p _ ↦ ?_⟩
  · simp [minmaxMatchingSize_petersenGraph]
  · have hle : (minmaxMatchingSize (priceSubgraph petersenGraph p) : ℝ) ≤ 3 := by
      exact_mod_cast petersenGraph_minmax_le_three p
    linarith

/-- **Proposition 1** (Section 3, `main.tex:330-333`): For the Petersen graph `G`, the size of a
minmax matching in `G` is `3`, there exist no vertex prices `p : V → [0, 1]` such that the minmax
matching size of `G_p` is larger than `3`, and the competitive ratio of `G` is `3 / 5`. -/
theorem petersenGraph_upper_bound :
    minmaxMatchingSize petersenGraph = 3 ∧
      (¬ ∃ p : (Fin 5 × Bool) → ℝ, (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
        3 < minmaxMatchingSize (priceSubgraph petersenGraph p)) ∧
      competitiveRatio petersenGraph = 3 / 5 := by
  refine ⟨minmaxMatchingSize_petersenGraph, ?_, competitiveRatio_petersenGraph⟩
  rintro ⟨p, -, hgt⟩
  exact absurd (petersenGraph_minmax_le_three p) (not_le.mpr hgt)

end PetersenRefutation

end Papers.arxiv_2302_11902
