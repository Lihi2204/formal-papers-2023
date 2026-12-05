module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14033.Prelim
public import Papers.arxiv_2307_14033.Grid4xmClaim11

/-!
# $3$-Neighbor Bootstrap Percolation in $4 \times m$ Grids: Lower Bounds

Formalizes Claim 11(d), Claims 12–14 (`\label{c:claim12}`–
`\label{c:claim14}`), Theorem 3.5, and the $P_4 \mathbin{\square} P_5$
counterexample to literal Claim 11(b) (`arXiv:2307.14033v1`, 2023-07-26).

## Main declarations

- `Papers.arxiv_2307_14033.grid4_claim11d`: Claim 11(d).
- `Papers.arxiv_2307_14033.grid4_claim12`, `Papers.arxiv_2307_14033.grid4_claim13`,
  `Papers.arxiv_2307_14033.grid4_claim14`, `Papers.arxiv_2307_14033.grid4_lower_bound`.
- `Papers.arxiv_2307_14033.targetFour5`,
  `Papers.arxiv_2307_14033.grid4_claim11b_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{c:claim11}`(d): `Papers.arxiv_2307_14033.grid4_claim11d` (counterexample
    to `(b)` in `Papers.arxiv_2307_14033.grid4_claim11b_counterexample`)
  - `\label{c:claim12}`: `Papers.arxiv_2307_14033.grid4_claim12`
  - `\label{c:claim13}`: `Papers.arxiv_2307_14033.grid4_claim13`
  - `\label{c:claim14}`: `Papers.arxiv_2307_14033.grid4_claim14`
  - `\label{thm:4xm-lower}`: `Papers.arxiv_2307_14033.grid4_lower_bound`

## Formalization Notes

Claim 11(b) literal bound `2 ≤ |S ∩ V_i|` fails on `targetFour5`; counterexample formalized in
`Papers.arxiv_2307_14033.grid4_claim11b_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Claim 11(d) -/

section Grid4xmClaim11

private lemma grid4_claim11d_bdry3_midBoth {m : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m)))
    {j : ℕ} (hj : j + 2 < m)
    (hB3 : (grid4TripleBdry S hj).card = 3)
    (hmid : (0, ⟨j + 1, by omega⟩) ∈ S ∧ (3, ⟨j + 1, by omega⟩) ∈ S) :
    2 ≤ (grid4TripleIntr S hj).card := by
  classical
  have houter : ((0, ⟨j, by omega⟩) ∉ S ∧ (3, ⟨j, by omega⟩) ∉ S) ∨
      ((0, ⟨j + 2, hj⟩) ∉ S ∧ (3, ⟨j + 2, hj⟩) ∉ S) := by
    by_contra hboth
    rw [not_or] at hboth
    obtain ⟨hL, hR⟩ := hboth
    rw [not_and_or, not_not, not_not] at hL hR
    obtain ⟨xL, hxL_mem, hxL_col⟩ : ∃ x ∈ grid4TripleBdry S hj, x.2 = ⟨j, by omega⟩ := by
      rcases hL with h | h
      · exact ⟨_, grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inl rfl) h, rfl⟩
      · exact ⟨_, grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inl rfl) h, rfl⟩
    obtain ⟨xR, hxR_mem, hxR_col⟩ : ∃ x ∈ grid4TripleBdry S hj, x.2 = ⟨j + 2, hj⟩ := by
      rcases hR with h | h
      · exact ⟨_, grid4_claim11d_mem_bdry hj hj (Or.inl rfl) (Or.inr (Or.inr rfl)) h, rfl⟩
      · exact ⟨_, grid4_claim11d_mem_bdry hj hj (Or.inr rfl) (Or.inr (Or.inr rfl)) h, rfl⟩
    have ha1B := grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) hmid.1
    have hd1B := grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inr (Or.inl rfl)) hmid.2
    have h4 : ({(0, ⟨j + 1, by omega⟩), (3, ⟨j + 1, by omega⟩), xL, xR} :
        Finset (Fin 4 × Fin m)) ⊆ grid4TripleBdry S hj := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({(0, ⟨j + 1, by omega⟩), (3, ⟨j + 1, by omega⟩), xL, xR} :
        Finset (Fin 4 × Fin m)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have := congrArg (fun p ↦ p.2.val) h; rw [hxL_col, hxR_col] at this
        dsimp at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;>
          ((first | (have hv := congrArg (fun p ↦ p.2.val) h; rw [hxL_col] at hv) |
            (have hv := congrArg (fun p ↦ p.2.val) h; rw [hxR_col] at hv));
            dsimp at hv; omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · exact (by decide : (0 : Fin 4) ≠ 3) (congrArg Prod.fst h)
        · have hv := congrArg (fun p ↦ p.2.val) h; rw [hxL_col] at hv; dsimp at hv; omega
        · have hv := congrArg (fun p ↦ p.2.val) h; rw [hxR_col] at hv; dsimp at hv; omega
    have hle4 := Finset.card_le_card h4
    omega
  rcases houter with ⟨ha0, hd0⟩ | ⟨ha2, hd2⟩
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp
      (one_le_card_inter_gridColFinset (by decide) ⟨j, by omega⟩ hS')
    rw [Finset.mem_inter, mem_gridColFinset] at hp
    have hpI : p ∈ grid4TripleIntr S hj := by
      rcases p with ⟨pr, pc⟩
      have hpc : pc = ⟨j, by omega⟩ := hp.2
      rw [hpc] at hp ⊢
      fin_cases pr
      · exact (ha0 hp.1).elim
      · exact grid4_claim11d_mem_intr hj hp.1 (Or.inl rfl) (Or.inl rfl)
      · exact grid4_claim11d_mem_intr hj hp.1 (Or.inr rfl) (Or.inl rfl)
      · exact (hd0 hp.1).elim
    obtain ⟨q, hqS, hq1, hq2⟩ :
        ∃ q ∈ S, (q.1 = 1 ∨ q.1 = 2) ∧ (q.2.val = j + 1 ∨ q.2.val = j + 2) := by
      rcases exists_mem_square_of_isPercolatingSet 1 (j + 1) (by decide) hj hS' with h | h | h | h
      · exact ⟨_, h, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨_, h, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨_, h, Or.inr rfl, Or.inr rfl⟩
    have hqI : q ∈ grid4TripleIntr S hj := grid4_claim11d_mem_intr hj hqS hq1 (Or.inr hq2)
    have hpq : p ≠ q := fun h ↦ by
      have hv := congrArg (fun v ↦ v.2.val) h; rw [hp.2] at hv; dsimp at hv; omega
    have hc2 := Finset.card_pair hpq
    have hle2 := Finset.card_le_card
      (Finset.insert_subset hpI (Finset.singleton_subset_iff.mpr hqI))
    omega
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp
      (one_le_card_inter_gridColFinset (by decide) ⟨j + 2, hj⟩ hS')
    rw [Finset.mem_inter, mem_gridColFinset] at hp
    have hpI : p ∈ grid4TripleIntr S hj := by
      rcases p with ⟨pr, pc⟩
      have hpc : pc = ⟨j + 2, hj⟩ := hp.2
      rw [hpc] at hp ⊢
      fin_cases pr
      · exact (ha2 hp.1).elim
      · exact grid4_claim11d_mem_intr hj hp.1 (Or.inl rfl) (Or.inr (Or.inr rfl))
      · exact grid4_claim11d_mem_intr hj hp.1 (Or.inr rfl) (Or.inr (Or.inr rfl))
      · exact (hd2 hp.1).elim
    obtain ⟨q, hqS, hq1, hq2⟩ :
        ∃ q ∈ S, (q.1 = 1 ∨ q.1 = 2) ∧ (q.2.val = j ∨ q.2.val = j + 1) := by
      rcases exists_mem_square_of_isPercolatingSet 1 j (by decide) (by omega) hS' with
          h | h | h | h
      · exact ⟨_, h, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨_, h, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨_, h, Or.inr rfl, Or.inr rfl⟩
    have hqI : q ∈ grid4TripleIntr S hj :=
      grid4_claim11d_mem_intr hj hqS hq1 (hq2.elim Or.inl fun h ↦ Or.inr (Or.inl h))
    have hpq : p ≠ q := fun h ↦ by
      have hv := congrArg (fun v ↦ v.2.val) h; rw [hp.2] at hv; dsimp at hv; omega
    have hc2 := Finset.card_pair hpq
    have hle2 := Finset.card_le_card
      (Finset.insert_subset hpI (Finset.singleton_subset_iff.mpr hqI))
    omega

private lemma grid4_claim11d_bdry3_notMidBoth {m : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m)))
    {j : ℕ} (hj : j + 2 < m)
    (hB3 : (grid4TripleBdry S hj).card = 3)
    (hmid : ¬ ((0, ⟨j + 1, by omega⟩) ∈ S ∧ (3, ⟨j + 1, by omega⟩) ∈ S)) :
    2 ≤ (grid4TripleIntr S hj).card := by
  classical
  have h_a01 : (0, ⟨j, by omega⟩) ∈ S ∨ (0, ⟨j + 1, by omega⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (0, ⟨j, by omega⟩)) (v := (0, ⟨j + 1, by omega⟩))
      (rectGrid_adj_col 0 (Or.inl rfl)) (by simp) (by simp) hS'
  have h_a12 : (0, ⟨j + 1, by omega⟩) ∈ S ∨ (0, ⟨j + 2, hj⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (0, ⟨j + 1, by omega⟩)) (v := (0, ⟨j + 2, hj⟩))
      (rectGrid_adj_col 0 (Or.inl rfl)) (by simp) (by simp) hS'
  have h_d01 : (3, ⟨j, by omega⟩) ∈ S ∨ (3, ⟨j + 1, by omega⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (3, ⟨j, by omega⟩)) (v := (3, ⟨j + 1, by omega⟩))
      (rectGrid_adj_col 3 (Or.inl rfl)) (by simp) (by simp) hS'
  have h_d12 : (3, ⟨j + 1, by omega⟩) ∈ S ∨ (3, ⟨j + 2, hj⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (3, ⟨j + 1, by omega⟩)) (v := (3, ⟨j + 2, hj⟩))
      (rectGrid_adj_col 3 (Or.inl rfl)) (by simp) (by simp) hS'
  have hnot4 : ∀ {a b c d : Fin 4 × Fin m},
      a ∈ grid4TripleBdry S hj → b ∈ grid4TripleBdry S hj →
      c ∈ grid4TripleBdry S hj → d ∈ grid4TripleBdry S hj →
      ({a, b, c, d} : Finset (Fin 4 × Fin m)).card = 4 → False :=
      fun {a b c d} ha hb hc hd hcard ↦ by
    have h4 : ({a, b, c, d} : Finset (Fin 4 × Fin m)) ⊆ grid4TripleBdry S hj := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card h4
    omega
  by_cases ha1 : (0, ⟨j + 1, by omega⟩) ∈ S
  · have hd1 : (3, ⟨j + 1, by omega⟩) ∉ S := fun hd1 ↦ hmid ⟨ha1, hd1⟩
    have hd0 : (3, ⟨j, by omega⟩) ∈ S := h_d01.resolve_right hd1
    have hd2 : (3, ⟨j + 2, hj⟩) ∈ S := h_d12.resolve_left hd1
    have ha0 : (0, ⟨j, by omega⟩) ∉ S := fun ha0 ↦
      hnot4 (grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inl rfl) hd0)
        (grid4_claim11d_mem_bdry hj hj (Or.inr rfl) (Or.inr (Or.inr rfl)) hd2)
        (grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) ha1)
        (grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inl rfl) ha0)
        (by simp [Prod.ext_iff, Fin.ext_iff])
    have ha2 : (0, ⟨j + 2, hj⟩) ∉ S := fun ha2 ↦
      hnot4 (grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inl rfl) hd0)
        (grid4_claim11d_mem_bdry hj hj (Or.inr rfl) (Or.inr (Or.inr rfl)) hd2)
        (grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) ha1)
        (grid4_claim11d_mem_bdry hj hj (Or.inl rfl) (Or.inr (Or.inr rfl)) ha2)
        (by simp [Prod.ext_iff, Fin.ext_iff])
    let S' := S.image (rectGridRevRowIso 4 m)
    have hS'p : IsPercolatingSet (rectGridGraph 4 m) 3 (S' : Set (Fin 4 × Fin m)) := by
      rw [Finset.coe_image]
      exact (PaperLib.SimpleGraph.Iso.isPercolatingSet_image_iff
        (rectGridRevRowIso 4 m) 3 (S : Set _)).mpr hS'
    have hnot_img : ∀ {r r' : Fin 4} {c : Fin m}, r'.rev = r → (r', c) ∉ S → (r, c) ∉ S' := by
      intro r r' c hrev hnot
      simp only [S', Finset.mem_image, rectGridRevRowIso_apply]
      rintro ⟨⟨a, b⟩, hm', hprod⟩
      obtain ⟨hr, hc⟩ := Prod.mk.inj hprod
      have ha_eq : a = r' := by rw [← Fin.rev_rev a, hr, ← hrev, Fin.rev_rev]
      subst ha_eq; exact hnot (hc ▸ hm')
    obtain ⟨x', y', hx'S, hy'S, hne', hx'1, hy'1, hx'2, hy'2⟩ :=
      grid4_claim11d_mid3_top hS'p hj (hnot_img rfl hd1) (hnot_img rfl ha0) (hnot_img rfl ha2)
    rw [Finset.mem_image] at hx'S hy'S
    obtain ⟨x, hxS, rfl⟩ := hx'S
    obtain ⟨y, hyS, rfl⟩ := hy'S
    have hx1 : x.1 = 1 ∨ x.1 = 2 := by rcases x with ⟨xr, xc⟩; fin_cases xr <;> simp at hx'1 ⊢
    have hy1 : y.1 = 1 ∨ y.1 = 2 := by rcases y with ⟨yr, yc⟩; fin_cases yr <;> simp at hy'1 ⊢
    have hne : x ≠ y := fun h ↦ hne' (congrArg (rectGridRevRowIso 4 m) h)
    have hc2 := Finset.card_pair hne
    have hle2 := Finset.card_le_card
      (Finset.insert_subset (grid4_claim11d_mem_intr hj hxS hx1 (by simpa using hx'2))
        (Finset.singleton_subset_iff.mpr
          (grid4_claim11d_mem_intr hj hyS hy1 (by simpa using hy'2))))
    omega
  · have ha0 : (0, ⟨j, by omega⟩) ∈ S := h_a01.resolve_right ha1
    have ha2 : (0, ⟨j + 2, hj⟩) ∈ S := h_a12.resolve_left ha1
    have hd1 : (3, ⟨j + 1, by omega⟩) ∈ S := by
      by_contra hd1
      exact hnot4 (grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inl rfl) ha0)
        (grid4_claim11d_mem_bdry hj hj (Or.inl rfl) (Or.inr (Or.inr rfl)) ha2)
        (grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inl rfl) (h_d01.resolve_right hd1))
        (grid4_claim11d_mem_bdry hj hj (Or.inr rfl) (Or.inr (Or.inr rfl)) (h_d12.resolve_left hd1))
        (by simp [Prod.ext_iff, Fin.ext_iff])
    have hd0 : (3, ⟨j, by omega⟩) ∉ S := fun hd0 ↦
      hnot4 (grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inl rfl) ha0)
        (grid4_claim11d_mem_bdry hj hj (Or.inl rfl) (Or.inr (Or.inr rfl)) ha2)
        (grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inr (Or.inl rfl)) hd1)
        (grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inl rfl) hd0)
        (by simp [Prod.ext_iff, Fin.ext_iff])
    have hd2 : (3, ⟨j + 2, hj⟩) ∉ S := fun hd2 ↦
      hnot4 (grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inl rfl) ha0)
        (grid4_claim11d_mem_bdry hj hj (Or.inl rfl) (Or.inr (Or.inr rfl)) ha2)
        (grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inr (Or.inl rfl)) hd1)
        (grid4_claim11d_mem_bdry hj hj (Or.inr rfl) (Or.inr (Or.inr rfl)) hd2)
        (by simp [Prod.ext_iff, Fin.ext_iff])
    obtain ⟨x, y, hxS, hyS, hne, hx1, hy1, hx2, hy2⟩ :=
      grid4_claim11d_mid3_top hS' hj ha1 hd0 hd2
    have hc2 := Finset.card_pair hne
    have hle2 := Finset.card_le_card
      (Finset.insert_subset (grid4_claim11d_mem_intr hj hxS hx1 hx2)
        (Finset.singleton_subset_iff.mpr (grid4_claim11d_mem_intr hj hyS hy1 hy2)))
    omega

private lemma grid4_claim11d_bdry_le2 {m : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m)))
    {j : ℕ} (hj : j + 2 < m)
    (hB_le2 : (grid4TripleBdry S hj).card ≤ 2) :
    5 ≤ (grid4TripleBdry S hj).card + (grid4TripleIntr S hj).card := by
  classical
  have h_a01 : (0, ⟨j, by omega⟩) ∈ S ∨ (0, ⟨j + 1, by omega⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (0, ⟨j, by omega⟩)) (v := (0, ⟨j + 1, by omega⟩))
      (rectGrid_adj_col 0 (Or.inl rfl)) (by simp) (by simp) hS'
  have h_a12 : (0, ⟨j + 1, by omega⟩) ∈ S ∨ (0, ⟨j + 2, hj⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (0, ⟨j + 1, by omega⟩)) (v := (0, ⟨j + 2, hj⟩))
      (rectGrid_adj_col 0 (Or.inl rfl)) (by simp) (by simp) hS'
  have h_d01 : (3, ⟨j, by omega⟩) ∈ S ∨ (3, ⟨j + 1, by omega⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (3, ⟨j, by omega⟩)) (v := (3, ⟨j + 1, by omega⟩))
      (rectGrid_adj_col 3 (Or.inl rfl)) (by simp) (by simp) hS'
  have h_d12 : (3, ⟨j + 1, by omega⟩) ∈ S ∨ (3, ⟨j + 2, hj⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (3, ⟨j + 1, by omega⟩)) (v := (3, ⟨j + 2, hj⟩))
      (rectGrid_adj_col 3 (Or.inl rfl)) (by simp) (by simp) hS'
  have hnot3 : ∀ {a b c : Fin 4 × Fin m},
      a ∈ grid4TripleBdry S hj → b ∈ grid4TripleBdry S hj → c ∈ grid4TripleBdry S hj →
      ({a, b, c} : Finset (Fin 4 × Fin m)).card = 3 → False :=
      fun {a b c} ha hb hc hcard ↦ by
    have h3 : ({a, b, c} : Finset (Fin 4 × Fin m)) ⊆ grid4TripleBdry S hj := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card h3
    omega
  have ha1 : (0, ⟨j + 1, by omega⟩) ∈ S := by
    by_contra ha1
    have ha0 := h_a01.resolve_right ha1
    have ha2 := h_a12.resolve_left ha1
    obtain ⟨vd, hvdB, hvd1⟩ : ∃ v ∈ grid4TripleBdry S hj, v.1 = 3 := by
      rcases h_d01 with h | h
      · exact ⟨_, grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inl rfl) h, rfl⟩
      · exact ⟨_, grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inr (Or.inl rfl)) h, rfl⟩
    refine hnot3 (grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inl rfl) ha0)
      (grid4_claim11d_mem_bdry hj hj (Or.inl rfl) (Or.inr (Or.inr rfl)) ha2) hvdB ?_
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; have := congrArg (fun p ↦ p.1.val) h; simp [hvd1] at this
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · have := congrArg (fun p ↦ p.2.val) h; dsimp at this; omega
      · have := congrArg (fun p ↦ p.1.val) h; simp [hvd1] at this
  have hd1 : (3, ⟨j + 1, by omega⟩) ∈ S := by
    by_contra hd1
    exact hnot3 (grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) ha1)
      (grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inl rfl) (h_d01.resolve_right hd1))
      (grid4_claim11d_mem_bdry hj hj (Or.inr rfl) (Or.inr (Or.inr rfl)) (h_d12.resolve_left hd1))
      (by simp [Prod.ext_iff, Fin.ext_iff])
  have ha1B := grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) ha1
  have hd1B := grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inr (Or.inl rfl)) hd1
  have ha0 : (0, ⟨j, by omega⟩) ∉ S := fun ha0 ↦
    hnot3 (grid4_claim11d_mem_bdry hj (by omega) (Or.inl rfl) (Or.inl rfl) ha0) ha1B hd1B
      (by simp [Prod.ext_iff, Fin.ext_iff])
  have ha2 : (0, ⟨j + 2, hj⟩) ∉ S := fun ha2 ↦
    hnot3 (grid4_claim11d_mem_bdry hj hj (Or.inl rfl) (Or.inr (Or.inr rfl)) ha2) ha1B hd1B
      (by simp [Prod.ext_iff, Fin.ext_iff])
  have hd0 : (3, ⟨j, by omega⟩) ∉ S := fun hd0 ↦
    hnot3 (grid4_claim11d_mem_bdry hj (by omega) (Or.inr rfl) (Or.inl rfl) hd0) ha1B hd1B
      (by simp [Prod.ext_iff, Fin.ext_iff])
  have hd2 : (3, ⟨j + 2, hj⟩) ∉ S := fun hd2 ↦
    hnot3 (grid4_claim11d_mem_bdry hj hj (Or.inr rfl) (Or.inr (Or.inr rfl)) hd2) ha1B hd1B
      (by simp [Prod.ext_iff, Fin.ext_iff])
  have hB2 : 2 ≤ (grid4TripleBdry S hj).card := by
    have hcard2 : ({(0, (⟨j + 1, by omega⟩ : Fin m)), (3, ⟨j + 1, by omega⟩)} :
        Finset (Fin 4 × Fin m)).card = 2 := by simp [Prod.ext_iff]
    have hle := Finset.card_le_card
      (Finset.insert_subset ha1B (Finset.singleton_subset_iff.mpr hd1B))
    omega
  obtain ⟨x, y, z, hxS, hyS, hzS, hxy, hxz, hyz, hx1, hy1, hz1, hx2, hy2, hz2⟩ :=
    grid4_claim11d_mid2 hS' hj ha0 ha2 hd0 hd2
  have hI3 : 3 ≤ (grid4TripleIntr S hj).card := by
    have hsub3 : ({x, y, z} : Finset (Fin 4 × Fin m)) ⊆ grid4TripleIntr S hj := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact grid4_claim11d_mem_intr hj hxS hx1 hx2
      · exact grid4_claim11d_mem_intr hj hyS hy1 hy2
      · exact grid4_claim11d_mem_intr hj hzS hz1 hz2
    have hcard3 : ({x, y, z} : Finset (Fin 4 × Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    have hle := Finset.card_le_card hsub3
    omega
  omega

/-- For any $3$-percolating finset `S` of `pathGraph 4 □ pathGraph m` and every `j` with
`j + 2 < m`, `5 ≤ gridColCard S j + gridColCard S (j + 1) + gridColCard S (j + 2)`. -/
theorem grid4_claim11d {m : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS : IsPercolatingSet (pathGraph 4 □ pathGraph m) 3 (S : Set (Fin 4 × Fin m)))
    {j : ℕ} (hj : j + 2 < m) :
    5 ≤ gridColCard S j + gridColCard S (j + 1) + gridColCard S (j + 2) := by
  classical
  have hS' : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS
  have hne01 : (⟨j, by omega⟩ : Fin m) ≠ ⟨j + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne02 : (⟨j, by omega⟩ : Fin m) ≠ ⟨j + 2, hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne12 : (⟨j + 1, by omega⟩ : Fin m) ≠ ⟨j + 2, hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [gridColCard_lt _ (by omega), gridColCard_lt _ (by omega), gridColCard_lt _ hj,
    ← card_inter_union_gridColFinset_three S hne01 hne02 hne12]
  change 5 ≤ (grid4TripleU S hj).card
  rw [card_grid4TripleU_eq_bdry_add_intr S hj]
  by_cases hB4 : 4 ≤ (grid4TripleBdry S hj).card
  · have hI1 : 1 ≤ (grid4TripleIntr S hj).card := by
      rcases exists_mem_square_of_isPercolatingSet 1 j (by decide) (by omega) hS' with h | h | h | h
      · exact Finset.card_pos.mpr ⟨_, grid4_claim11d_mem_intr hj h (Or.inl rfl) (Or.inl rfl)⟩
      · exact Finset.card_pos.mpr ⟨_, grid4_claim11d_mem_intr hj h (Or.inr rfl) (Or.inl rfl)⟩
      · exact Finset.card_pos.mpr
          ⟨_, grid4_claim11d_mem_intr hj h (Or.inl rfl) (Or.inr (Or.inl rfl))⟩
      · exact Finset.card_pos.mpr
          ⟨_, grid4_claim11d_mem_intr hj h (Or.inr rfl) (Or.inr (Or.inl rfl))⟩
    omega
  · by_cases hB3 : (grid4TripleBdry S hj).card = 3
    · by_cases hmid : (0, ⟨j + 1, by omega⟩) ∈ S ∧ (3, ⟨j + 1, by omega⟩) ∈ S
      · have hI2 := grid4_claim11d_bdry3_midBoth hS' hj hB3 hmid
        omega
      · have hI2 := grid4_claim11d_bdry3_notMidBoth hS' hj hB3 hmid
        omega
    · exact grid4_claim11d_bdry_le2 hS' hj (by omega)

end Grid4xmClaim11

/-! ### 2. Claims 12–14 and Theorem 3.5 -/

section Grid4xmLowerBounds

private lemma card_split_ends {m : ℕ} (hm : 4 ≤ m) (S : Finset (Fin 4 × Fin m)) :
    S.card = gridColCard S 0 + (∑ j ∈ Finset.Ico 1 (m - 1), gridColCard S j) +
      gridColCard S (m - 1) := by
  rw [card_eq_sum_Ico_gridColCard]
  have hsplit : Finset.Ico 0 m = ({0} ∪ Finset.Ico 1 (m - 1)) ∪ {m - 1} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have hd1 : Disjoint {0} (Finset.Ico 1 (m - 1)) := by simp
  have hd2 : Disjoint ({0} ∪ Finset.Ico 1 (m - 1)) {m - 1} := by
    simp only [Finset.disjoint_singleton_right, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
    Finset.sum_singleton]

private lemma sum_Ico_triple_ge_five {m : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS : IsPercolatingSet (pathGraph 4 □ pathGraph m) 3 (S : Set (Fin 4 × Fin m)))
    (a k : ℕ) (hbound : a + 3 * k ≤ m) :
    5 * k ≤ ∑ j ∈ Finset.Ico a (a + 3 * k), gridColCard S j := by
  rw [sum_Ico_triple_blocks (gridColCard S) a k]
  calc 5 * k = ∑ _t ∈ Finset.range k, 5 := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ Finset.range k,
        (gridColCard S (a + 3 * t) + gridColCard S (a + 3 * t + 1) +
          gridColCard S (a + 3 * t + 2)) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      exact grid4_claim11d hS (by omega)

private lemma exists_min_grid4_ends {m : ℕ} (hm : 4 ≤ m) :
    ∃ S : Finset (Fin 4 × Fin m),
      IsPercolatingSet (pathGraph 4 □ pathGraph m) 3 (S : Set (Fin 4 × Fin m)) ∧
        S.card = percolationNumber (pathGraph 4 □ pathGraph m) 3 ∧
        3 ≤ gridColCard S 0 ∧ 3 ≤ gridColCard S (m - 1) := by
  obtain ⟨S, hSmin, _⟩ :=
    exists_min_three_grid_no_consec_nonCorner (n := 4) (m := m) (by decide) (by omega)
  have hScard : S.card = percolationNumber (pathGraph 4 □ pathGraph m) 3 := by
    simpa using hSmin.ncard_eq
  have hends := grid4_claim11a (by omega) hSmin.isPercolatingSet
  exact ⟨S, hSmin.isPercolatingSet, hScard, hends.1, hends.2⟩

/-- If `4 ≤ m` and `m % 3 = 0`, then
`5 * (m + 1) / 3 + 1 ≤ percolationNumber (pathGraph 4 □ pathGraph m) 3`. -/
theorem grid4_claim12 {m : ℕ} (hm : 4 ≤ m) (hmod : m % 3 = 0) :
    5 * (m + 1) / 3 + 1 ≤ percolationNumber (pathGraph 4 □ pathGraph m) 3 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
  have hk2 : 2 ≤ k := by omega
  obtain ⟨S, hS, hScard, h0, hm1⟩ := exists_min_grid4_ends hm
  rw [← hScard, card_split_ends hm S]
  have hcol1 := grid4_claim11b_repaired hS (j := 1) (by omega)
  have hsplit : Finset.Ico 1 (m - 1) = {1} ∪ Finset.Ico 2 (m - 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj : Disjoint {1} (Finset.Ico 2 (m - 1)) := by simp
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
  have hmid : 5 * (k - 1) ≤ ∑ j ∈ Finset.Ico 2 (m - 1), gridColCard S j := by
    rw [show m - 1 = 2 + 3 * (k - 1) by omega]
    exact sum_Ico_triple_ge_five hS 2 (k - 1) (by omega)
  have hdiv : 5 * (m + 1) / 3 = 5 * k + 1 := by
    rw [hk, show 5 * (3 * k + 1) = 3 * (5 * k + 1) + 2 by omega, Nat.mul_add_div (by decide)]
  omega

/-- If `4 ≤ m` and `m % 3 = 1`, then
`5 * (m + 1) / 3 + 1 ≤ percolationNumber (pathGraph 4 □ pathGraph m) 3`. -/
theorem grid4_claim13 {m : ℕ} (hm : 4 ≤ m) (hmod : m % 3 = 1) :
    5 * (m + 1) / 3 + 1 ≤ percolationNumber (pathGraph 4 □ pathGraph m) 3 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨S, hS, hScard, h0, hm1⟩ := exists_min_grid4_ends hm
  rw [← hScard, card_split_ends hm S]
  have hpair := grid4_claim11c hS (j := 1) (by omega)
  dsimp at hpair
  have hsplit : Finset.Ico 1 (m - 1) = Finset.Ico 1 3 ∪ Finset.Ico 3 (m - 1) :=
    (Finset.Ico_union_Ico_eq_Ico (by decide) (by omega)).symm
  have hdisj : Disjoint (Finset.Ico 1 3) (Finset.Ico 3 (m - 1)) :=
    Finset.Ico_disjoint_Ico_consecutive 1 3 (m - 1)
  rw [hsplit, Finset.sum_union hdisj]
  have h12 : ∑ j ∈ Finset.Ico 1 3, gridColCard S j = gridColCard S 1 + gridColCard S 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_Ico_succ_top (by decide),
      show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_Ico_succ_top (by decide),
      Finset.Ico_self, Finset.sum_empty, zero_add]
  have hmid : 5 * (k - 1) ≤ ∑ j ∈ Finset.Ico 3 (m - 1), gridColCard S j := by
    rw [show m - 1 = 3 + 3 * (k - 1) by omega]
    exact sum_Ico_triple_ge_five hS 3 (k - 1) (by omega)
  have hdiv : 5 * (m + 1) / 3 = 5 * k + 3 := by
    rw [hk, show 5 * (3 * k + 1 + 1) = 3 * (5 * k + 3) + 1 by omega, Nat.mul_add_div (by decide)]
  omega

/-- If `4 ≤ m` and `m % 3 = 2`, then
`5 * (m + 1) / 3 + 1 ≤ percolationNumber (pathGraph 4 □ pathGraph m) 3`. -/
theorem grid4_claim14 {m : ℕ} (hm : 4 ≤ m) (hmod : m % 3 = 2) :
    5 * (m + 1) / 3 + 1 ≤ percolationNumber (pathGraph 4 □ pathGraph m) 3 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨S, hS, hScard, h0, hm1⟩ := exists_min_grid4_ends hm
  rw [← hScard, card_split_ends hm S]
  have hmid : 5 * k ≤ ∑ j ∈ Finset.Ico 1 (m - 1), gridColCard S j := by
    rw [show m - 1 = 1 + 3 * k by omega]
    exact sum_Ico_triple_ge_five hS 1 k (by omega)
  have hdiv : 5 * (m + 1) / 3 = 5 * k + 5 := by
    rw [hk, show 5 * (3 * k + 2 + 1) = 3 * (5 * k + 5) by omega, Nat.mul_div_right _ (by decide)]
  omega

/-- For all `4 ≤ m`, `5 * (m + 1) / 3 + 1 ≤ percolationNumber (pathGraph 4 □ pathGraph m) 3`. -/
theorem grid4_lower_bound {m : ℕ} (hm : 4 ≤ m) :
    5 * (m + 1) / 3 + 1 ≤ percolationNumber (pathGraph 4 □ pathGraph m) 3 := by
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h | h | h
  · exact grid4_claim12 hm h
  · exact grid4_claim13 hm h
  · exact grid4_claim14 hm h

end Grid4xmLowerBounds

/-! ### 3. Minimum $P_4 \mathbin{\square} P_5$ Percolating Set and Claim 11(b) Counterexample -/

section Grid4x5Counterexample

/-- Explicit size-$11$ $3$-percolating finset on `Fin 4 × Fin 5`. -/
def targetFour5 : Finset (Fin 4 × Fin 5) :=
  {(0, 0), (1, 0), (3, 0), (2, 1), (0, 2), (3, 2), (1, 3), (2, 3), (0, 4), (1, 4), (3, 4)}

lemma targetFour5_def :
    targetFour5 =
      {(0, 0), (1, 0), (3, 0), (2, 1), (0, 2), (3, 2), (1, 3), (2, 3), (0, 4), (1, 4), (3, 4)} :=
  rfl

/-- Cardinality of `targetFour5` is `11`. -/
theorem card_targetFour5 : targetFour5.card = 11 := by decide

/-- `targetFour5` is a $3$-percolating set of `rectGridGraph 4 5`. -/
theorem isPercolatingSet_targetFour5 :
    IsPercolatingSet (rectGridGraph 4 5) 3 (targetFour5 : Set (Fin 4 × Fin 5)) := by
  rw [isPercolatingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun ⟨r, c⟩ ↦ ?_
  let cl := percolationClosure (rectGridGraph 4 5) 3 (targetFour5 : Set (Fin 4 × Fin 5))
  have hmem : ∀ r : Fin 4, ∀ c : Fin 5, (r, c) ∈ targetFour5 → (r, c) ∈ cl := fun r c h ↦
    subset_percolationClosure (rectGridGraph 4 5) 3 _ h
  have h20 : (2, (0 : Fin 5)) ∈ cl :=
    mem_closure_row_adj_col_4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inr rfl) (hmem 1 0 (by decide)) (hmem 3 0 (by decide)) (hmem 2 1 (by decide))
  have h24 : (2, (4 : Fin 5)) ∈ cl :=
    mem_closure_row_adj_col_4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inl rfl) (hmem 1 4 (by decide)) (hmem 3 4 (by decide)) (hmem 2 3 (by decide))
  have h03 : (0, (3 : Fin 5)) ∈ cl :=
    mem_closure_col_4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 0 2 (by decide)) (hmem 0 4 (by decide)) (hmem 1 3 (by decide))
  have h33 : (3, (3 : Fin 5)) ∈ cl :=
    mem_closure_col_4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 2 (by decide)) (hmem 3 4 (by decide)) (hmem 2 3 (by decide))
  have h22 : (2, (2 : Fin 5)) ∈ cl :=
    mem_closure_col_4 2 3 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 2 1 (by decide)) (hmem 2 3 (by decide)) (hmem 3 2 (by decide))
  have h12 : (1, (2 : Fin 5)) ∈ cl :=
    mem_closure_row_adj_col_4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inr rfl) (hmem 0 2 (by decide)) h22 (hmem 1 3 (by decide))
  have h11 : (1, (1 : Fin 5)) ∈ cl :=
    mem_closure_col_4 1 2 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 1 0 (by decide)) h12 (hmem 2 1 (by decide))
  have h01 : (0, (1 : Fin 5)) ∈ cl :=
    mem_closure_col_4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 0 0 (by decide)) (hmem 0 2 (by decide)) h11
  have h31 : (3, (1 : Fin 5)) ∈ cl :=
    mem_closure_col_4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 0 (by decide)) (hmem 3 2 (by decide)) (hmem 2 1 (by decide))
  fin_cases r <;> fin_cases c
  · exact hmem 0 0 (by decide)
  · exact h01
  · exact hmem 0 2 (by decide)
  · exact h03
  · exact hmem 0 4 (by decide)
  · exact hmem 1 0 (by decide)
  · exact h11
  · exact h12
  · exact hmem 1 3 (by decide)
  · exact hmem 1 4 (by decide)
  · exact h20
  · exact hmem 2 1 (by decide)
  · exact h22
  · exact hmem 2 3 (by decide)
  · exact h24
  · exact hmem 3 0 (by decide)
  · exact h31
  · exact hmem 3 2 (by decide)
  · exact h33
  · exact hmem 3 4 (by decide)

/-- `targetFour5` satisfies `NoThreeConsecNonCornerBoundary`. -/
theorem noThreeConsecNonCornerBoundary_targetFour5 :
    NoThreeConsecNonCornerBoundary (targetFour5 : Set (Fin 4 × Fin 5)) := by
  have h10 : ∀ w : Fin 4 × Fin 5,
      ((w.1.val = 1 ∧ (w.2.val + 1 = 0 ∨ 0 + 1 = w.2.val)) ∨
       (w.2.val = 0 ∧ (w.1.val + 1 = 1 ∨ 1 + 1 = w.1.val))) →
      w ∈ targetFour5 → w = (0, 0) := by decide
  have h02 : ∀ w : Fin 4 × Fin 5,
      ((w.1.val = 0 ∧ (w.2.val + 1 = 2 ∨ 2 + 1 = w.2.val)) ∨
       (w.2.val = 2 ∧ (w.1.val + 1 = 0 ∨ 0 + 1 = w.1.val))) →
      w ∈ targetFour5 → False := by decide
  have h32 : ∀ w : Fin 4 × Fin 5,
      ((w.1.val = 3 ∧ (w.2.val + 1 = 2 ∨ 2 + 1 = w.2.val)) ∨
       (w.2.val = 2 ∧ (w.1.val + 1 = 3 ∨ 3 + 1 = w.1.val))) →
      w ∈ targetFour5 → False := by decide
  have h14 : ∀ w : Fin 4 × Fin 5,
      ((w.1.val = 1 ∧ (w.2.val + 1 = 4 ∨ 4 + 1 = w.2.val)) ∨
       (w.2.val = 4 ∧ (w.1.val + 1 = 1 ∨ 1 + 1 = w.1.val))) →
      w ∈ targetFour5 → (w.1.val = 0 ∨ w.1.val + 1 = 4 ∨ w.2.val = 0 ∨ w.2.val + 1 = 5) →
      w = (0, 4) := by decide
  rw [noThreeConsecNonCornerBoundary_iff]
  intro u v z huz hu _ hz huv hvz hdeg ⟨huS, hvS, hzS⟩
  rw [degree_rectGridGraph] at hdeg
  rw [rectGridGraph_adj_iff] at huv hvz
  rw [isGridBoundary_iff] at hu hz
  have huv' : (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
    rcases huv with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨congrArg Fin.val h1, h2⟩
    · exact Or.inr ⟨congrArg Fin.val h2, h1⟩
  have hvz' : (z.1.val = v.1.val ∧ (z.2.val + 1 = v.2.val ∨ v.2.val + 1 = z.2.val)) ∨
      (z.2.val = v.2.val ∧ (z.1.val + 1 = v.1.val ∨ v.1.val + 1 = z.1.val)) := by
    rcases hvz with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨(congrArg Fin.val h1).symm, h2.symm⟩
    · exact Or.inr ⟨(congrArg Fin.val h2).symm, h1.symm⟩
  rcases v with ⟨vr, vc⟩
  simp only [Finset.mem_coe, targetFour5, Finset.mem_insert, Finset.mem_singleton] at hvS
  rcases hvS with h | h | h | h | h | h | h | h | h | h | h <;>
    (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; dsimp at huv' hvz')
  · simp at hdeg
  · exact huz ((h10 u huv' huS).trans (h10 z hvz' hzS).symm)
  · simp at hdeg
  · simp at hdeg
  · exact h02 u huv' huS
  · exact h32 u huv' huS
  · simp at hdeg
  · simp at hdeg
  · simp at hdeg
  · exact huz ((h14 u huv' huS hu).trans (h14 z hvz' hzS hz).symm)
  · simp at hdeg

/-- On `pathGraph 4 □ pathGraph 5`, there exists a minimum $3$-percolating finset `S` satisfying
`NoThreeConsecNonCornerBoundary` with an interior column (`1 ≤ j` and `j + 1 < 5`) containing
strictly fewer than `2` vertices of `S`. -/
theorem grid4_claim11b_counterexample :
    ∃ S : Finset (Fin 4 × Fin 5),
      IsMinPercolatingSet (pathGraph 4 □ pathGraph 5) 3 (S : Set (Fin 4 × Fin 5)) ∧
        NoThreeConsecNonCornerBoundary (S : Set (Fin 4 × Fin 5)) ∧
        ∃ j : ℕ, 1 ≤ j ∧ j + 1 < 5 ∧ ¬ (2 ≤ gridColCard S j) := by
  have hperc : IsPercolatingSet (pathGraph 4 □ pathGraph 5) 3
      (targetFour5 : Set (Fin 4 × Fin 5)) := by
    rw [← rectGridGraph_eq_boxProd]; exact isPercolatingSet_targetFour5
  have hle : percolationNumber (pathGraph 4 □ pathGraph 5) 3 ≤ 11 :=
    (percolationNumber_le_of_isPercolatingSet hperc).trans_eq
      card_targetFour5
  have hge : 11 ≤ percolationNumber (pathGraph 4 □ pathGraph 5) 3 :=
    grid4_lower_bound (m := 5) (by decide)
  have hmin : IsMinPercolatingSet (pathGraph 4 □ pathGraph 5) 3
      (targetFour5 : Set (Fin 4 × Fin 5)) := by
    rw [isMinPercolatingSet_iff]
    refine ⟨hperc, ?_⟩
    rw [Set.ncard_coe_finset, card_targetFour5]
    omega
  refine ⟨targetFour5, hmin, noThreeConsecNonCornerBoundary_targetFour5, 1, le_rfl, by decide, ?_⟩
  rw [gridColCard_lt _ (by decide), gridColFinset_def]
  decide

end Grid4x5Counterexample

end Papers.arxiv_2307_14033
