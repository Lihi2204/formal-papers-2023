module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, "Maker-Breaker
   domination game on Cartesian products of graphs", arXiv:2310.04103 (v1),
   https://arxiv.org/abs/2310.04103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04103.StarProductStrategies

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Large Star Products and Exact $P_3 \mathbin{\square} K_{1,n}$ Domination Numbers

This module formalizes the Maker–Breaker domination bounds on $K_{1,m} \mathbin{\square} K_{1,n}$
for $m, n \ge 3$ (the exact S-game Staller number $\gamma_{\mathrm{SMB}}'(K_{1,m} \mathbin{\square}
K_{1,n}) = 4$ and the D-game `4`-move bounds for $m, n \ge 4$) together with the exact D-game
Dominator domination number $\gamma_{\mathrm{MB}}(P_3 \mathbin{\square} K_{1,n}) = n + 2$ for all
$n \ge 3$ from Section 4 ("Products of complete bipartite graphs") of Pakanun Dokyeesun,
*Maker-Breaker domination game on Cartesian products of graphs* (`arXiv:2310.04103v1`), proved
under standard Lean axioms.

## Main declarations

- **S-game and D-game bounds on $K_{1,m} \mathbin{\square} K_{1,n}$ ($m, n \ge 3$)**:
  - `Papers.«arxiv-2310.04103».smbdSecondNumber_star_boxProd`
  - `Papers.«arxiv-2310.04103».not_stallerWinsIn_three_dgame_starProd`,
    `Papers.«arxiv-2310.04103».stallerWinsIn_four_dgame_starProd_of_four_le`
- **Dominator pair-blocking engine and exact numbers on $P_3 \mathbin{\square} K_{1,n}$**:
  - `Papers.«arxiv-2310.04103».not_dominatorWinsIn_of_pairBlock`
  - `Papers.«arxiv-2310.04103».mbdNumber_star_two_boxProd`,
    `Papers.«arxiv-2310.04103».mbdNumber_pathGraph_three_boxProd_star`,
    `Papers.«arxiv-2310.04103».mbd_pathGraph_three_boxProd_star`

## Source correspondence

- `main.tex`, Section 4 (`\label{sec: product-bipart}`):
  - Theorem 4.3, Case 1 ($m, n \ge 4$, lines 1762–1772) and Theorem 4.5 S-game formula
    (lines 2130–2159): `stallerWinsIn_four_dgame_starProd_of_four_le`,
    `not_stallerWinsIn_three_dgame_starProd`, `smbdSecondNumber_star_boxProd`.
  - Theorem 4.4 (lines 2088–2127): `mbdNumber_star_two_boxProd`,
    `mbdNumber_pathGraph_three_boxProd_star`, `mbd_pathGraph_three_boxProd_star`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04103

open SimpleGraph

/-! ### 1. S-Game and Large D-Game Bounds on $K_{1,m} \mathbin{\square} K_{1,n}$ ($m, n \ge 3$) -/

lemma not_isDominatingSet_three_starProd {m n : ℕ}
    {a b c : StarProdVert m n} {i : Fin m} {j : Fin n}
    (ha : a ∉ (starProdGraph m n).closedNeighborSet (pLL i j))
    (hb : b ∉ (starProdGraph m n).closedNeighborSet (pLL i j))
    (hc : c ∉ (starProdGraph m n).closedNeighborSet (pLL i j)) :
    ¬ (starProdGraph m n).IsDominatingSet ({a, b, c} : Set (StarProdVert m n)) := by
  intro hdom
  obtain ⟨w, hw, hadj⟩ := hdom (pLL i j) (fun h ↦ by
    rcases h with rfl | rfl | rfl
    · exact ha ((starProdGraph m n).self_mem_closedNeighborSet _)
    · exact hb ((starProdGraph m n).self_mem_closedNeighborSet _)
    · exact hc ((starProdGraph m n).self_mem_closedNeighborSet _))
  rcases hw with rfl | rfl | rfl
  · exact ha (((starProdGraph m n).mem_closedNeighborSet _ _).mpr (Or.inr hadj))
  · exact hb (((starProdGraph m n).mem_closedNeighborSet _ _).mpr (Or.inr hadj))
  · exact hc (((starProdGraph m n).mem_closedNeighborSet _ _).mpr (Or.inr hadj))

lemma not_isDominatingSet_two_starProd {m n : ℕ}
    {a b : StarProdVert m n} {i : Fin m} {j : Fin n}
    (ha : a ∉ (starProdGraph m n).closedNeighborSet (pLL i j))
    (hb : b ∉ (starProdGraph m n).closedNeighborSet (pLL i j)) :
    ¬ (starProdGraph m n).IsDominatingSet (insert a {b}) := by
  intro hdom
  refine not_isDominatingSet_three_starProd ha hb hb fun v hv ↦ ?_
  have hv' : v ∉ insert a ({b} : Set (StarProdVert m n)) := by
    rintro (rfl | rfl) <;> exact hv (by simp)
  obtain ⟨w, hw, hadj⟩ := hdom v hv'
  exact ⟨w, by rcases hw with rfl | rfl <;> simp, hadj⟩

lemma starProdGraph_not_isDominatingSet_singleton {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (v : StarProdVert m n) : ¬ (starProdGraph m n).IsDominatingSet {v} := by
  obtain ⟨i, hi⟩ := exists_ne_fin (by omega : 2 ≤ m) (starRowOf (by omega) v)
  obtain ⟨j, hj⟩ := exists_ne_fin (by omega : 2 ≤ n) (starColOf (by omega) v)
  have hv := not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hi hj
  intro hdom
  refine not_isDominatingSet_two_starProd hv hv fun w hw ↦ ?_
  have hw' : w ∉ ({v} : Set (StarProdVert m n)) := by rintro rfl; exact hw (by simp)
  obtain ⟨u, hu, hadj⟩ := hdom w hw'
  exact ⟨u, by simpa using hu, hadj⟩

private lemma starProdGraph_ncard_nb_ge_four_of_ne {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {Y : Set (StarProdVert m n)} (hcard : Y.ncard ≤ 3)
    (hwin : (starProdGraph m n).IsStallerWinningSet Y) :
    ∃ i j, (starProdGraph m n).closedNeighborSet (pLL i j) ⊆ Y := by
  rcases hwin with ⟨z, hz⟩
  rcases starProdVert_cases z with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
  · have := Set.ncard_le_ncard hz (Set.toFinite Y)
    rw [ncard_closedNeighborSet_pCC] at this; omega
  · have := Set.ncard_le_ncard hz (Set.toFinite Y)
    rw [ncard_closedNeighborSet_pLC] at this; omega
  · have := Set.ncard_le_ncard hz (Set.toFinite Y)
    rw [ncard_closedNeighborSet_pCL] at this; omega
  · exact ⟨i, j, hz⟩

lemma starProdGraph_not_isStallerWinningSet_pair {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (a b : StarProdVert m n) : ¬ (starProdGraph m n).IsStallerWinningSet {a, b} := by
  intro hw
  have hle : ({a, b} : Set (StarProdVert m n)).ncard ≤ 2 :=
    (Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton])
  obtain ⟨i, j, hsub⟩ := starProdGraph_ncard_nb_ge_four_of_ne hm hn (by omega) hw
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [ncard_closedNeighborSet_pLL] at this; omega

private lemma starProd_not_stallerWinsIn_two_block {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {X : Set (StarProdVert m n)} {d₀ s₁ : StarProdVert m n} (hd₀ : d₀ ∈ X) (hds : d₀ ≠ s₁)
    (hblock : ∀ i j, d₀ = pLL i j ∨ d₀ = pCL j ∨ d₀ = pLC i ∨
      s₁ ∉ ({pLL i j, pCL j, pLC i} : Set (StarProdVert m n))) :
    ¬ (starProdGraph m n).StallerWinsIn 2 X {s₁} := by
  classical
  let G := starProdGraph m n
  intro hw2
  rw [stallerWinsIn_succ] at hw2
  rcases hw2 with h1 | ⟨_, s₂, hs₂, hturn₂⟩
  · exact starProdGraph_not_isStallerWinningSet_pair hm hn s₁ s₁ (by simpa using h1)
  · rcases hturn₂ with h2 | ⟨_, ⟨d₂, hd₂⟩, hall₂⟩
    · exact starProdGraph_not_isStallerWinningSet_pair hm hn s₂ s₁ h2
    · have hs₂_ne : s₂ ≠ d₀ := fun h ↦ hs₂ (Or.inl (h ▸ hd₀))
      have hwin3_contra : ∀ (d₂' s₃ : StarProdVert m n),
          s₃ ∉ insert d₂' X ∪ insert s₂ {s₁} →
          ¬ G.IsStallerWinningSet (insert s₃ (insert s₂ {s₁})) := by
        intro d₂' s₃ hs₃ hwin3
        have hle3 : (insert s₃ (insert s₂ ({s₁} : Set (StarProdVert m n)))).ncard ≤ 3 :=
          (Set.ncard_insert_le s₃ (insert s₂ {s₁})).trans
            (Nat.succ_le_succ ((Set.ncard_insert_le s₂ {s₁}).trans (by rw [Set.ncard_singleton])))
        obtain ⟨i, j, hsub⟩ := starProdGraph_ncard_nb_ge_four_of_ne hm hn hle3 hwin3
        have hs3_nmem : s₃ ∉ insert s₂ ({s₁} : Set (StarProdVert m n)) := fun h ↦ hs₃ (Or.inr h)
        have hs2_nmem : s₂ ∉ ({s₁} : Set (StarProdVert m n)) := fun h ↦ hs₂ (Or.inr h)
        have hcard3 : (insert s₃ (insert s₂ ({s₁} : Set (StarProdVert m n)))).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem hs3_nmem, Set.ncard_insert_of_notMem hs2_nmem,
            Set.ncard_singleton]
        have hs₃_ne : s₃ ≠ d₀ := fun h ↦ hs₃ (Or.inl (Set.mem_insert_of_mem d₂' (h ▸ hd₀)))
        have heq : G.closedNeighborSet (pLL i j) = insert s₃ (insert s₂ {s₁}) :=
          Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_closedNeighborSet_pLL, hcard3])
        rcases hblock i j with rfl | rfl | rfl | hs₁_nmem
        · have hmem : pLL i j ∈ insert s₃ (insert s₂ ({s₁} : Set (StarProdVert m n))) := by
            rw [← heq]; simp [G, closedNeighborSet_pLL]
          rcases hmem with h | h | h <;> [exact hs₃_ne h.symm; exact hs₂_ne h.symm; exact hds h]
        · have hmem : pCL j ∈ insert s₃ (insert s₂ ({s₁} : Set (StarProdVert m n))) := by
            rw [← heq]; simp [G, closedNeighborSet_pLL]
          rcases hmem with h | h | h <;> [exact hs₃_ne h.symm; exact hs₂_ne h.symm; exact hds h]
        · have hmem : pLC i ∈ insert s₃ (insert s₂ ({s₁} : Set (StarProdVert m n))) := by
            rw [← heq]; simp [G, closedNeighborSet_pLL]
          rcases hmem with h | h | h <;> [exact hs₃_ne h.symm; exact hs₂_ne h.symm; exact hds h]
        · exact hs₁_nmem (by
            have hmem : s₁ ∈ G.closedNeighborSet (pLL i j) := by
              rw [heq]
              exact Set.mem_insert_of_mem s₃ (Set.mem_insert_of_mem s₂ (Set.mem_singleton s₁))
            simpa [G, closedNeighborSet_pLL] using hmem)
      have hw1 := hall₂ d₂ hd₂
      rw [stallerWinsIn_succ] at hw1
      rcases hw1 with h2 | ⟨_, s₃, hs₃, hturn₃⟩
      · exact starProdGraph_not_isStallerWinningSet_pair hm hn s₂ s₁ h2
      · rcases hturn₃ with h3 | ⟨_, ⟨d₃, hd₃⟩, hall₃⟩
        · exact hwin3_contra d₂ s₃ hs₃ h3
        · have hw0 := hall₃ d₃ hd₃
          rw [stallerWinsIn_zero] at hw0
          exact hwin3_contra d₂ s₃ hs₃ hw0

private lemma starProd_not_stallerWinsIn_two_pCC_row {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {X : Set (StarProdVert m n)} (hcc : pCC ∈ X) (i₀ : Fin m) :
    ¬ (starProdGraph m n).StallerWinsIn 2 X {pLC i₀} := by
  classical
  let G := starProdGraph m n
  intro hw2
  rw [stallerWinsIn_succ] at hw2
  rcases hw2 with h1 | ⟨_, s₂, hs₂, hturn₂⟩
  · exact starProdGraph_not_isStallerWinningSet_pair hm hn (pLC i₀) (pLC i₀) (by simpa using h1)
  · rcases hturn₂ with h2 | ⟨_, ⟨d_arb, hd_arb⟩, hall₂⟩
    · exact starProdGraph_not_isStallerWinningSet_pair hm hn s₂ (pLC i₀) h2
    · have hs₂_ne_cc : s₂ ≠ pCC := fun h ↦ hs₂ (Or.inl (h ▸ hcc))
      have hs₂_ne_lc : s₂ ≠ pLC i₀ := fun h ↦ hs₂ (Or.inr h)
      let resp : StarProdVert m n → StarProdVert m n
        | (.inr _, .inr j) => pCL j
        | (.inl _, .inr j) => pLL i₀ j
        | _ => pCL ⟨0, by omega⟩
      let d₂ : StarProdVert m n := resp s₂
      let d_play : StarProdVert m n := if d₂ ∈ X ∨ d₂ = s₂ ∨ d₂ = pLC i₀ then d_arb else d₂
      have hd_un : d_play ∉ X ∪ insert s₂ {pLC i₀} := by
        dsimp only [d_play]
        split_ifs with h
        · exact hd_arb
        · push Not at h
          rintro (hx | h1 | hmem)
          exacts [h.1 hx, h.2.1 h1, h.2.2 (Set.mem_singleton_iff.mp hmem)]
      have hw1 := hall₂ d_play hd_un
      rw [stallerWinsIn_succ] at hw1
      rcases hw1 with h2 | ⟨_, s₃, hs₃, hturn₃⟩
      · exact starProdGraph_not_isStallerWinningSet_pair hm hn s₂ (pLC i₀) h2
      · have hwin3_contra : ¬ G.IsStallerWinningSet (insert s₃ (insert s₂ {pLC i₀})) := by
          intro hwin3
          have hle3 : (insert s₃ (insert s₂ ({pLC i₀} : Set (StarProdVert m n)))).ncard ≤ 3 :=
            (Set.ncard_insert_le s₃ (insert s₂ {pLC i₀})).trans
              (Nat.succ_le_succ ((Set.ncard_insert_le s₂ {pLC i₀}).trans
                (by rw [Set.ncard_singleton])))
          obtain ⟨i, j, hsub⟩ := starProdGraph_ncard_nb_ge_four_of_ne hm hn hle3 hwin3
          have hs3_nmem : s₃ ∉ insert s₂ ({pLC i₀} : Set (StarProdVert m n)) :=
            fun h ↦ hs₃ (Or.inr h)
          have hs2_nmem : s₂ ∉ ({pLC i₀} : Set (StarProdVert m n)) := fun h ↦ hs₂ (Or.inr h)
          have hcard3 : (insert s₃ (insert s₂ ({pLC i₀} : Set (StarProdVert m n)))).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem hs3_nmem, Set.ncard_insert_of_notMem hs2_nmem,
              Set.ncard_singleton]
          have heq : G.closedNeighborSet (pLL i j) = insert s₃ (insert s₂ {pLC i₀}) :=
            Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_closedNeighborSet_pLL, hcard3])
          have hi : i = i₀ := by
            have : pLC i₀ ∈ G.closedNeighborSet (pLL i j) := by rw [heq]; simp
            simpa [G, closedNeighborSet_pLL] using this.symm
          have hresp_ne_self : resp s₂ ≠ s₂ := by
            rcases starProdVert_cases s₂ with rfl | ⟨i2, rfl⟩ | ⟨j2, rfl⟩ | ⟨i2, j2, rfl⟩ <;>
              simp [resp]
          have hresp_ne_lc : resp s₂ ≠ pLC i₀ := by
            rcases starProdVert_cases s₂ with rfl | ⟨i2, rfl⟩ | ⟨j2, rfl⟩ | ⟨i2, j2, rfl⟩ <;>
              simp [resp]
          have hd_mem_not : d₂ ∉ insert s₃ (insert s₂ ({pLC i₀} : Set (StarProdVert m n))) := by
            rintro (h1 | h2 | h3)
            · apply hs₃ (Or.inl ?_)
              have h1' : s₃ = d₂ := h1.symm; subst h1'
              dsimp only [d_play]; split_ifs with h
              · rcases h with hX | h2' | hlc
                exacts [Set.mem_insert_of_mem d_arb hX, absurd h2' hresp_ne_self,
                  absurd hlc hresp_ne_lc]
              · exact Set.mem_insert _ _
            · exact hresp_ne_self h2
            · exact hresp_ne_lc (Set.mem_singleton_iff.mp h3)
          subst hi
          have hs₂_mem : s₂ ∈ G.closedNeighborSet (pLL i j) := by rw [heq]; simp
          rcases starProdVert_cases s₂ with rfl | ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩ | ⟨i₂, j₂, rfl⟩
          · exact hs₂_ne_cc rfl
          · exact hs₂_ne_lc (by simpa [G, closedNeighborSet_pLL] using hs₂_mem)
          · have hj : j = j₂ := by simpa [G, closedNeighborSet_pLL] using hs₂_mem.symm
            subst hj; exact hd_mem_not (heq ▸ (by simp [G, closedNeighborSet_pLL, d₂, resp]))
          · obtain ⟨rfl, rfl⟩ : i = i₂ ∧ j = j₂ := by
              simpa [G, closedNeighborSet_pLL, eq_comm] using hs₂_mem
            exact hd_mem_not (heq ▸ (by simp [G, closedNeighborSet_pLL, d₂, resp]))
        rcases hturn₃ with h3 | ⟨_, ⟨d₃, hd₃⟩, hall₃⟩
        · exact hwin3_contra h3
        · have hw0 := hall₃ d₃ hd₃; rw [stallerWinsIn_zero] at hw0; exact hwin3_contra hw0

private lemma starProd_not_stallerWinsIn_two_pCC_col {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {X : Set (StarProdVert m n)} (hcc : pCC ∈ X) (j₀ : Fin n) :
    ¬ (starProdGraph m n).StallerWinsIn 2 X {pCL j₀} := by
  let e : starProdGraph m n ≃g starProdGraph n m := boxProdComm (starGraph m) (starGraph n)
  intro hw2
  have hw2' := (e.stallerWinsIn_image_iff 2 X {pCL j₀}).mpr hw2
  have himgY : e '' ({pCL j₀} : Set (StarProdVert m n)) = {pLC j₀} := by simp [e]
  rw [himgY] at hw2'
  exact starProd_not_stallerWinsIn_two_pCC_row hn hm (Set.mem_image_of_mem e hcc) j₀ hw2'

/-- On $K_{1,m} \mathbin{\square} K_{1,n}$ with $m, n \ge 3$, Staller cannot win in `3` moves in
the S-game. -/
private lemma not_stallerWinsIn_three_starProd {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ (starProdGraph m n).StallerWinsIn 3 ∅ ∅ := by
  intro hwin
  rw [stallerWinsIn_succ] at hwin
  rcases hwin with h0 | ⟨_, s₁, _, hturn₁⟩
  · exact (starProdGraph m n).not_isStallerWinningSet_empty h0
  · rcases hturn₁ with h1 | ⟨_, _, hall₁⟩
    · exact starProdGraph_not_isStallerWinningSet_pair hm hn s₁ s₁ (by simpa using h1)
    · have ins_emp : ∀ x : StarProdVert m n, insert x ∅ = ({x} : Set (StarProdVert m n)) :=
        fun x ↦ by ext; simp
      rcases starProdVert_cases s₁ with rfl | ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩ | ⟨i₀, j₀, rfl⟩
      · have hw2 := hall₁ (pLC ⟨0, by omega⟩) (by simp)
        rw [ins_emp, ins_emp] at hw2
        exact starProd_not_stallerWinsIn_two_block hm hn (Set.mem_singleton _) (by simp)
          (fun _ _ ↦ Or.inr (Or.inr (Or.inr (by simp)))) hw2
      · have hw2 := hall₁ pCC (by simp)
        rw [ins_emp, ins_emp] at hw2
        exact starProd_not_stallerWinsIn_two_pCC_row hm hn (Set.mem_singleton pCC) i₀ hw2
      · have hw2 := hall₁ pCC (by simp)
        rw [ins_emp, ins_emp] at hw2
        exact starProd_not_stallerWinsIn_two_pCC_col hm hn (Set.mem_singleton pCC) j₀ hw2
      · have hw2 := hall₁ (pLC i₀) (by simp)
        rw [ins_emp, ins_emp] at hw2
        exact starProd_not_stallerWinsIn_two_block hm hn (Set.mem_singleton (pLC i₀)) (by simp)
          (fun i j ↦ by
            by_cases hi : i = i₀
            · subst hi; exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (fun hm' ↦ by
                rcases hm' with h1 | h2 | h3
                · exact hi (pLL_inj_iff.mp h1).1.symm
                · exact pCL_ne_pLL _ _ _ h2.symm
                · exact pLC_ne_pLL _ _ _ h3.symm)))) hw2

/-- On $K_{1,m} \mathbin{\square} K_{1,n}$ with $m, n \ge 3$, Dominator prevents a `3`-move win
in the D-game by opening at `pCC`. -/
lemma not_stallerWinsIn_three_dgame_starProd {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ (starProdGraph m n).DominatorTurnStallerWinsIn 3 ∅ ∅ := by
  intro hwin
  rw [dominatorTurnStallerWinsIn_iff] at hwin
  rcases hwin with h | ⟨_, _, hall⟩
  · exact (starProdGraph m n).not_isStallerWinningSet_empty h
  · have hw3 := hall pCC (by simp)
    rw [stallerWinsIn_succ] at hw3
    rcases hw3 with h0 | ⟨_, s₁, hs₁, hturn₁⟩
    · exact (starProdGraph m n).not_isStallerWinningSet_empty h0
    · rcases hturn₁ with h1 | ⟨_, _, hall₁⟩
      · exact starProdGraph_not_isStallerWinningSet_pair hm hn s₁ s₁ (by simpa using h1)
      · have hs₁_ne : s₁ ≠ pCC := fun h ↦ hs₁ (Or.inl (by simp [h]))
        have ins_emp : ∀ x : StarProdVert m n, insert x ∅ = ({x} : Set (StarProdVert m n)) :=
          fun x ↦ by ext; simp
        rcases starProdVert_cases s₁ with rfl | ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩ | ⟨i₀, j₀, rfl⟩
        · exact hs₁_ne rfl
        · obtain ⟨i₁, hi₁⟩ := exists_ne_fin (by omega : 2 ≤ m) i₀
          have hw2 := hall₁ (pLC i₁) (by simp [hi₁])
          rw [ins_emp (pLC i₀), ins_emp pCC] at hw2
          exact starProd_not_stallerWinsIn_two_pCC_row hm hn
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) i₀ hw2
        · obtain ⟨j₁, hj₁⟩ := exists_ne_fin (by omega : 2 ≤ n) j₀
          have hw2 := hall₁ (pCL j₁) (by simp [hj₁])
          rw [ins_emp (pCL j₀), ins_emp pCC] at hw2
          exact starProd_not_stallerWinsIn_two_pCC_col hm hn
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) j₀ hw2
        · have hw2 := hall₁ (pLC i₀) (by simp)
          rw [ins_emp (pLL i₀ j₀)] at hw2
          exact starProd_not_stallerWinsIn_two_block hm hn (Set.mem_insert _ _) (by simp)
            (fun i j ↦ by
              by_cases hi : i = i₀
              · subst hi; exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (fun hm' ↦ by
                  rcases hm' with h1 | h2 | h3
                  · exact hi (pLL_inj_iff.mp h1).1.symm
                  · exact pCL_ne_pLL _ _ _ h2.symm
                  · exact pLC_ne_pLL _ _ _ h3.symm)))) hw2

/-- On $K_{1,m} \mathbin{\square} K_{1,n}$ with $m, n \ge 3$, Staller wins the S-game in `4`
moves. -/
private lemma stallerWinsIn_four_starProd {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (starProdGraph m n).StallerWinsIn 4 ∅ ∅ := by
  let G := starProdGraph m n
  have hndom0 : ¬ G.IsDominatingSet ∅ := by
    rw [G.isDominatingSet_empty_iff]; exact not_isEmpty_of_nonempty _
  let i₀ : Fin m := ⟨0, by omega⟩
  rw [stallerWinsIn_succ]
  refine Or.inr ⟨hndom0, pLC i₀, by simp, Or.inr ⟨hndom0, ⟨pCC, by simp⟩, fun d₁ hd₁ ↦ ?_⟩⟩
  have hndom1 : ¬ G.IsDominatingSet {d₁} := starProdGraph_not_isDominatingSet_singleton hm hn d₁
  have hs1 : (insert (pLC i₀ : StarProdVert m n) ∅ : Set (StarProdVert m n)) = {pLC i₀} := by
    ext; simp
  have hd1' : (insert d₁ ∅ : Set (StarProdVert m n)) = {d₁} := by ext; simp
  rw [hs1, hd1']
  have hd1_ne_s1 : d₁ ≠ pLC i₀ := fun h ↦ hd₁ (Or.inr (by simp [h]))
  obtain ⟨i₁, hi₁_0, hi₁_bad⟩ := exists_ne_ne_fin hm i₀ (starRowOf (by omega) d₁)
  obtain ⟨j₁, hj₁_bad⟩ := exists_ne_fin (by omega : 2 ≤ n) (starColOf (by omega) d₁)
  have hi1_d1 := starProd_ne_row (by omega) (n := n) hi₁_bad
  have hj1_d1 := starProd_ne_col (by omega) (m := m) hj₁_bad
  rw [stallerWinsIn_succ]
  refine Or.inr ⟨hndom1, pLC i₁, by
    rintro (rfl | h)
    · exact hi1_d1 (.inl 0) rfl
    · exact hi₁_0 (pLC_inj_iff.mp h), ?_⟩
  refine Or.inr ⟨hndom1, ⟨pCL j₁, by
    rintro (h1 | h2)
    · exact hj1_d1 (.inl 0) (Set.mem_singleton_iff.mp h1).symm
    · have h2' : pCL j₁ ∈ ({pLC i₁, pLC i₀} : Set (StarProdVert m n)) := h2
      rcases h2' with h3 | h4 <;> simp at *⟩, fun d₂ hd₂ ↦ ?_⟩
  have hXY2 : Disjoint (insert d₂ ({d₁} : Set (StarProdVert m n)))
      (insert (pLC i₁) ({pLC i₀} : Set (StarProdVert m n))) := by
    rw [Set.disjoint_insert_left]
    refine ⟨fun hm ↦ hd₂ (Or.inr hm), ?_⟩
    rw [Set.disjoint_singleton_left]
    rintro (h1 | h2)
    · exact hi1_d1 (.inl 0) (by rw [h1])
    · exact hd1_ne_s1 (by simpa using h2)
  obtain ⟨i₃, hi₃_1, hi₃_2⟩ :=
    exists_ne_ne_fin hm (starRowOf (by omega) d₁) (starRowOf (by omega) d₂)
  obtain ⟨j₃, hj₃_1, hj₃_2⟩ :=
    exists_ne_ne_fin hn (starColOf (by omega) d₁) (starColOf (by omega) d₂)
  have hndom2 : ¬ G.IsDominatingSet (insert d₂ {d₁}) :=
    not_isDominatingSet_two_starProd
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hi₃_2 hj₃_2)
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hi₃_1 hj₃_1)
  obtain ⟨jStar, hjStar_1, hjStar_2⟩ :=
    exists_ne_ne_fin hn (starColOf (by omega) d₁) (starColOf (by omega) d₂)
  have hjStar_d1 := starProd_ne_col (by omega) (m := m) hjStar_1
  have hjStar_d2 := starProd_ne_col (by omega) (m := m) hjStar_2
  refine stallerWinsIn_two_of_double_threat hXY2 hndom2 (s := pCL jStar)
    (u₁ := pLL i₀ jStar) (u₂ := pLL i₁ jStar) (d₁ := pLL i₀ jStar) (d₂ := pLL i₁ jStar)
    ?_ (fun h ↦ hi₁_0 (pLL_inj_iff.mp h).1.symm) ?_ ?_ ?_ ?_
  · rintro ((rfl | h2) | h3 | h4)
    · exact hjStar_d2 (.inl 0) rfl
    · exact hjStar_d1 (.inl 0) (Set.mem_singleton_iff.mp h2).symm
    · exact pLC_ne_pCL _ _ h3.symm
    · exact pLC_ne_pCL _ _ (Set.mem_singleton_iff.mp h4).symm
  · rintro ((rfl | h2) | h3 | h4 | h5)
    · exact hjStar_d2 (.inr i₀) rfl
    · exact hjStar_d1 (.inr i₀) (Set.mem_singleton_iff.mp h2).symm
    · exact pCL_ne_pLL _ _ _ h3.symm
    · exact pLC_ne_pLL _ _ _ h4.symm
    · exact pLC_ne_pLL _ _ _ (Set.mem_singleton_iff.mp h5).symm
  · rintro ((rfl | h2) | h3 | h4 | h5)
    · exact hjStar_d2 (.inr i₁) rfl
    · exact hjStar_d1 (.inr i₁) (Set.mem_singleton_iff.mp h2).symm
    · exact pCL_ne_pLL _ _ _ h3.symm
    · exact pLC_ne_pLL _ _ _ h4.symm
    · exact pLC_ne_pLL _ _ _ (Set.mem_singleton_iff.mp h5).symm
  · intro v hv; rw [closedNeighborSet_pLL] at hv
    rcases hv with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  · intro v hv; rw [closedNeighborSet_pLL] at hv
    rcases hv with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

/-- On $K_{1,m} \mathbin{\square} K_{1,n}$ with $m, n \ge 4$, Staller wins the D-game in `4`
moves. -/
lemma stallerWinsIn_four_dgame_starProd_of_four_le {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (starProdGraph m n).DominatorTurnStallerWinsIn 4 ∅ ∅ := by
  let G := starProdGraph m n
  have hndom0 : ¬ G.IsDominatingSet ∅ := by
    rw [G.isDominatingSet_empty_iff]; exact not_isEmpty_of_nonempty _
  rw [dominatorTurnStallerWinsIn_iff]
  refine Or.inr ⟨hndom0, ⟨pCC, by simp⟩, fun d₁ _ ↦ ?_⟩
  have hndom1 : ¬ G.IsDominatingSet {d₁} :=
    starProdGraph_not_isDominatingSet_singleton (by omega) (by omega) d₁
  have hd1' : (insert d₁ ∅ : Set (StarProdVert m n)) = {d₁} := by ext; simp
  rw [hd1']
  obtain ⟨j₀, hj₀⟩ := exists_ne_fin (by omega : 2 ≤ n) (starColOf (by omega) d₁)
  have hj0_d1 := starProd_ne_col (by omega) (m := m) hj₀
  rw [stallerWinsIn_succ]
  refine Or.inr ⟨hndom1, pCL j₀, by
      rintro (h | h)
      · exact hj0_d1 (.inl 0) (Set.mem_singleton_iff.mp h).symm
      · simp at h,
    Or.inr ⟨hndom1, ⟨pLL ⟨0, by omega⟩ j₀, by
      rintro (h1 | h2)
      · exact hj0_d1 (.inr ⟨0, by omega⟩) (Set.mem_singleton_iff.mp h1).symm
      · have h2' : pLL ⟨0, by omega⟩ j₀ ∈ insert (pCL j₀) (∅ : Set (StarProdVert m n)) := h2
        rcases h2' with h3 | h4
        · exact pCL_ne_pLL _ _ _ h3.symm
        · exact Set.notMem_empty _ h4⟩,
      fun d₂ hd₂ ↦ ?_⟩⟩
  obtain ⟨i₃, hi₃_1, hi₃_2⟩ := exists_ne_ne_fin (by omega : 3 ≤ m)
    (starRowOf (by omega) d₁) (starRowOf (by omega) d₂)
  obtain ⟨j₃, hj₃_1, hj₃_2⟩ := exists_ne_ne_fin (by omega : 3 ≤ n)
    (starColOf (by omega) d₁) (starColOf (by omega) d₂)
  have hndom2 : ¬ G.IsDominatingSet (insert d₂ {d₁}) :=
    not_isDominatingSet_two_starProd
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hi₃_2 hj₃_2)
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hi₃_1 hj₃_1)
  obtain ⟨j₁, hj₁_0, hj₁_1, hj₁_2⟩ :=
    exists_ne_three_fin hn j₀ (starColOf (by omega) d₁) (starColOf (by omega) d₂)
  have hj1_d1 := starProd_ne_col (by omega) (m := m) hj₁_1
  have hj1_d2 := starProd_ne_col (by omega) (m := m) hj₁_2
  obtain ⟨iW, hiW1, hiW2⟩ := exists_ne_ne_fin (by omega : 3 ≤ m)
    (starRowOf (by omega) d₁) (starRowOf (by omega) d₂)
  have hiW_d1 := starProd_ne_row (by omega) (n := n) hiW1
  have hiW_d2 := starProd_ne_row (by omega) (n := n) hiW2
  have hXY2 : Disjoint (insert d₂ {d₁})
      (insert (pCL j₀) (∅ : Set (StarProdVert m n))) := by
    rw [Set.disjoint_insert_left]
    refine ⟨fun hm ↦ hd₂ (Or.inr hm), ?_⟩
    rw [Set.disjoint_singleton_left]
    rintro (h | h); exacts [hj0_d1 (.inl 0) h, h]
  rw [stallerWinsIn_succ]
  refine Or.inr ⟨hndom2, pCL j₁, by
    rintro ((rfl | h) | h | h)
    · exact hj1_d2 (.inl 0) rfl
    · exact hj1_d1 (.inl 0) (Set.mem_singleton_iff.mp h).symm
    · exact hj₁_0 (pCL_inj_iff.mp h)
    · exact h, ?_⟩
  refine Or.inr ⟨hndom2, ⟨pLC iW, by
    rintro ((rfl | h) | h | h | h)
    · exact hiW_d2 (.inl 0) rfl
    · exact hiW_d1 (.inl 0) (Set.mem_singleton_iff.mp h).symm
    · exact pLC_ne_pCL _ _ h
    · exact pLC_ne_pCL _ _ (Set.mem_singleton_iff.mp h)
    · exact h⟩, fun d₃ hd₃ ↦ ?_⟩
  obtain ⟨iStar, hiS_1, hiS_2, hiS_3⟩ := exists_ne_three_fin hm
    (starRowOf (by omega) d₁) (starRowOf (by omega) d₂) (starRowOf (by omega) d₃)
  obtain ⟨jStar, hjS_1, hjS_2, hjS_3⟩ := exists_ne_three_fin hn
    (starColOf (by omega) d₁) (starColOf (by omega) d₂) (starColOf (by omega) d₃)
  have hiS_d1 := starProd_ne_row (by omega) (n := n) hiS_1
  have hiS_d2 := starProd_ne_row (by omega) (n := n) hiS_2
  have hiS_d3 := starProd_ne_row (by omega) (n := n) hiS_3
  have hXY3 : Disjoint (insert d₃ (insert d₂ {d₁}))
      (insert (pCL j₁) (insert (pCL j₀) (∅ : Set (StarProdVert m n)))) := by
    rw [Set.disjoint_insert_left]
    refine ⟨fun hm ↦ hd₃ (Or.inr hm), Set.disjoint_insert_right.mpr ⟨?_, hXY2⟩⟩
    rintro (rfl | h)
    · exact hj1_d2 (.inl 0) rfl
    · exact hj1_d1 (.inl 0) (Set.mem_singleton_iff.mp h).symm
  have hndom3 : ¬ G.IsDominatingSet (insert d₃ (insert d₂ {d₁})) := by
    have hset : insert d₃ (insert d₂ ({d₁} : Set (StarProdVert m n))) = {d₃, d₂, d₁} := rfl
    rw [hset]
    exact not_isDominatingSet_three_starProd
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hiS_3 hjS_3)
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hiS_2 hjS_2)
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hiS_1 hjS_1)
  refine stallerWinsIn_two_of_double_threat hXY3 hndom3 (s := pLC iStar)
    (u₁ := pLL iStar j₀) (u₂ := pLL iStar j₁) (d₁ := pLL iStar j₀) (d₂ := pLL iStar j₁)
    ?_ (by simp [hj₁_0.symm]) ?_ ?_ ?_ ?_
  · rintro ((rfl | rfl | h) | h3 | h4 | h5)
    · exact hiS_d3 (.inl 0) rfl
    · exact hiS_d2 (.inl 0) rfl
    · exact hiS_d1 (.inl 0) (Set.mem_singleton_iff.mp h).symm
    · exact pLC_ne_pCL _ _ h3
    · exact pLC_ne_pCL _ _ h4
    · exact h5
  · rintro ((rfl | rfl | h) | h3 | h4 | h5 | h6)
    · exact hiS_d3 (.inr j₀) rfl
    · exact hiS_d2 (.inr j₀) rfl
    · exact hiS_d1 (.inr j₀) (Set.mem_singleton_iff.mp h).symm
    · exact pLC_ne_pLL _ _ _ h3.symm
    · exact pCL_ne_pLL _ _ _ h4.symm
    · exact pCL_ne_pLL _ _ _ h5.symm
    · exact h6
  · rintro ((rfl | rfl | h) | h3 | h4 | h5 | h6)
    · exact hiS_d3 (.inr j₁) rfl
    · exact hiS_d2 (.inr j₁) rfl
    · exact hiS_d1 (.inr j₁) (Set.mem_singleton_iff.mp h).symm
    · exact pLC_ne_pLL _ _ _ h3.symm
    · exact pCL_ne_pLL _ _ _ h4.symm
    · exact pCL_ne_pLL _ _ _ h5.symm
    · exact h6
  · intro v hv; rw [closedNeighborSet_pLL] at hv
    rcases hv with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · intro v hv; rw [closedNeighborSet_pLL] at hv
    rcases hv with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- Exact S-game Staller Maker–Breaker domination number on $K_{1,m} \mathbin{\square} K_{1,n}$
for $m, n \ge 3$: $\gamma_{\mathrm{SMB}}'(K_{1,m} \mathbin{\square} K_{1,n}) = 4$. -/
theorem smbdSecondNumber_star_boxProd {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin m) □
      completeBipartiteGraph (Fin 1) (Fin n)).smbdSecondNumber = 4 := by
  have hcast : (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) := rfl
  rw [hcast, SimpleGraph.smbdSecondNumber_eq_natCast_iff]
  refine ⟨stallerWinsIn_four_starProd hm hn, fun k hlt hwin ↦ ?_⟩
  exact not_stallerWinsIn_three_starProd hm hn (hwin.mono_steps (by omega))

/-! ### 2. Exact D-Game Domination Number on $K_{1,2} \mathbin{\square} K_{1,n}$ and
$P_3 \mathbin{\square} K_{1,n}$ ($n \ge 3$) -/

/-- Pair-block lower-bound lemma for Dominator: if Staller guards pairwise disjoint pairs
`{a i, b i}` so Dominator can never claim both vertices of any pair, and no set `D ⊇ X` disjoint
from `Y` of cardinality at most `X.ncard + k` avoiding full pairs dominates `G`, then Dominator
cannot win within `k` moves from `(X, Y)`. -/
lemma not_dominatorWinsIn_of_pairBlock {V ι : Type*} [Finite V] {G : SimpleGraph V}
    (a b : ι → V) (hab : ∀ i, a i ≠ b i)
    (hdisj_pairs : ∀ ⦃i j⦄, i ≠ j → Disjoint ({a i, b i} : Set V) {a j, b j}) :
    ∀ (k : ℕ) {X Y : Set V},
      Disjoint X Y →
      (∀ i : ι, (a i ∈ Y ∨ b i ∈ Y) ∨ (a i ∉ X ∧ b i ∉ X)) →
      (∀ D : Set V, X ⊆ D → Disjoint D Y → D.ncard ≤ X.ncard + k →
        (∀ i : ι, ¬ (a i ∈ D ∧ b i ∈ D)) → ¬ G.IsDominatingSet D) →
      ¬ G.DominatorWinsIn k X Y := by
  intro k
  induction k with
  | zero =>
    intro X Y hXY hguard hno_dom hdom; rw [dominatorWinsIn_zero] at hdom
    refine hno_dom X Set.Subset.rfl hXY (by omega) (fun i ⟨haX, hbX⟩ ↦ ?_) hdom
    rcases hguard i with (haY | hbY) | ⟨hnaX, _⟩ <;>
      [exact hXY.le_bot ⟨haX, haY⟩; exact hXY.le_bot ⟨hbX, hbY⟩; exact hnaX haX]
  | succ k' ih =>
    intro X Y hXY hguard hno_dom hwin; classical
    have hnX : ¬ G.IsDominatingSet X := by
      refine hno_dom X Set.Subset.rfl hXY (by omega) (fun i ⟨haX, hbX⟩ ↦ ?_)
      rcases hguard i with (haY | hbY) | ⟨hnaX, _⟩ <;>
        [exact hXY.le_bot ⟨haX, haY⟩; exact hXY.le_bot ⟨hbX, hbY⟩; exact hnaX haX]
    rw [dominatorWinsIn_succ] at hwin
    rcases hwin with hX | ⟨_, d, hd, hturn⟩
    · exact hnX hX
    · have hXY_d : Disjoint (insert d X) Y :=
        Set.disjoint_insert_left.mpr ⟨fun hdY ↦ hd (Or.inr hdY), hXY⟩
      have hcard_d : (insert d X).ncard = X.ncard + 1 :=
        Set.ncard_insert_of_notMem fun hdX ↦ hd (Or.inl hdX)
      have hnXd : ¬ G.IsDominatingSet (insert d X) := by
        refine hno_dom (insert d X) (Set.subset_insert d X) hXY_d (by omega)
          (fun i ⟨ha, hb⟩ ↦ ?_)
        rcases hguard i with (haY | hbY) | ⟨haX, hbX⟩
        · exact hXY_d.le_bot ⟨ha, haY⟩
        · exact hXY_d.le_bot ⟨hb, hbY⟩
        · exact hab i ((ha.resolve_right haX).trans (hb.resolve_right hbX).symm)
      rcases hturn with hXd | ⟨_, ⟨s₀, hs₀⟩, hall⟩
      · exact hnXd hXd
      · by_cases hex : ∃ i₀ : ι, ¬ (a i₀ ∈ Y ∨ b i₀ ∈ Y) ∧ (d = a i₀ ∨ d = b i₀)
        · obtain ⟨i₀, hnotY, hd_ab⟩ := hex
          obtain ⟨haX₀, hbX₀⟩ := (hguard i₀).resolve_left hnotY
          let s : V := if d = a i₀ then b i₀ else a i₀
          have hs_un : s ∉ insert d X ∪ Y := by
            by_cases hda : d = a i₀
            · simp only [s, hda, ↓reduceIte]; rintro ((hba | hx) | hy)
              exacts [hab i₀ hba.symm, hbX₀ hx, hnotY (Or.inr hy)]
            · simp only [s, hda, ↓reduceIte]; rintro ((hab' | hx) | hy)
              exacts [hab i₀ (hab'.trans (hd_ab.resolve_left hda)), haX₀ hx, hnotY (Or.inl hy)]
          have hXY' : Disjoint (insert d X) (insert s Y) :=
            Set.disjoint_insert_right.mpr ⟨fun hm ↦ hs_un (Or.inl hm), hXY_d⟩
          refine ih hXY' (fun i ↦ ?_) (fun D hsub hDY hle hpair ↦ ?_) (hall s hs_un)
          · by_cases hi : i = i₀
            · subst hi; left; by_cases hda : d = a i <;> simp [s, hda]
            · rcases hguard i with hY | ⟨haX, hbX⟩
              · exact Or.inl (hY.imp (Set.mem_insert_of_mem s) (Set.mem_insert_of_mem s))
              · right
                have hdisj := hdisj_pairs hi
                have hda : a i ≠ d := fun h ↦ Set.disjoint_left.mp hdisj
                  (by simp : a i ∈ ({a i, b i} : Set V))
                  (by rw [h]; rcases hd_ab with rfl | rfl <;> simp)
                have hdb : b i ≠ d := fun h ↦ Set.disjoint_left.mp hdisj
                  (by simp : b i ∈ ({a i, b i} : Set V))
                  (by rw [h]; rcases hd_ab with rfl | rfl <;> simp)
                exact ⟨fun hm ↦ hm.elim hda haX, fun hm ↦ hm.elim hdb hbX⟩
          · exact hno_dom D ((Set.subset_insert d X).trans hsub)
              (hDY.mono_right (Set.subset_insert s Y)) (by omega) hpair
        · push Not at hex
          have hXY' : Disjoint (insert d X) (insert s₀ Y) :=
            Set.disjoint_insert_right.mpr ⟨fun hm ↦ hs₀ (Or.inl hm), hXY_d⟩
          refine ih hXY' (fun i ↦ ?_) (fun D hsub hDY hle hpair ↦ ?_) (hall s₀ hs₀)
          · by_cases hY : a i ∈ Y ∨ b i ∈ Y
            · exact Or.inl (hY.imp (Set.mem_insert_of_mem s₀) (Set.mem_insert_of_mem s₀))
            · obtain ⟨haX, hbX⟩ := (hguard i).resolve_left hY
              obtain ⟨hda, hdb⟩ := hex i (not_or.mp hY)
              exact Or.inr ⟨fun hm ↦ hm.elim hda.symm haX, fun hm ↦ hm.elim hdb.symm hbX⟩
          · exact hno_dom D ((Set.subset_insert d X).trans hsub)
              (hDY.mono_right (Set.subset_insert s₀ Y)) (by omega) hpair

/-- On $K_{1,2} \mathbin{\square} K_{1,n}$, Dominator wins the D-game in `n + 2` moves by opening
at `pLC 0` and pairing `(.inl 0, y)` with `(.inr 1, y)` across all `y : StarVert n`. -/
lemma dominatorWinsIn_starProd_two {n : ℕ} :
    (starProdGraph 2 n).DominatorWinsIn (n + 2) ∅ ∅ := by
  let G := starProdGraph 2 n
  let M : G.Subgraph :=
    { verts := {v | v.1 ≠ .inr 0}
      Adj := fun u w ↦ u.2 = w.2 ∧ ((u.1 = .inl 0 ∧ w.1 = .inr 1) ∨ (u.1 = .inr 1 ∧ w.1 = .inl 0))
      adj_sub := by
        rintro ⟨u₁, u₂⟩ ⟨w₁, w₂⟩ ⟨h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          exact Or.inl ⟨by simp [starGraph_def], h2⟩
      edge_vert := by rintro ⟨u₁, u₂⟩ ⟨w₁, w₂⟩ ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp
      symm := ⟨fun _ _ ⟨h2, h1⟩ ↦ ⟨h2.symm, h1.symm.imp And.symm And.symm⟩⟩ }
  have hM : M.IsMatching := by
    rintro ⟨x, y⟩ hv
    rcases starVert_cases x with rfl | ⟨i, rfl⟩
    · refine ⟨(.inr 1, y), ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨x', y'⟩ ⟨hy, ⟨_, rfl⟩ | ⟨h, _⟩⟩
      · exact Prod.ext rfl hy.symm
      · simp at h
    · fin_cases i
      · exact absurd rfl hv
      · refine ⟨(.inl 0, y), ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
        rintro ⟨x', y'⟩ ⟨hy, ⟨h, _⟩ | ⟨_, rfl⟩⟩
        · simp at h
        · exact Prod.ext rfl hy.symm
  have hedge : M.edgeSet = Set.range (fun y : StarVert n ↦ s((.inl 0, y), (.inr 1, y))) := by
    ext e
    induction e using Sym2.ind with
    | _ u w =>
      simp only [Subgraph.mem_edgeSet, Set.mem_range]
      constructor
      · rintro ⟨h2, ⟨hu, hw⟩ | ⟨hu, hw⟩⟩
        · refine ⟨u.2, ?_⟩
          rcases u with ⟨u₁, u₂⟩; rcases w with ⟨w₁, w₂⟩
          dsimp at h2 hu hw; subst h2 hu hw; rfl
        · refine ⟨u.2, ?_⟩
          rcases u with ⟨u₁, u₂⟩; rcases w with ⟨w₁, w₂⟩
          dsimp at h2 hu hw; subst h2 hu hw; exact Sym2.eq_swap
      · rintro ⟨y, h⟩
        rcases Sym2.eq_iff.mp h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hcard : M.edgeSet.ncard = n + 1 := by
    rw [hedge, Set.ncard_range_of_injective]
    · rw [Nat.card_eq_fintype_card, starVert_card]
    · intro y₁ y₂ h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · simpa using h1
      · simp at h1
  rw [show n + 2 = (n + 1) + 1 by omega, dominatorWinsIn_succ]
  refine Or.inr ⟨G.not_isStallerWinningSet_empty, pLC 0, by simp, ?_⟩
  rw [← hcard]
  refine stallerTurnDomWinsIn_of_isMatching (by simp) M hM ?_ ?_
  · intro v hv hmem
    rcases hmem with (rfl | h) | h <;> [exact hv rfl; exact h; exact h]
  · intro ⟨x, y⟩ hv
    have hx : x = .inr 0 := by
      simpa [M] using hv
    subst hx
    rw [G.mem_setClosedNeighborSet]
    rcases starVert_cases y with rfl | ⟨j, rfl⟩
    · exact Or.inl (Set.mem_insert _ _)
    · exact Or.inr ⟨pLC 0, Set.mem_insert _ _, starProdGraph_adj_pLC_pLL 0 j⟩

private noncomputable def starColCard {n : ℕ} (D : Set (StarProdVert 2 n)) (y : StarVert n) : ℕ :=
  ((Set.toFinite D).toFinset.filter (fun v ↦ v.2 = y)).card

private lemma ncard_eq_starColCard_sum {n : ℕ} (D : Set (StarProdVert 2 n)) :
    D.ncard = starColCard D (.inl 0) + ∑ j : Fin n, starColCard D (.inr j) := by
  rw [Set.ncard_eq_toFinset_card D (Set.toFinite D),
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := (Finset.univ : Finset (StarVert n)))
      (fun v _ ↦ Finset.mem_univ v.2)]
  simp [starColCard, Fintype.sum_sum_type]

private lemma exists_mem_closedNeighborSet_of_dom {V : Type*} {G : SimpleGraph V} {D : Set V}
    (hdom : G.IsDominatingSet D) (u : V) : ∃ w ∈ D, w ∈ G.closedNeighborSet u := by
  by_cases hu : u ∈ D
  · exact ⟨u, hu, G.self_mem_closedNeighborSet u⟩
  · obtain ⟨w, hw, hadj⟩ := hdom u hu
    exact ⟨w, hw, (G.mem_closedNeighborSet u w).mpr (Or.inr hadj)⟩

private lemma one_le_starColCard_of_mem {n : ℕ} {D : Set (StarProdVert 2 n)}
    {v : StarProdVert 2 n} (hv : v ∈ D) : 1 ≤ starColCard D v.2 :=
  Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨(Set.toFinite D).mem_toFinset.mpr hv, rfl⟩⟩

private lemma two_le_starColCard_of_mem_ne {n : ℕ} {D : Set (StarProdVert 2 n)}
    {u w : StarProdVert 2 n} {y : StarVert n} (hu : u ∈ D) (hw : w ∈ D) (hne : u ≠ w)
    (huy : u.2 = y) (hwy : w.2 = y) : 2 ≤ starColCard D y :=
  Finset.one_lt_card_iff.mpr ⟨u, w,
    Finset.mem_filter.mpr ⟨(Set.toFinite D).mem_toFinset.mpr hu, huy⟩,
    Finset.mem_filter.mpr ⟨(Set.toFinite D).mem_toFinset.mpr hw, hwy⟩, hne⟩

private lemma one_le_starColCard_leaf_of_not_center_sub {n : ℕ} {D : Set (StarProdVert 2 n)}
    (hdom : (starProdGraph 2 n).IsDominatingSet D)
    (hnot : ¬ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)) ⊆ D) (j : Fin n) :
    1 ≤ starColCard D (.inr j) := by
  by_cases hcc : pCC ∈ D
  · have hex_i : ∃ i : Fin 2, pLC i ∉ D := by
      by_contra hall; push Not at hall
      exact hnot fun v hv ↦ by rcases hv with rfl | rfl | rfl <;> simp [hcc, hall 0, hall 1]
    obtain ⟨i, hi⟩ := hex_i
    obtain ⟨w, hwD, hwN⟩ := exists_mem_closedNeighborSet_of_dom hdom (pLL i j)
    rw [closedNeighborSet_pLL] at hwN
    rcases hwN with rfl | rfl | rfl
    · exact one_le_starColCard_of_mem hwD
    · exact one_le_starColCard_of_mem hwD
    · exact absurd hwD hi
  · obtain ⟨w, hwD, hwN⟩ := exists_mem_closedNeighborSet_of_dom hdom (pCL j)
    rw [closedNeighborSet_pCL] at hwN
    rcases hwN with rfl | rfl | ⟨i, rfl⟩
    · exact one_le_starColCard_of_mem hwD
    · exact absurd hwD hcc
    · exact one_le_starColCard_of_mem hwD

private lemma two_le_starColCard_of_pLL_or_not_pCL {n : ℕ} {D : Set (StarProdVert 2 n)}
    (hdom : (starProdGraph 2 n).IsDominatingSet D) (h0 : pLC 0 ∉ D) (h1 : pLC 1 ∉ D)
    {j : Fin n} (hj : (∃ i : Fin 2, pLL i j ∈ D) ∨ pCL j ∉ D) :
    2 ≤ starColCard D (.inr j) := by
  have hno_i : ∀ i : Fin 2, pLC i ∉ D := fun i ↦ by fin_cases i <;> assumption
  rcases hj with ⟨i, hiD⟩ | hcl
  · obtain ⟨w, hwD, hwN⟩ := exists_mem_closedNeighborSet_of_dom hdom (pLL (1 - i) j)
    rw [closedNeighborSet_pLL] at hwN
    rcases hwN with rfl | rfl | rfl
    · exact two_le_starColCard_of_mem_ne hiD hwD
        (fun h ↦ by have hf := congrArg Prod.fst h; fin_cases i <;> simp at hf) rfl rfl
    · exact two_le_starColCard_of_mem_ne hiD hwD (by simp) rfl rfl
    · exact absurd hwD (hno_i (1 - i))
  · obtain ⟨w₀, hw₀D, hw₀N⟩ := exists_mem_closedNeighborSet_of_dom hdom (pLL 0 j)
    obtain ⟨w₁, hw₁D, hw₁N⟩ := exists_mem_closedNeighborSet_of_dom hdom (pLL 1 j)
    rw [closedNeighborSet_pLL] at hw₀N hw₁N
    have h0D : pLL 0 j ∈ D := by
      rcases hw₀N with rfl | rfl | rfl <;> [exact hw₀D; exact absurd hw₀D hcl; exact absurd hw₀D h0]
    have h1D : pLL 1 j ∈ D := by
      rcases hw₁N with rfl | rfl | rfl <;> [exact hw₁D; exact absurd hw₁D hcl; exact absurd hw₁D h1]
    exact two_le_starColCard_of_mem_ne h0D h1D (by simp) rfl rfl

private lemma sum_fin_ge_of_one_le {n : ℕ} {f : Fin n → ℕ} (h1 : ∀ j, 1 ≤ f j) :
    n ≤ ∑ j : Fin n, f j := by
  have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ ↦ h1 j)
  simpa using this

private lemma sum_fin_ge_add_one_of_two_le {n : ℕ} {f : Fin n → ℕ} (h1 : ∀ j, 1 ≤ f j)
    {j₀ : Fin n} (h2 : 2 ≤ f j₀) : n + 1 ≤ ∑ j : Fin n, f j := by
  have her := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) f (Finset.mem_univ j₀)
  have hrest : n - 1 ≤ ∑ j ∈ Finset.univ.erase j₀, f j := by
    have := Finset.sum_le_sum (s := Finset.univ.erase j₀) (fun j _ ↦ h1 j)
    simpa [Finset.card_erase_of_mem (Finset.mem_univ j₀)] using this
  have hn1 : 1 ≤ n := by have := j₀.isLt; omega
  omega

private lemma sum_fin_ge_add_two_of_two_le_ne {n : ℕ} {f : Fin n → ℕ} (h1 : ∀ j, 1 ≤ f j)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (h2₁ : 2 ≤ f j₁) (h2₂ : 2 ≤ f j₂) :
    n + 2 ≤ ∑ j : Fin n, f j := by
  have hm2 : j₂ ∈ (Finset.univ : Finset (Fin n)).erase j₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
  have her1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) f (Finset.mem_univ j₁)
  have her2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase j₁) f hm2
  have hrest : n - 2 ≤ ∑ j ∈ (Finset.univ.erase j₁).erase j₂, f j := by
    have := Finset.sum_le_sum (s := (Finset.univ.erase j₁).erase j₂) (fun j _ ↦ h1 j)
    simpa [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem (Finset.mem_univ j₁)] using this
  have hn2 : 2 ≤ n := by
    by_contra hlt; have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact hne (Subsingleton.elim j₁ j₂)
  omega

private lemma ncard_ge_add_two_of_two_center {n : ℕ} {D : Set (StarProdVert 2 n)}
    {c₁ c₂ c₃ : StarProdVert 2 n} (hc₁ : c₁ ∈ D) (hc₂ : c₂ ∈ D) (hc₃ : c₃ ∉ D)
    (hne12 : c₁ ≠ c₂) (hc₁y : c₁.2 = .inl 0) (hc₂y : c₂.2 = .inl 0)
    (h3 : c₃ ∈ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)))
    (hdom : (starProdGraph 2 n).IsDominatingSet D) : n + 2 ≤ D.ncard := by
  have hnot : ¬ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)) ⊆ D := fun hs ↦ hc₃ (hs h3)
  have h0 : 2 ≤ starColCard D (.inl 0) := two_le_starColCard_of_mem_ne hc₁ hc₂ hne12 hc₁y hc₂y
  have hsum := sum_fin_ge_of_one_le (one_le_starColCard_leaf_of_not_center_sub hdom hnot)
  rw [ncard_eq_starColCard_sum]; omega

private lemma ncard_ge_add_one_of_not_pLC {n : ℕ} {D : Set (StarProdVert 2 n)}
    (h0 : pLC 0 ∉ D) (h1 : pLC 1 ∉ D) (hdom : (starProdGraph 2 n).IsDominatingSet D) :
    n + 1 ≤ D.ncard := by
  have hnot : ¬ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)) ⊆ D := fun hs ↦ h0 (hs (by simp))
  have hleaf := one_le_starColCard_leaf_of_not_center_sub hdom hnot
  by_cases hcc : pCC ∈ D
  · have hc : 1 ≤ starColCard D (.inl 0) := one_le_starColCard_of_mem hcc
    have hsum := sum_fin_ge_of_one_le hleaf
    rw [ncard_eq_starColCard_sum]; omega
  · obtain ⟨w, hwD, hwN⟩ := exists_mem_closedNeighborSet_of_dom hdom (pLC 0)
    rw [closedNeighborSet_pLC] at hwN
    rcases hwN with rfl | rfl | ⟨j₀, rfl⟩
    · exact absurd hwD h0
    · exact absurd hwD hcc
    · have h2 := two_le_starColCard_of_pLL_or_not_pCL hdom h0 h1 (Or.inl ⟨0, hwD⟩)
      have hsum := sum_fin_ge_add_one_of_two_le hleaf h2
      rw [ncard_eq_starColCard_sum]; omega

private lemma not_stallerTurnDomWinsIn_of_two_center {n : ℕ} {k : ℕ}
    {X Y : Set (StarProdVert 2 n)} {c₁ c₂ c₃ : StarProdVert 2 n}
    (hXY : Disjoint X Y) (hc₁ : c₁ ∈ X) (hc₂ : c₂ ∈ X) (hc₃ : c₃ ∉ X)
    (hne12 : c₁ ≠ c₂) (hc₁y : c₁.2 = .inl 0) (hc₂y : c₂.2 = .inl 0)
    (h3 : c₃ ∈ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)))
    (hbud : X.ncard + k ≤ n + 1) :
    ¬ (starProdGraph 2 n).StallerTurnDomWinsIn k X Y := by
  intro hturn
  rw [stallerTurnDomWinsIn_iff] at hturn
  rcases hturn with hdomX | ⟨_, ⟨s₀, hs₀⟩, hall⟩
  · have := ncard_ge_add_two_of_two_center hc₁ hc₂ hc₃ hne12 hc₁y hc₂y h3 hdomX; omega
  · by_cases hc₃Y : c₃ ∈ Y
    · obtain ⟨D, hsub, hDY, hdomD, hle⟩ :=
        exists_isDominatingSet_disjoint_of_dominatorWinsIn
          (Set.disjoint_insert_right.mpr ⟨fun hm ↦ hs₀ (Or.inl hm), hXY⟩) (hall s₀ hs₀)
      have := ncard_ge_add_two_of_two_center (hsub hc₁) (hsub hc₂)
        (fun hD ↦ hDY.le_bot ⟨hD, Set.mem_insert_of_mem _ hc₃Y⟩) hne12 hc₁y hc₂y h3 hdomD
      omega
    · have hc₃_un : c₃ ∉ X ∪ Y := fun hm ↦ hm.elim hc₃ hc₃Y
      obtain ⟨D, hsub, hDY, hdomD, hle⟩ :=
        exists_isDominatingSet_disjoint_of_dominatorWinsIn
          (Set.disjoint_insert_right.mpr ⟨hc₃, hXY⟩) (hall c₃ hc₃_un)
      have := ncard_ge_add_two_of_two_center (hsub hc₁) (hsub hc₂)
        (fun hD ↦ hDY.le_bot ⟨hD, Set.mem_insert _ _⟩) hne12 hc₁y hc₂y h3 hdomD
      omega

private lemma not_isDominatingSet_of_sub_pLC0_pCL {n : ℕ} {X : Set (StarProdVert 2 n)}
    (hsub : X ⊆ insert (pLC 0) (Set.range pCL)) :
    ¬ (starProdGraph 2 n).IsDominatingSet X := by
  intro hdom
  obtain ⟨w, hwX, hwN⟩ := exists_mem_closedNeighborSet_of_dom hdom (pLC 1)
  rw [closedNeighborSet_pLC] at hwN
  rcases hsub hwX with rfl | ⟨j, rfl⟩
  · simp at hwN
  · rcases hwN with h | h | ⟨j', h⟩ <;> simp at h

private lemma not_dominatorWinsIn_row0_ind {n : ℕ} :
    ∀ (J : Finset (Fin n)) {X Y : Set (StarProdVert 2 n)},
      Disjoint X Y →
      X ⊆ insert (pLC 0) (Set.range pCL) →
      pLC 0 ∈ X →
      X.ncard + J.card ≤ n + 1 →
      (∀ j ∈ J, pCL j ∉ X ∪ Y ∧ pLL 1 j ∉ Y) →
      ¬ (starProdGraph 2 n).StallerTurnDomWinsIn J.card X Y := by
  classical
  let G := starProdGraph 2 n
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro X Y hXY hsubX h0 hbud hJ hturn
    have hndomX : ¬ G.IsDominatingSet X := not_isDominatingSet_of_sub_pLC0_pCL hsubX
    by_cases hJemp : J = ∅
    · subst hJemp; rw [Finset.card_empty, stallerTurnDomWinsIn_zero] at hturn; exact hndomX hturn
    · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hJemp
      obtain ⟨hcl₀, hll₀Y⟩ := hJ j₀ hj₀
      have hll₀X : pLL 1 j₀ ∉ X := fun hx ↦ by
        rcases hsubX hx with h | ⟨_, h⟩ <;> simp at h
      have hpCC_nX : pCC ∉ X := fun hx ↦ by rcases hsubX hx with h | ⟨_, h⟩ <;> simp at h
      have hpLC1_nX : pLC 1 ∉ X := fun hx ↦ by rcases hsubX hx with h | ⟨_, h⟩ <;> simp at h
      obtain ⟨m', hm'⟩ : ∃ m', J.card = m' + 1 :=
        ⟨J.card - 1, (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j₀, hj₀⟩)).symm⟩
      have hturn' : G.StallerTurnDomWinsIn (m' + 1) X Y := hm' ▸ hturn
      rw [stallerTurnDomWinsIn_iff] at hturn'
      rcases hturn' with hX | ⟨_, _, hall⟩
      · exact hndomX hX
      · have hdom1 := hall (pLL 1 j₀) (fun hm ↦ hm.elim hll₀X hll₀Y)
        rw [dominatorWinsIn_succ] at hdom1
        rcases hdom1 with hX | ⟨_, d, hd, hturn2⟩
        · exact hndomX hX
        · have hdX : d ∉ X := fun hx ↦ hd (Or.inl hx)
          have hcardX' : (insert d X).ncard = X.ncard + 1 := Set.ncard_insert_of_notMem hdX
          have hXY' : Disjoint (insert d X) (insert (pLL 1 j₀) Y) :=
            Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd (Or.inr hm),
              Set.disjoint_insert_right.mpr ⟨hll₀X, hXY⟩⟩
          by_cases hd_cl : d = pCL j₀
          · subst hd_cl
            have hcard_er : (J.erase j₀).card = m' := by
              rw [Finset.card_erase_of_mem hj₀]; omega
            refine ih (J.erase j₀) (Finset.erase_ssubset hj₀) hXY' ?_
              (Set.mem_insert_of_mem _ h0) (by omega) ?_ (hcard_er ▸ hturn2)
            · rintro v (rfl | hvX)
              · exact Set.mem_insert_of_mem _ ⟨j₀, rfl⟩
              · exact hsubX hvX
            · intro j hj
              obtain ⟨hne, hjJ⟩ := Finset.mem_erase.mp hj
              obtain ⟨hcl_j, hll_j⟩ := hJ j hjJ
              refine ⟨?_, fun hm ↦ hm.elim (by simp [hne]) hll_j⟩
              rintro ((h | hx) | h | hy)
              exacts [hne (by simpa using h), hcl_j (Or.inl hx), by simp at h, hcl_j (Or.inr hy)]
          · by_cases hd_1 : d = pLC 1
            · subst hd_1
              exact not_stallerTurnDomWinsIn_of_two_center hXY'
                (Set.mem_insert_of_mem _ h0) (Set.mem_insert _ _)
                (fun hm ↦ hm.elim (by simp) hpCC_nX) (by simp) rfl rfl (by simp) (by omega) hturn2
            · by_cases hd_cc : d = pCC
              · subst hd_cc
                exact not_stallerTurnDomWinsIn_of_two_center hXY'
                  (Set.mem_insert_of_mem _ h0) (Set.mem_insert _ _)
                  (fun hm ↦ hm.elim (by simp) hpLC1_nX) (by simp) rfl rfl (by simp) (by omega)
                  hturn2
              · have hndomX' : ¬ G.IsDominatingSet (insert d X) := by
                  intro hdomX'
                  obtain ⟨w, hwX', hwN⟩ := exists_mem_closedNeighborSet_of_dom hdomX' (pLL 1 j₀)
                  rw [closedNeighborSet_pLL] at hwN
                  rcases hwX' with rfl | hwX
                  · rcases hwN with rfl | rfl | rfl
                    exacts [hd (Or.inr (Set.mem_insert _ _)), hd_cl rfl, hd_1 rfl]
                  · rcases hwN with rfl | rfl | rfl
                    exacts [hll₀X hwX, hcl₀ (Or.inl hwX), hpLC1_nX hwX]
                by_cases hm'0 : m' = 0
                · subst hm'0; rw [stallerTurnDomWinsIn_zero] at hturn2; exact hndomX' hturn2
                · obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
                  rw [stallerTurnDomWinsIn_iff] at hturn2
                  rcases hturn2 with hX' | ⟨_, _, hall2⟩
                  · exact hndomX' hX'
                  · have hcl₀_un : pCL j₀ ∉ insert d X ∪ insert (pLL 1 j₀) Y := by
                      rintro ((h | hx) | h | hy)
                      exacts [hd_cl h.symm, hcl₀ (Or.inl hx), by simp at h, hcl₀ (Or.inr hy)]
                    have hdom2 := hall2 (pCL j₀) hcl₀_un
                    rw [dominatorWinsIn_succ] at hdom2
                    rcases hdom2 with hX' | ⟨hnwinY'', d', hd', hturn3⟩
                    · exact hndomX' hX'
                    · have hXY'' : Disjoint (insert d' (insert d X))
                          (insert (pCL j₀) (insert (pLL 1 j₀) Y)) :=
                        Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd' (Or.inr hm),
                          Set.disjoint_insert_right.mpr
                            ⟨fun hm ↦ hcl₀_un (Or.inl hm), hXY'⟩⟩
                      by_cases hd'_1 : d' = pLC 1
                      · subst hd'_1
                        have hcardX'' : (insert (pLC 1) (insert d X)).ncard = X.ncard + 2 := by
                          rw [Set.ncard_insert_of_notMem (s := insert d X)
                            (fun hm ↦ hm.elim (Ne.symm hd_1) hpLC1_nX), hcardX']
                        exact not_stallerTurnDomWinsIn_of_two_center hXY''
                          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h0))
                          (Set.mem_insert _ _)
                          (fun hm ↦ hm.elim (by simp) (fun hm' ↦ hm'.elim (Ne.symm hd_cc) hpCC_nX))
                          (by simp) rfl rfl (by simp) (by omega) hturn3
                      · have hndomX'' : ¬ G.IsDominatingSet (insert d' (insert d X)) := by
                          intro hdomX''
                          obtain ⟨w, hwX'', hwN⟩ :=
                            exists_mem_closedNeighborSet_of_dom hdomX'' (pLL 1 j₀)
                          rw [closedNeighborSet_pLL] at hwN
                          rcases hwX'' with rfl | rfl | hwX
                          · rcases hwN with rfl | rfl | rfl
                            exacts [hd' (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
                              hd' (Or.inr (Set.mem_insert _ _)), hd'_1 rfl]
                          · rcases hwN with rfl | rfl | rfl
                            exacts [hd (Or.inr (Set.mem_insert _ _)), hd_cl rfl, hd_1 rfl]
                          · rcases hwN with rfl | rfl | rfl
                            exacts [hll₀X hwX, hcl₀ (Or.inl hwX), hpLC1_nX hwX]
                        have hwin_fin : G.IsStallerWinningSet
                            (insert (pLC 1) (insert (pCL j₀) (insert (pLL 1 j₀) Y))) := by
                          refine ⟨pLL 1 j₀, fun v hv ↦ ?_⟩
                          rw [closedNeighborSet_pLL] at hv
                          rcases hv with rfl | rfl | rfl
                          · exact Set.mem_insert_of_mem _
                              (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
                          · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
                          · exact Set.mem_insert _ _
                        by_cases hm''0 : m'' = 0
                        · subst hm''0; rw [stallerTurnDomWinsIn_zero] at hturn3
                          exact hndomX'' hturn3
                        · obtain ⟨m₃, rfl⟩ : ∃ m₃, m'' = m₃ + 1 := ⟨m'' - 1, by omega⟩
                          rw [stallerTurnDomWinsIn_iff] at hturn3
                          rcases hturn3 with hX'' | ⟨hnY'', _, hall3⟩
                          · exact hndomX'' hX''
                          · by_cases h1Y : pLC 1 ∈ insert (pCL j₀) (insert (pLL 1 j₀) Y)
                            · rw [Set.insert_eq_of_mem h1Y] at hwin_fin; exact hnY'' hwin_fin
                            · have h1_un : pLC 1 ∉ insert d' (insert d X) ∪
                                  insert (pCL j₀) (insert (pLL 1 j₀) Y) := by
                                rintro ((h | h | hx) | hy)
                                exacts [hd'_1 h.symm, hd_1 h.symm, hpLC1_nX hx, h1Y hy]
                              have hdom3 := hall3 (pLC 1) h1_un
                              rw [dominatorWinsIn_succ] at hdom3
                              rcases hdom3 with hX'' | ⟨hnwin3, _⟩
                              · exact hndomX'' hX''
                              · exact hnwin3 hwin_fin

private lemma exists_col_unhit_of_ncard_le_two {n : ℕ} (hn : 3 ≤ n)
    {S : Set (StarProdVert 2 n)} (hS : S.ncard ≤ 2) :
    ∃ j₀ : Fin n, ∀ v ∈ S, v.2 ≠ .inr j₀ := by
  let FS := (Set.toFinite S).toFinset
  let C := FS.image (starColOf (by omega))
  have hcard : C.card < n := by
    have h1 : C.card ≤ FS.card := Finset.card_image_le
    have h2 : FS.card = S.ncard := (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm
    omega
  obtain ⟨j₀, hj₀⟩ := exists_notMem_finset C hcard
  refine ⟨j₀, fun v hv h2 ↦
    hj₀ (Finset.mem_image.mpr ⟨v, (Set.toFinite S).mem_toFinset.mpr hv, ?_⟩)⟩
  rcases v with ⟨x, y⟩; dsimp at h2; subst h2; rfl

private lemma not_stallerTurnDomWinsIn_two_pLC {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {X : Set (StarProdVert 2 n)} (hXY : Disjoint X {pLC 0, pLC 1})
    (hX3 : X.ncard ≤ 3) (hbud : X.ncard + k ≤ n + 1) :
    ¬ (starProdGraph 2 n).StallerTurnDomWinsIn k X {pLC 0, pLC 1} := by
  classical
  let G := starProdGraph 2 n
  have h0X : pLC 0 ∉ X := fun hx ↦ hXY.le_bot ⟨hx, by simp⟩
  have h1X : pLC 1 ∉ X := fun hx ↦ hXY.le_bot ⟨hx, by simp⟩
  have hndomX : ¬ G.IsDominatingSet X := fun hdom ↦ by
    have := ncard_ge_add_one_of_not_pLC h0X h1X hdom; omega
  intro hturn
  rw [stallerTurnDomWinsIn_iff] at hturn
  rcases hturn with hX | ⟨_, ⟨s₀, hs₀⟩, hall⟩
  · exact hndomX hX
  · by_cases hcc : pCC ∈ X
    · have hdiff : (X \ {pCC}).ncard ≤ 2 := by
        rw [Set.ncard_sdiff_singleton_of_mem hcc]; omega
      obtain ⟨j₀, hj₀⟩ := exists_col_unhit_of_ncard_le_two hn hdiff
      have hcl_nX : pCL j₀ ∉ X := fun hx ↦ hj₀ (pCL j₀) ⟨hx, by simp⟩ rfl
      have hdom := hall (pCL j₀) (by simp [hcl_nX])
      obtain ⟨D, hsub, hDY, hdomD, hle⟩ :=
        exists_isDominatingSet_disjoint_of_dominatorWinsIn
          (Set.disjoint_insert_right.mpr ⟨hcl_nX, hXY⟩) hdom
      have h0D : pLC 0 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
      have h1D : pLC 1 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
      have hclD : pCL j₀ ∉ D := fun hD ↦ hDY.le_bot ⟨hD, Set.mem_insert _ _⟩
      have hnot : ¬ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)) ⊆ D :=
        fun hs ↦ h0D (hs (by simp))
      have hc : 1 ≤ starColCard D (.inl 0) := one_le_starColCard_of_mem (hsub hcc)
      have h2 := two_le_starColCard_of_pLL_or_not_pCL hdomD h0D h1D (Or.inr hclD)
      have hsum := sum_fin_ge_add_one_of_two_le
        (one_le_starColCard_leaf_of_not_center_sub hdomD hnot) h2
      rw [ncard_eq_starColCard_sum] at hle; omega
    · by_cases htwo_ll : ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧
          (∃ i₁, pLL i₁ j₁ ∈ X) ∧ (∃ i₂, pLL i₂ j₂ ∈ X)
      · obtain ⟨j₁, j₂, hne, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := htwo_ll
        obtain ⟨D, hsub, hDY, hdomD, hle⟩ :=
          exists_isDominatingSet_disjoint_of_dominatorWinsIn
            (Set.disjoint_insert_right.mpr ⟨fun hx ↦ hs₀ (Or.inl hx), hXY⟩) (hall s₀ hs₀)
        have h0D : pLC 0 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
        have h1D : pLC 1 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
        have hnot : ¬ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)) ⊆ D :=
          fun hs ↦ h0D (hs (by simp))
        have hsum := sum_fin_ge_add_two_of_two_le_ne
          (one_le_starColCard_leaf_of_not_center_sub hdomD hnot) hne
          (two_le_starColCard_of_pLL_or_not_pCL hdomD h0D h1D (Or.inl ⟨i₁, hsub hi₁⟩))
          (two_le_starColCard_of_pLL_or_not_pCL hdomD h0D h1D (Or.inl ⟨i₂, hsub hi₂⟩))
        rw [ncard_eq_starColCard_sum] at hle; omega
      · by_cases hone_ll : ∃ i₀ j₀, pLL i₀ j₀ ∈ X
        · obtain ⟨i₀, j₀, hij₀⟩ := hone_ll
          have huniq : ∀ i j, pLL i j ∈ X → j = j₀ := fun i j hij ↦ by
            by_contra hne; exact htwo_ll ⟨j₀, j, Ne.symm hne, ⟨i₀, hij₀⟩, ⟨i, hij⟩⟩
          by_cases hextra : pCL j₀ ∈ X ∨ pLL (1 - i₀) j₀ ∈ X
          · obtain ⟨w₀, hw₀X, hw₀ne, hw₀y⟩ : ∃ w₀ ∈ X, w₀ ≠ pLL i₀ j₀ ∧ w₀.2 = .inr j₀ := by
              rcases hextra with hcl | hll
              · exact ⟨pCL j₀, hcl, by simp, rfl⟩
              · exact ⟨pLL (1 - i₀) j₀, hll,
                  fun h ↦ by have hf := congrArg Prod.fst h; fin_cases i₀ <;> simp at hf, rfl⟩
            let S : Set (StarProdVert 2 n) := insert (pCL j₀) (X \ {pLL i₀ j₀, w₀})
            have hS2 : S.ncard ≤ 2 := by
              refine (Set.ncard_insert_le _ _).trans ?_
              have hsub2 : ({pLL i₀ j₀, w₀} : Set (StarProdVert 2 n)) ⊆ X := by
                rintro _ (rfl | rfl) <;> assumption
              have h2c : ({pLL i₀ j₀, w₀} : Set (StarProdVert 2 n)).ncard = 2 := by
                rw [Set.ncard_insert_of_notMem (by simp [hw₀ne.symm]), Set.ncard_singleton]
              rw [Set.ncard_sdiff hsub2, h2c]; omega
            obtain ⟨j₁, hj₁⟩ := exists_col_unhit_of_ncard_le_two hn hS2
            have hne01 : j₀ ≠ j₁ := fun h ↦ hj₁ (pCL j₀) (Set.mem_insert _ _) (by simp [h])
            have hcl1_nX : pCL j₁ ∉ X := fun hx ↦
              hj₁ (pCL j₁) (Set.mem_insert_of_mem _ ⟨hx, by
                rintro (h | h)
                · simp at h
                · exact hne01 (by simpa [hw₀y] using (congrArg Prod.snd h).symm)⟩) rfl
            obtain ⟨D, hsub, hDY, hdomD, hle⟩ :=
              exists_isDominatingSet_disjoint_of_dominatorWinsIn
                (Set.disjoint_insert_right.mpr ⟨hcl1_nX, hXY⟩)
                (hall (pCL j₁) (by simp [hcl1_nX]))
            have h0D : pLC 0 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
            have h1D : pLC 1 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
            have hcl1D : pCL j₁ ∉ D := fun hD ↦ hDY.le_bot ⟨hD, Set.mem_insert _ _⟩
            have hnot : ¬ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)) ⊆ D :=
              fun hs ↦ h0D (hs (by simp))
            have hsum := sum_fin_ge_add_two_of_two_le_ne
              (one_le_starColCard_leaf_of_not_center_sub hdomD hnot) hne01
              (two_le_starColCard_of_pLL_or_not_pCL hdomD h0D h1D (Or.inl ⟨i₀, hsub hij₀⟩))
              (two_le_starColCard_of_pLL_or_not_pCL hdomD h0D h1D (Or.inr hcl1D))
            rw [ncard_eq_starColCard_sum] at hle; omega
          · push Not at hextra
            obtain ⟨hcl₀_nX, hll_opp_nX⟩ := hextra
            let aF : Fin n → StarProdVert 2 n := fun j ↦ if j = j₀ then pCC else pLL 0 j
            let bF : Fin n → StarProdVert 2 n := fun j ↦ if j = j₀ then pCL j₀ else pLL 1 j
            have habF : ∀ j, aF j ≠ bF j := fun j ↦ by dsimp [aF, bF]; split_ifs <;> simp
            have hdisjF : ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≠ j₂ →
                Disjoint ({aF j₁, bF j₁} : Set (StarProdVert 2 n)) {aF j₂, bF j₂} := by
              intro j₁ j₂ hne; rw [Set.disjoint_left]; dsimp [aF, bF]
              split_ifs with h1 h2 h2
              · exact absurd (h1.trans h2.symm) hne
              · rintro _ (rfl | rfl) (h | h) <;> simp [h1 ▸ hne] at h
              · rintro _ (rfl | rfl) (h | h) <;> simp [h2 ▸ hne] at h
              · rintro _ (rfl | rfl) (h | h) <;> simp [hne] at h
            have hs_un : pLL (1 - i₀) j₀ ∉ X ∪ {pLC 0, pLC 1} := by simp [hll_opp_nX]
            refine not_dominatorWinsIn_of_pairBlock (G := G) aF bF habF hdisjF k
              (Set.disjoint_insert_right.mpr ⟨hll_opp_nX, hXY⟩)
              (fun j ↦ Or.inr ?_) (fun D hsub hDY hleD hpair hdomD ↦ ?_)
              (hall (pLL (1 - i₀) j₀) hs_un)
            · dsimp [aF, bF]; split_ifs with hj
              · exact ⟨hcc, hcl₀_nX⟩
              · exact ⟨fun hx ↦ hj (huniq 0 j hx), fun hx ↦ hj (huniq 1 j hx)⟩
            · have h0D : pLC 0 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
              have h1D : pLC 1 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
              have hoppD : pLL (1 - i₀) j₀ ∉ D := fun hD ↦ hDY.le_bot ⟨hD, Set.mem_insert _ _⟩
              have hno_i : ∀ i : Fin 2, pLC i ∉ D := fun i ↦ by fin_cases i <;> assumption
              have hcl₀D : pCL j₀ ∈ D := by
                obtain ⟨w, hwD, hwN⟩ :=
                  exists_mem_closedNeighborSet_of_dom hdomD (pLL (1 - i₀) j₀)
                rw [closedNeighborSet_pLL] at hwN
                rcases hwN with rfl | rfl | rfl
                exacts [absurd hwD hoppD, hwD, absurd hwD (hno_i (1 - i₀))]
              have hccD : pCC ∉ D := fun hcD ↦ hpair j₀ (by simp [aF, bF, hcD, hcl₀D])
              obtain ⟨w, hwD, hwN⟩ := exists_mem_closedNeighborSet_of_dom hdomD (pLC (1 - i₀))
              rw [closedNeighborSet_pLC] at hwN
              rcases hwN with rfl | rfl | ⟨j₁, rfl⟩
              · exact hno_i (1 - i₀) hwD
              · exact hccD hwD
              · have hne01 : j₀ ≠ j₁ := fun h ↦ hoppD (h ▸ hwD)
                have hnot : ¬ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)) ⊆ D :=
                  fun hs ↦ h0D (hs (by simp))
                have hsum := sum_fin_ge_add_two_of_two_le_ne
                  (one_le_starColCard_leaf_of_not_center_sub hdomD hnot) hne01
                  (two_le_starColCard_of_pLL_or_not_pCL hdomD h0D h1D (Or.inl ⟨i₀, hsub hij₀⟩))
                  (two_le_starColCard_of_pLL_or_not_pCL hdomD h0D h1D (Or.inl ⟨1 - i₀, hwD⟩))
                rw [ncard_eq_starColCard_sum] at hleD; omega
        · push Not at hone_ll
          have hdisj_ll : ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≠ j₂ →
              Disjoint ({pLL 0 j₁, pLL 1 j₁} : Set (StarProdVert 2 n))
                {pLL 0 j₂, pLL 1 j₂} := by
            intro j₁ j₂ hne; rw [Set.disjoint_left]
            rintro _ (rfl | rfl) (h | h) <;> simp [hne] at h
          refine not_dominatorWinsIn_of_pairBlock (G := G)
            (fun j : Fin n ↦ pLL 0 j) (fun j : Fin n ↦ pLL 1 j) (fun _ ↦ by simp) hdisj_ll k
            (Set.disjoint_insert_right.mpr ⟨hcc, hXY⟩)
            (fun j ↦ Or.inr ⟨hone_ll 0 j, hone_ll 1 j⟩)
            (fun D _ hDY hleD hpair hdomD ↦ ?_)
            (hall pCC (by simp [hcc]))
          have hccD : pCC ∉ D := fun hD ↦ hDY.le_bot ⟨hD, Set.mem_insert _ _⟩
          have h0D : pLC 0 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
          have h1D : pLC 1 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, by simp⟩
          obtain ⟨w₀, hw₀D, hw₀N⟩ := exists_mem_closedNeighborSet_of_dom hdomD (pLC 0)
          obtain ⟨w₁, hw₁D, hw₁N⟩ := exists_mem_closedNeighborSet_of_dom hdomD (pLC 1)
          rw [closedNeighborSet_pLC] at hw₀N hw₁N
          rcases hw₀N with rfl | rfl | ⟨j₀, rfl⟩
          · exact h0D hw₀D
          · exact hccD hw₀D
          · rcases hw₁N with rfl | rfl | ⟨j₁, rfl⟩
            · exact h1D hw₁D
            · exact hccD hw₁D
            · have hne01 : j₀ ≠ j₁ := fun h ↦ hpair j₀ ⟨hw₀D, h ▸ hw₁D⟩
              have hnot : ¬ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)) ⊆ D :=
                fun hs ↦ h0D (hs (by simp))
              have hsum := sum_fin_ge_add_two_of_two_le_ne
                (one_le_starColCard_leaf_of_not_center_sub hdomD hnot) hne01
                (two_le_starColCard_of_pLL_or_not_pCL hdomD h0D h1D (Or.inl ⟨0, hw₀D⟩))
                (two_le_starColCard_of_pLL_or_not_pCL hdomD h0D h1D (Or.inl ⟨1, hw₁D⟩))
              rw [ncard_eq_starColCard_sum] at hleD; omega

/-- On $K_{1,2} \mathbin{\square} K_{1,n}$ ($n \ge 3$), Dominator cannot win the D-game in `n + 1`
moves. -/
lemma not_dominatorWinsIn_starProd_two {n : ℕ} (hn : 3 ≤ n) :
    ¬ (starProdGraph 2 n).DominatorWinsIn (n + 1) ∅ ∅ := by
  classical
  let G := starProdGraph 2 n
  have hopen_non0 : ∀ d₁ : StarProdVert 2 n, d₁ ≠ pLC 0 → d₁ ≠ pLC 1 →
      (d₁ = pCC ∨ (∃ j₁, d₁ = pCL j₁) ∨ (∃ j₁, d₁ = pLL 0 j₁)) →
      ¬ G.StallerTurnDomWinsIn n (insert d₁ ∅) ∅ := by
    intro d₁ hd₁_0 hd₁_1 hcases hturn1
    have hsingX : (insert d₁ ∅ : Set (StarProdVert 2 n)) = {d₁} := by ext; simp
    rw [hsingX] at hturn1
    have hndom1 : ¬ G.IsDominatingSet {d₁} := fun hdom ↦ by
      have := ncard_ge_add_one_of_not_pLC (by simp [hd₁_0.symm]) (by simp [hd₁_1.symm]) hdom
      rw [Set.ncard_singleton] at this; omega
    rw [stallerTurnDomWinsIn_iff] at hturn1
    rcases hturn1 with h1 | ⟨_, _, hall1⟩
    · exact hndom1 h1
    · have hdom1 := hall1 (pLC 1) (by simp [hd₁_1.symm])
      have hsingY : (insert (pLC 1) ∅ : Set (StarProdVert 2 n)) = {pLC 1} := by ext; simp
      rw [hsingY] at hdom1
      obtain ⟨k1, hk1⟩ : ∃ k1, n = k1 + 1 := ⟨n - 1, by omega⟩
      have hdom1' : G.DominatorWinsIn (k1 + 1) {d₁} {pLC 1} := hk1 ▸ hdom1
      rw [dominatorWinsIn_succ] at hdom1'
      rcases hdom1' with h1 | ⟨_, d₂, hd₂, hturn2⟩
      · exact hndom1 h1
      · have hd₂_1 : d₂ ≠ pLC 1 := fun h ↦ hd₂ (Or.inr (by simp [h]))
        have hd₂_d1 : d₂ ≠ d₁ := fun h ↦ hd₂ (Or.inl (by simp [h]))
        have hXY2 : Disjoint (insert d₂ ({d₁} : Set (StarProdVert 2 n))) {pLC 1} :=
          Set.disjoint_insert_left.mpr ⟨by simp [hd₂_1],
            Set.disjoint_singleton_left.mpr (by simp [hd₁_1])⟩
        have hcard2 : (insert d₂ ({d₁} : Set (StarProdVert 2 n))).ncard = 2 := by
          rw [Set.ncard_insert_of_notMem (by simp [hd₂_d1]), Set.ncard_singleton]
        by_cases hd₂_0 : d₂ = pLC 0
        · subst hd₂_0
          rcases hcases with rfl | ⟨j₁, rfl⟩ | ⟨j₁, rfl⟩
          · exact not_stallerTurnDomWinsIn_of_two_center (c₃ := pLC 1) hXY2
              (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) (by simp) (by simp) rfl rfl
              (by simp) (by omega) hturn2
          · have hcard_er : ((Finset.univ : Finset (Fin n)).erase j₁).card = k1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_fin]; omega
            refine not_dominatorWinsIn_row0_ind (Finset.univ.erase j₁) hXY2 ?_
              (Set.mem_insert _ _) (by omega) ?_ (hcard_er ▸ hturn2)
            · rintro v (rfl | rfl) <;> simp
            · intro j hj
              have hne := (Finset.mem_erase.mp hj).1
              exact ⟨by simp [hne], by simp⟩
          · rw [stallerTurnDomWinsIn_iff] at hturn2
            rcases hturn2 with hdomX2 | ⟨_, ⟨s₂, hs₂⟩, hall2⟩
            · obtain ⟨w, hwD, hwN⟩ := exists_mem_closedNeighborSet_of_dom hdomX2 (pLL 1 j₁)
              rw [closedNeighborSet_pLL] at hwN
              rcases hwD with rfl | hwD'
              · simp at hwN
              · rw [Set.mem_singleton_iff.mp hwD'] at hwN; simp at hwN
            · obtain ⟨D, hsub, hDY, hdomD, hle⟩ :=
                exists_isDominatingSet_disjoint_of_dominatorWinsIn
                  (Set.disjoint_insert_right.mpr ⟨fun hx ↦ hs₂ (Or.inl hx), hXY2⟩) (hall2 s₂ hs₂)
              have h1D : pLC 1 ∉ D := fun hD ↦ hDY.le_bot ⟨hD, Set.mem_insert_of_mem _ rfl⟩
              have hnot : ¬ ({pCC, pLC 0, pLC 1} : Set (StarProdVert 2 n)) ⊆ D :=
                fun hs ↦ h1D (hs (by simp))
              obtain ⟨w, hwD, hwN⟩ := exists_mem_closedNeighborSet_of_dom hdomD (pLL 1 j₁)
              rw [closedNeighborSet_pLL] at hwN
              have h2 : 2 ≤ starColCard D (.inr j₁) := by
                rcases hwN with rfl | rfl | rfl
                · exact two_le_starColCard_of_mem_ne (hsub (Set.mem_insert_of_mem _ rfl)) hwD
                    (by simp) rfl rfl
                · exact two_le_starColCard_of_mem_ne (hsub (Set.mem_insert_of_mem _ rfl)) hwD
                    (by simp) rfl rfl
                · exact absurd hwD h1D
              have hc : 1 ≤ starColCard D (.inl 0) :=
                one_le_starColCard_of_mem (hsub (Set.mem_insert _ _))
              have hsum := sum_fin_ge_add_one_of_two_le
                (one_le_starColCard_leaf_of_not_center_sub hdomD hnot) h2
              rw [ncard_eq_starColCard_sum] at hle; omega
        · have h0_n2 : pLC 0 ∉ (insert d₂ ({d₁} : Set (StarProdVert 2 n))) := by
            rintro (h | h) <;> [exact hd₂_0 h.symm; exact hd₁_0 (Set.mem_singleton_iff.mp h).symm]
          have h1_n2 : pLC 1 ∉ (insert d₂ ({d₁} : Set (StarProdVert 2 n))) := by
            rintro (h | h) <;> [exact hd₂_1 h.symm; exact hd₁_1 (Set.mem_singleton_iff.mp h).symm]
          have hndom2 : ¬ G.IsDominatingSet (insert d₂ {d₁}) := fun hdom ↦ by
            have := ncard_ge_add_one_of_not_pLC h0_n2 h1_n2 hdom
            omega
          rw [stallerTurnDomWinsIn_iff] at hturn2
          rcases hturn2 with h2 | ⟨_, _, hall2⟩
          · exact hndom2 h2
          · have hdom2 := hall2 (pLC 0) (fun hm ↦ hm.elim h0_n2 (by simp))
            obtain ⟨k2, hk2⟩ : ∃ k2, k1 = k2 + 1 := ⟨k1 - 1, by omega⟩
            have hdom2' : G.DominatorWinsIn (k2 + 1) (insert d₂ {d₁}) {pLC 0, pLC 1} :=
              hk2 ▸ hdom2
            rw [dominatorWinsIn_succ] at hdom2'
            rcases hdom2' with h2 | ⟨_, d₃, hd₃, hturn3⟩
            · exact hndom2 h2
            · have hXY3 : Disjoint (insert d₃ (insert d₂ {d₁})) {pLC 0, pLC 1} :=
                Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd₃ (Or.inr hm),
                  Set.disjoint_insert_right.mpr ⟨h0_n2, hXY2⟩⟩
              have hcard3 : (insert d₃ (insert d₂ ({d₁} : Set (StarProdVert 2 n)))).ncard ≤ 3 :=
                (Set.ncard_insert_le d₃ (insert d₂ {d₁})).trans (by omega)
              exact not_stallerTurnDomWinsIn_two_pLC hn (by omega) hXY3 hcard3 (by omega) hturn3
  intro hwin
  rw [dominatorWinsIn_succ] at hwin
  rcases hwin with h0 | ⟨_, d₁, _, hturn1⟩
  · rw [G.isDominatingSet_empty_iff] at h0; exact not_isEmpty_of_nonempty _ h0
  · rcases starProdVert_cases d₁ with rfl | ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ | ⟨i₁, j₁, rfl⟩
    · exact hopen_non0 pCC (by simp) (by simp) (Or.inl rfl) hturn1
    · fin_cases i₁
      · have hturn0 : G.StallerTurnDomWinsIn (Finset.univ : Finset (Fin n)).card {pLC 0} ∅ := by
          simpa using hturn1
        exact not_dominatorWinsIn_row0_ind Finset.univ (X := {pLC 0}) (Y := ∅)
          (by simp) (by rintro _ rfl; simp) (Set.mem_singleton _) (by simp [Nat.add_comm])
          (fun _ _ ↦ ⟨by simp, by simp⟩) hturn0
      · have hiso := ((starTwoSwapRowIso n).stallerTurnDomWinsIn_image_iff n
          (insert (pLC 1) ∅) ∅).mpr hturn1
        rw [Set.image_insert_eq, starTwoSwapRowIso_pLC, Set.image_empty] at hiso
        have hturn0 : G.StallerTurnDomWinsIn (Finset.univ : Finset (Fin n)).card {pLC 0} ∅ := by
          simpa using hiso
        exact not_dominatorWinsIn_row0_ind Finset.univ (X := {pLC 0}) (Y := ∅)
          (by simp) (by rintro _ rfl; simp) (Set.mem_singleton _) (by simp [Nat.add_comm])
          (fun _ _ ↦ ⟨by simp, by simp⟩) hturn0
    · exact hopen_non0 (pCL j₁) (by simp) (by simp) (Or.inr (Or.inl ⟨j₁, rfl⟩)) hturn1
    · fin_cases i₁
      · exact hopen_non0 (pLL 0 j₁) (by simp) (by simp) (Or.inr (Or.inr ⟨j₁, rfl⟩)) hturn1
      · have hiso := ((starTwoSwapRowIso n).stallerTurnDomWinsIn_image_iff n
          (insert (pLL 1 j₁) ∅) ∅).mpr hturn1
        have himg : (starTwoSwapRowIso n '' (insert (pLL 1 j₁) ∅ : Set (StarProdVert 2 n))) =
            insert (pLL 0 j₁) ∅ := by
          rw [Set.image_insert_eq, starTwoSwapRowIso_pLL, Set.image_empty]; rfl
        rw [himg, Set.image_empty] at hiso
        exact hopen_non0 (pLL 0 j₁) (by simp) (by simp) (Or.inr (Or.inr ⟨j₁, rfl⟩)) hiso

/-- Exact D-game Dominator Maker–Breaker domination number on $K_{1,2} \mathbin{\square} K_{1,n}$
for $n \ge 3$: $\gamma_{\mathrm{MB}}(K_{1,2} \mathbin{\square} K_{1,n}) = n + 2$. -/
theorem mbdNumber_star_two_boxProd {n : ℕ} (hn : 3 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin 2) □
      completeBipartiteGraph (Fin 1) (Fin n)).mbdNumber = n + 2 := by
  have hcast : ((n : ℕ∞) + 2) = ((n + 2 : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast, SimpleGraph.mbdNumber_eq_natCast_iff]
  refine ⟨dominatorWinsIn_starProd_two, fun k hlt hwin ↦ ?_⟩
  exact not_dominatorWinsIn_starProd_two hn (hwin.mono_steps (by omega))

/-- Exact D-game Dominator Maker–Breaker domination number on $P_3 \mathbin{\square} K_{1,n}$
for $n \ge 3$: $\gamma_{\mathrm{MB}}(P_3 \mathbin{\square} K_{1,n}) = n + 2$. -/
theorem mbdNumber_pathGraph_three_boxProd_star {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph 3 □ completeBipartiteGraph (Fin 1) (Fin n)).mbdNumber = n + 2 := by
  rw [← (starBoxProdCongrIso starTwoIsoPathThree Iso.refl).mbdNumber_eq]
  exact mbdNumber_star_two_boxProd hn

/-- Combined Maker–Breaker domination numbers on $P_3 \mathbin{\square} K_{1,n}$ for $n \ge 3$:
both $\gamma_{\mathrm{MB}}(P_3 \mathbin{\square} K_{1,n})$ and
$\gamma_{\mathrm{SMB}}'(P_3 \mathbin{\square} K_{1,n})$ equal $n + 2$. -/
theorem mbd_pathGraph_three_boxProd_star {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph 3 □ completeBipartiteGraph (Fin 1) (Fin n)).mbdNumber = n + 2 ∧
      (pathGraph 3 □ completeBipartiteGraph (Fin 1) (Fin n)).smbdSecondNumber = n + 2 :=
  ⟨mbdNumber_pathGraph_three_boxProd_star hn, smbdSecondNumber_pathGraph_three_boxProd_star hn⟩

end Papers.arxiv_2310_04103
