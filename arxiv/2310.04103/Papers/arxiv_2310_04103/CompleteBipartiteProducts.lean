module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, "Maker-Breaker
   domination game on Cartesian products of graphs", arXiv:2310.04103,
   https://arxiv.org/abs/2310.04103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04103.StarProductsLarge
public import Papers.arxiv_2310_04103.GridGraphs

/-!
# Star-Product Outcome Classification and Exact $K_{1,m} \mathbin{\square} K_{1,3}$ Numbers

This module completes the formalization of Section 4 ("Products of complete bipartite graphs") of
Pakanun Dokyeesun, *Maker-Breaker domination game on Cartesian products of graphs*
(`arXiv:2310.04103v3`), proved under standard Lean axioms on Mathlib's `completeBipartiteGraph` and
Cartesian product (`□`) carriers.

Building on the complete bipartite outcomes and strategy engines in `StarProductStrategies.lean`
and the $m, n \ge 4$ / S-game / $P_3 \mathbin{\square} K_{1,n}$ bounds in `StarProductsLarge.lean`,
we prove the tight D-game bounds on $K_{1,m} \mathbin{\square} K_{1,3}$ for $m \ge 3$, establish
the sharp Theorem 4.5 formula for $\gamma_{\mathrm{SMB}}(K_{1,m} \mathbin{\square} K_{1,n})$
together with its discrepancy witness at $(m, n) = (4, 3)$, and assemble the complete outcome
classification of $K_{1,m} \mathbin{\square} K_{1,n}$ for $2 \le m \le n$ (Theorem 4.3).

## Main declarations

- **Exact D-game Staller numbers on $K_{1,m} \mathbin{\square} K_{1,n}$ ($m \ge n \ge 3$)**:
  - `Papers.«arxiv-2310.04103».smbdNumber_star_three_three`
  - `Papers.«arxiv-2310.04103».smbdNumber_star_boxProd`
  - `Papers.«arxiv-2310.04103».smbdNumber_star_four_three_eq_six`,
    `Papers.«arxiv-2310.04103».smbdNumber_star_four_three_ne_five`,
    `Papers.«arxiv-2310.04103».not_forall_smbdNumber_star_boxProd_eq_five`
- **Complete outcome classification of $K_{1,m} \mathbin{\square} K_{1,n}$ ($2 \le m \le n$)**:
  - `Papers.«arxiv-2310.04103».mbdOutcome_star_boxProd_two_two`,
    `Papers.«arxiv-2310.04103».mbdOutcome_star_boxProd_two_right`,
    `Papers.«arxiv-2310.04103».mbdOutcome_star_boxProd_of_three_le`,
    `Papers.«arxiv-2310.04103».mbdOutcome_star_boxProd`

## Source correspondence

- `main.tex`, Section 4 (`\label{sec: product-bipart}`):
  - Theorem 4.3 (`\label{prop:out_star}`, line 1755): `mbdOutcome_star_boxProd_two_two`,
    `mbdOutcome_star_boxProd_two_right`, `mbdOutcome_star_boxProd_of_three_le`,
    `mbdOutcome_star_boxProd`.
  - Theorem 4.5 (line 2130, D-game invariant; S-game proved in `StarProductsLarge.lean` as
    `smbdSecondNumber_star_boxProd`): `smbdNumber_star_three_three`, `smbdNumber_star_boxProd`,
    `smbdNumber_star_four_three_eq_six`, `smbdNumber_star_four_three_ne_five`,
    `not_forall_smbdNumber_star_boxProd_eq_five`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04103

open SimpleGraph

/-! ### 1. Exact D-Game Staller Number on $K_{1,m} \mathbin{\square} K_{1,3}$ ($m \ge 3$) -/

/-- On $K_{1,m} \mathbin{\square} K_{1,3}$ with $m \ge 3$, Staller wins the D-game in `m + 2`
moves. -/
private lemma stallerWinsIn_dgame_starProd_three_right {m : ℕ} (hm : 3 ≤ m) :
    (starProdGraph m 3).DominatorTurnStallerWinsIn (m + 2) ∅ ∅ := by
  let G := starProdGraph m 3
  have hndom0 : ¬ G.IsDominatingSet ∅ := by
    rw [G.isDominatingSet_empty_iff]; exact not_isEmpty_of_nonempty _
  rw [dominatorTurnStallerWinsIn_iff]
  refine Or.inr ⟨hndom0, ⟨pCC, by simp⟩, fun d₁ _ ↦ ?_⟩
  have hndom1 : ¬ G.IsDominatingSet {d₁} :=
    starProdGraph_not_isDominatingSet_singleton hm (by omega) d₁
  have hd1' : (insert d₁ ∅ : Set (StarProdVert m 3)) = {d₁} := by ext; simp
  rw [hd1']
  have hcol_finish : ∀ {j₀ jStar : Fin 3}, jStar ≠ j₀ →
      ∀ {d₂ : StarProdVert m 3}, d₂ ≠ d₁ → d₂ ≠ pCL j₀ → d₂ ≠ pCL jStar → d₁ ≠ pCL jStar →
      d₁ ≠ pCL j₀ →
      ¬ G.IsDominatingSet (insert d₂ ({d₁} : Set (StarProdVert m 3))) →
      (∃ iW : Fin m, pLC iW ∉ insert d₂ ({d₁} : Set (StarProdVert m 3))) →
      (∀ d₃ : StarProdVert m 3, ∃ iStar : Fin m,
        d₁ ≠ pLC iStar ∧ d₁ ≠ pLL iStar j₀ ∧ d₁ ≠ pLL iStar jStar ∧
        d₂ ≠ pLC iStar ∧ d₂ ≠ pLL iStar j₀ ∧ d₂ ≠ pLL iStar jStar ∧
        d₃ ≠ pLC iStar ∧ d₃ ≠ pLL iStar j₀ ∧ d₃ ≠ pLL iStar jStar ∧
        ¬ G.IsDominatingSet (insert d₃ (insert d₂ ({d₁} : Set (StarProdVert m 3))))) →
      G.StallerWinsIn (m + 1) (insert d₂ ({d₁} : Set (StarProdVert m 3))) (insert (pCL j₀) ∅) := by
    intro j₀ jStar hjS d₂ hd21 hd2s1 hd2jS hd1jS hd1j₀ hndom2 ⟨iW, hiW⟩ hrow
    refine StallerWinsIn.mono_steps (by omega : 3 ≤ m + 1) ?_
    rw [stallerWinsIn_succ]
    refine Or.inr ⟨hndom2, pCL jStar, by
      rintro ((rfl | h) | h)
      · exact hd2jS rfl
      · exact hd1jS (Set.mem_singleton_iff.mp h).symm
      · exact hjS (pCL_inj_iff.mp
          (Set.mem_insert_iff.mp h |>.resolve_right (Set.notMem_empty _))),
      Or.inr ⟨hndom2, ⟨pLC iW, by
          rintro (hx | h)
          · exact hiW hx
          · rcases h with h3 | h4
            · exact pLC_ne_pCL _ _ h3
            · exact pLC_ne_pCL _ _ (Set.mem_insert_iff.mp h4 |>.resolve_right
                (Set.notMem_empty _))⟩,
        fun d₃ hd₃ ↦ ?_⟩⟩
    obtain ⟨iStar, h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c, hndom3⟩ := hrow d₃
    have hXY3 : Disjoint (insert d₃ (insert d₂ {d₁}))
        (insert (pCL jStar) (insert (pCL j₀) (∅ : Set (StarProdVert m 3)))) := by
      rw [Set.disjoint_insert_left]
      refine ⟨fun hm ↦ hd₃ (Or.inr hm), Set.disjoint_insert_right.mpr ⟨?_, ?_⟩⟩
      · rintro (rfl | h)
        · exact hd2jS rfl
        · exact hd1jS (Set.mem_singleton_iff.mp h).symm
      · rw [Set.disjoint_insert_left]
        refine ⟨fun hm ↦ ?_, ?_⟩
        · rcases hm with rfl | hm; exacts [hd2s1 rfl, hm]
        · rw [Set.disjoint_singleton_left]
          rintro (rfl | h); exacts [hd1j₀ rfl, h]
    refine stallerWinsIn_two_of_double_threat hXY3 hndom3 (s := pLC iStar)
      (u₁ := pLL iStar j₀) (u₂ := pLL iStar jStar)
      (d₁ := pLL iStar j₀) (d₂ := pLL iStar jStar) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ((rfl | rfl | h) | h3 | h4)
      · exact h3a rfl
      · exact h2a rfl
      · exact h1a (Set.mem_singleton_iff.mp h).symm
      · exact pLC_ne_pCL _ _ h3
      · exact pLC_ne_pCL _ _ (Set.mem_insert_iff.mp h4 |>.resolve_right (Set.notMem_empty _))
    · exact fun h ↦ hjS (pLL_inj_iff.mp h).2.symm
    · rintro ((rfl | rfl | h) | h3 | h4 | h5)
      · exact h3b rfl
      · exact h2b rfl
      · exact h1b (Set.mem_singleton_iff.mp h).symm
      · exact pLC_ne_pLL _ _ _ h3.symm
      · exact pCL_ne_pLL _ _ _ h4.symm
      · exact pCL_ne_pLL _ _ _ (Set.mem_insert_iff.mp h5 |>.resolve_right (Set.notMem_empty _)).symm
    · rintro ((rfl | rfl | h) | h3 | h4 | h5)
      · exact h3c rfl
      · exact h2c rfl
      · exact h1c (Set.mem_singleton_iff.mp h).symm
      · exact pLC_ne_pLL _ _ _ h3.symm
      · exact pCL_ne_pLL _ _ _ h4.symm
      · exact pCL_ne_pLL _ _ _ (Set.mem_insert_iff.mp h5 |>.resolve_right (Set.notMem_empty _)).symm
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
  have hndom2_of : ∀ (a b : StarProdVert m 3),
      ¬ G.IsDominatingSet (insert a {b}) := by
    intro a b
    obtain ⟨iW, hi1, hi2⟩ := exists_ne_ne_fin hm (starRowOf (by omega) a) (starRowOf (by omega) b)
    obtain ⟨jW, hj1, hj2⟩ := exists_ne_ne_fin (by omega : 3 ≤ 3)
      (starColOf (by omega) a) (starColOf (by omega) b)
    exact not_isDominatingSet_two_starProd
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hi1 hj1)
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hi2 hj2)
  have hndom3_of_pLC_col : ∀ (a b c : StarProdVert m 3) (iStar : Fin m) (jStar : Fin 3),
      (∀ y, a ≠ (.inr iStar, y)) → (∀ y, b ≠ (.inr iStar, y)) → c = pCL jStar →
      (a = pCC → ¬ G.IsDominatingSet ({a, b, c} : Set (StarProdVert m 3))) →
      (b = pCC → ¬ G.IsDominatingSet ({a, b, c} : Set (StarProdVert m 3))) →
      ¬ G.IsDominatingSet ({a, b, c} : Set (StarProdVert m 3)) := by
    intro a b c iStar jStar ha hb hc hca hcb hdom
    subst hc
    by_cases hpcc : a = pCC ∨ b = pCC
    · exact hpcc.elim (fun h ↦ hca h hdom) (fun h ↦ hcb h hdom)
    · push Not at hpcc
      obtain ⟨w, hw, hadj⟩ := hdom (pLC iStar) (by
        rintro (rfl | rfl | hmem)
        · exact ha (.inl 0) rfl
        · exact hb (.inl 0) rfl
        · exact pLC_ne_pCL _ _ (Set.mem_singleton_iff.mp hmem))
      rcases hw with haw | hbw | hmem
      · have hmem' : a ∈ G.closedNeighborSet (pLC iStar) := haw ▸ Or.inr hadj
        rw [closedNeighborSet_pLC] at hmem'
        rcases hmem' with h1 | h2 | ⟨j, h3⟩
        · exact ha (.inl 0) h1
        · exact hpcc.1 h2
        · exact ha (.inr j) h3.symm
      · have hmem' : b ∈ G.closedNeighborSet (pLC iStar) := hbw ▸ Or.inr hadj
        rw [closedNeighborSet_pLC] at hmem'
        rcases hmem' with h1 | h2 | ⟨j, h3⟩
        · exact hb (.inl 0) h1
        · exact hpcc.2 h2
        · exact hb (.inr j) h3.symm
      · rw [Set.mem_singleton_iff.mp hmem] at hadj
        dsimp [G] at hadj
        rw [starProdGraph_def, boxProd_adj] at hadj
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [starGraph_def] at h1 h2
  rcases starProdVert_cases d₁ with rfl | ⟨iBad1, rfl⟩ | ⟨jBad1, rfl⟩ | ⟨iBad1, jBad1, rfl⟩
  · -- Case 1: `d₁ = pCC`
    rw [stallerWinsIn_succ]
    refine Or.inr ⟨hndom1, pCL 0, by simp, Or.inr ⟨hndom1, ⟨pCL 1, by simp⟩, fun d₂ hd₂ ↦ ?_⟩⟩
    have hd2_cc : d₂ ≠ pCC := fun h ↦ hd₂ (Or.inl (by simp [h]))
    have hd2_0 : d₂ ≠ pCL 0 := fun h ↦ hd₂ (Or.inr (by simp [h]))
    obtain ⟨jStar, hjS_0, hjS_2⟩ : ∃ jStar : Fin 3, jStar ≠ 0 ∧ d₂ ≠ pCL jStar :=
      if h1 : d₂ = pCL 1 then ⟨2, by decide, by simp [h1]⟩ else ⟨1, by decide, h1⟩
    obtain ⟨iW, hiW⟩ := exists_ne_fin (by omega : 2 ≤ m) (starRowOf (by omega) d₂)
    refine hcol_finish hjS_0 hd2_cc hd2_0 hjS_2 (by simp) (by simp) (hndom2_of d₂ pCC)
      ⟨iW, by
        rintro (rfl | h)
        · exact starProd_ne_row (by omega) hiW (.inl 0) rfl
        · simp at h⟩
      (fun d₃ ↦ ?_)
    obtain ⟨iStar, hiS_2, hiS_3⟩ := exists_ne_ne_fin hm
      (starRowOf (by omega) d₂) (starRowOf (by omega) d₃)
    obtain ⟨j3, hj3_2, hj3_3⟩ := exists_ne_ne_fin (by omega : 3 ≤ 3)
      (starColOf (by omega) d₂) (starColOf (by omega) d₃)
    have hd2_no := starProd_ne_row (by omega) (n := 3) hiS_2
    have hd3_no := starProd_ne_row (by omega) (n := 3) hiS_3
    refine ⟨iStar, by simp, by simp, by simp, hd2_no _, hd2_no _, hd2_no _,
      hd3_no _, hd3_no _, hd3_no _, ?_⟩
    exact not_isDominatingSet_three_starProd
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hiS_3 hj3_3)
      (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hiS_2 hj3_2)
      (by simp [closedNeighborSet_pLL])
  · -- Case 2: `d₁ = pLC iBad1`
    obtain ⟨i₀, hi₀⟩ := exists_ne_fin (by omega : 2 ≤ m) iBad1
    obtain ⟨i₁, hi₁_bad, hi₁_0⟩ := exists_ne_ne_fin hm iBad1 i₀
    rw [stallerWinsIn_succ]
    refine Or.inr ⟨hndom1, pLC i₀, by simp [hi₀], Or.inr ⟨hndom1, ⟨pCC, by simp⟩, fun d₂ hd₂ ↦ ?_⟩⟩
    have hd2_1 : d₂ ≠ pLC iBad1 := fun h ↦ hd₂ (Or.inl (by simp [h]))
    by_cases hd2_i1 : d₂ = pLC i₁
    · subst hd2_i1
      refine StallerWinsIn.mono_steps (by omega : 4 ≤ m + 1) ?_
      have hfc := stallerWinsIn_of_forcing_chain (G := G)
        (sF := fun j : Fin 3 ↦ pLL i₀ j) (fF := fun j : Fin 3 ↦ pCL j)
        (uF := fun j : Fin 3 ↦ pLL i₀ j) (finS := pCC) (center := pLC i₀)
        (fun a b h ↦ pCL_inj_iff.mp h) (fun _ _ h ↦ pCL_ne_pLL _ _ _ h.symm)
        (fun _ h ↦ pCC_ne_pCL _ h)
        (fun j v hv ↦ by
          rw [closedNeighborSet_pLL] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · refine Or.inr ⟨by rw [closedNeighborSet_pLC]; exact Set.mem_insert _ _, ?_⟩
            rintro (⟨k, h⟩ | h)
            · exact pLC_ne_pLL _ _ _ h.symm
            · exact pCC_ne_pLC _ (Set.mem_singleton_iff.mp h).symm)
        (fun v hv ↦ by
          rw [closedNeighborSet_pLC] at hv
          rcases hv with rfl | rfl | ⟨j, rfl⟩
          · refine Or.inr ⟨by rw [closedNeighborSet_pLC]; exact Set.mem_insert _ _, ?_⟩
            rintro (⟨k, h⟩ | h)
            · exact pLC_ne_pLL _ _ _ h.symm
            · exact pCC_ne_pLC _ (Set.mem_singleton_iff.mp h).symm
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨j, rfl⟩))
        (Finset.univ : Finset (Fin 3))
        (X := insert (pLC i₁) {pLC iBad1}) (Y := insert (pLC i₀) ∅)
        (by
          rw [Set.disjoint_insert_left]
          refine ⟨?_, by rw [Set.disjoint_singleton_left]; simp [hi₀.symm]⟩
          intro h
          rcases h with h1 | h2
          · exact hi₁_0 (pLC_inj_iff.mp h1)
          · exact Set.notMem_empty _ h2)
        (by simp)
        (fun v hv ↦ by
          rw [closedNeighborSet_pLC] at hv
          rcases hv.1 with rfl | rfl | ⟨j, rfl⟩
          · simp
          · exact absurd (Or.inr rfl) hv.2
          · exact absurd (Or.inl ⟨j, rfl⟩) hv.2)
        (fun i hi ↦ absurd (Finset.mem_univ i) hi)
        (fun j _ ↦ ⟨by simp [hi₁_0.symm], by
          rintro ((h1 | h2) | h3 | h4)
          · exact pLC_ne_pCL _ _ h1.symm
          · exact pLC_ne_pCL _ _ (Set.mem_singleton_iff.mp h2).symm
          · exact pLC_ne_pCL _ _ h3.symm
          · exact h4⟩)
      simpa using hfc
    · have hXY2 : Disjoint (insert d₂ {pLC iBad1})
          (insert (pLC i₀) (∅ : Set (StarProdVert m 3))) := by
        rw [Set.disjoint_insert_left]
        exact ⟨fun hm ↦ hd₂ (Or.inr hm), by rw [Set.disjoint_singleton_left]; simp [hi₀.symm]⟩
      refine StallerWinsIn.mono_steps (by omega : 3 ≤ m + 1) ?_
      rw [stallerWinsIn_succ]
      refine Or.inr ⟨hndom2_of d₂ (pLC iBad1), pLC i₁, by
        rintro ((rfl | h) | h)
        · exact hd2_i1 rfl
        · exact hi₁_bad (pLC_inj_iff.mp h)
        · exact hi₁_0 (pLC_inj_iff.mp
            (Set.mem_insert_iff.mp h |>.resolve_right (Set.notMem_empty _))),
        Or.inr ⟨hndom2_of d₂ (pLC iBad1),
          ⟨if d₂ = pCC then pCL 0 else pCC, by
            split_ifs with hdc
            · rintro ((h1 | h2) | h3 | h4)
              · simp [hdc] at h1
              · simp at h2
              · simp at h3
              · simp at h4
            · rintro ((h1 | h2) | h3 | h4)
              · exact hdc h1.symm
              · simp at h2
              · simp at h3
              · simp at h4⟩,
          fun d₃ hd₃ ↦ ?_⟩⟩
      obtain ⟨jStar, hjS_2, hjS_3⟩ := exists_ne_ne_fin (by omega : 3 ≤ 3)
        (starColOf (by omega) d₂) (starColOf (by omega) d₃)
      have hd2_no := starProd_ne_col (by omega) (m := m) hjS_2
      have hd3_no := starProd_ne_col (by omega) (m := m) hjS_3
      have hXY3 : Disjoint (insert d₃ (insert d₂ {pLC iBad1}))
          (insert (pLC i₁) (insert (pLC i₀) (∅ : Set (StarProdVert m 3)))) := by
        rw [Set.disjoint_insert_left]
        refine ⟨fun hm ↦ hd₃ (Or.inr hm), Set.disjoint_insert_right.mpr ⟨?_, hXY2⟩⟩
        rintro (rfl | h)
        · exact hd2_i1 rfl
        · exact hi₁_bad (pLC_inj_iff.mp (Set.mem_singleton_iff.mp h))
      have hndom3 : ¬ G.IsDominatingSet (insert d₃ (insert d₂ {pLC iBad1})) := by
        have hset : insert d₃ (insert d₂ ({pLC iBad1} : Set (StarProdVert m 3))) =
            {d₃, d₂, pLC iBad1} := rfl
        rw [hset]
        by_cases hpcc : d₂ = pCC ∨ d₃ = pCC
        · rcases hpcc with rfl | rfl
          · obtain ⟨i3, hi3_1, hi3_3⟩ := exists_ne_ne_fin hm iBad1 (starRowOf (by omega) d₃)
            exact not_isDominatingSet_three_starProd
              (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hi3_3 hjS_3)
              (by simp [closedNeighborSet_pLL])
              (by simp [closedNeighborSet_pLL, hi3_1.symm])
          · obtain ⟨i3, hi3_1, hi3_2⟩ := exists_ne_ne_fin hm iBad1 (starRowOf (by omega) d₂)
            exact not_isDominatingSet_three_starProd
              (by simp [closedNeighborSet_pLL])
              (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hi3_2 hjS_2)
              (by simp [closedNeighborSet_pLL, hi3_1.symm])
        · push Not at hpcc
          intro hdom
          obtain ⟨w, hw, hadj⟩ := hdom (pCL jStar) (by
            rintro (rfl | rfl | h)
            · exact hd3_no (.inl 0) rfl
            · exact hd2_no (.inl 0) rfl
            · simp at h)
          rcases hw with h_w | h_w | h_w
          · have hmem : d₃ ∈ G.closedNeighborSet (pCL jStar) := h_w ▸ Or.inr hadj
            rw [closedNeighborSet_pCL] at hmem
            rcases hmem with h1 | h2 | ⟨i, h3⟩
            · exact hd3_no (.inl 0) h1
            · exact hpcc.2 h2
            · exact hd3_no (.inr i) h3.symm
          · have hmem : d₂ ∈ G.closedNeighborSet (pCL jStar) := h_w ▸ Or.inr hadj
            rw [closedNeighborSet_pCL] at hmem
            rcases hmem with h1 | h2 | ⟨i, h3⟩
            · exact hd2_no (.inl 0) h1
            · exact hpcc.1 h2
            · exact hd2_no (.inr i) h3.symm
          · have hmem : pLC iBad1 ∈ G.closedNeighborSet (pCL jStar) :=
              Set.mem_singleton_iff.mp h_w ▸ Or.inr hadj
            rw [closedNeighborSet_pCL] at hmem
            simp at hmem
      refine stallerWinsIn_two_of_double_threat hXY3 hndom3 (s := pCL jStar)
        (u₁ := pLL i₀ jStar) (u₂ := pLL i₁ jStar) (d₁ := pLL i₀ jStar) (d₂ := pLL i₁ jStar)
        ?_ ?_ ?_ ?_ ?_ ?_
      · rintro ((h | h | h) | h | h)
        · exact hd3_no (.inl 0) h.symm
        · exact hd2_no (.inl 0) h.symm
        · simp at h
        · simp at h
        · simp at h
      · simp [hi₁_0.symm]
      · rintro ((h | h | h) | h | h | h)
        · exact hd3_no (.inr i₀) h.symm
        · exact hd2_no (.inr i₀) h.symm
        · simp at h
        · simp at h
        · simp at h
        · simp at h
      · rintro ((h | h | h) | h | h | h)
        · exact hd3_no (.inr i₁) h.symm
        · exact hd2_no (.inr i₁) h.symm
        · simp at h
        · simp at h
        · simp at h
        · simp at h
      · intro v hv; rw [closedNeighborSet_pLL] at hv
        rcases hv with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · intro v hv; rw [closedNeighborSet_pLL] at hv
        rcases hv with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · -- Case 3: `d₁ = pCL jBad1`
    obtain ⟨j₀, hj₀⟩ := exists_ne_fin (by omega : 2 ≤ 3) jBad1
    obtain ⟨j₁, hj₁_0, hj₁_bad⟩ := exists_ne_ne_fin (by omega : 3 ≤ 3) j₀ jBad1
    rw [stallerWinsIn_succ]
    refine Or.inr ⟨hndom1, pCL j₀, by simp [hj₀], Or.inr ⟨hndom1, ⟨pCC, by simp⟩, fun d₂ hd₂ ↦ ?_⟩⟩
    have hd2_1 : d₂ ≠ pCL jBad1 := fun h ↦ hd₂ (Or.inl (by simp [h]))
    have hd2_s1 : d₂ ≠ pCL j₀ := fun h ↦ hd₂ (Or.inr (by simp [h]))
    by_cases hd2_j1 : d₂ = pCL j₁
    · subst hd2_j1
      have hfc := stallerWinsIn_of_forcing_chain (G := G)
        (sF := fun i : Fin m ↦ pLL i j₀) (fF := fun i : Fin m ↦ pLC i)
        (uF := fun i : Fin m ↦ pLL i j₀) (finS := pCC) (center := pCL j₀)
        (fun a b h ↦ pLC_inj_iff.mp h) (fun _ _ h ↦ pLC_ne_pLL _ _ _ h.symm)
        (fun _ h ↦ pCC_ne_pLC _ h)
        (fun i v hv ↦ by
          rw [closedNeighborSet_pLL] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · refine Or.inr ⟨by rw [closedNeighborSet_pCL]; exact Set.mem_insert _ _, ?_⟩
            rintro (⟨k, h⟩ | h)
            · exact pCL_ne_pLL _ _ _ h.symm
            · exact pCC_ne_pCL _ (Set.mem_singleton_iff.mp h).symm
          · exact Or.inl (Or.inr rfl))
        (fun v hv ↦ by
          rw [closedNeighborSet_pCL] at hv
          rcases hv with rfl | rfl | ⟨i, rfl⟩
          · refine Or.inr ⟨by rw [closedNeighborSet_pCL]; exact Set.mem_insert _ _, ?_⟩
            rintro (⟨k, h⟩ | h)
            · exact pCL_ne_pLL _ _ _ h.symm
            · exact pCC_ne_pCL _ (Set.mem_singleton_iff.mp h).symm
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨i, rfl⟩))
        (Finset.univ : Finset (Fin m))
        (X := insert (pCL j₁) {pCL jBad1}) (Y := insert (pCL j₀) ∅)
        (by
          rw [Set.disjoint_insert_left]
          exact ⟨by simp [hj₁_0], by rw [Set.disjoint_singleton_left]; simp [hj₀.symm]⟩)
        (by simp)
        (fun v hv ↦ by
          rw [closedNeighborSet_pCL] at hv
          rcases hv.1 with rfl | rfl | ⟨i, rfl⟩
          · simp
          · exact absurd (Or.inr rfl) hv.2
          · exact absurd (Or.inl ⟨i, rfl⟩) hv.2)
        (fun i hi ↦ absurd (Finset.mem_univ i) hi)
        (fun i _ ↦ ⟨by simp [hj₁_0.symm], by
          rintro ((h1 | h2) | h3 | h4)
          · exact pLC_ne_pCL _ _ h1
          · exact pLC_ne_pCL _ _ (Set.mem_singleton_iff.mp h2)
          · exact pLC_ne_pCL _ _ h3
          · exact h4⟩)
      simpa using hfc
    · obtain ⟨iW, hiW⟩ := exists_ne_fin (by omega : 2 ≤ m) (starRowOf (by omega) d₂)
      refine hcol_finish hj₁_0 hd2_1 hd2_s1 hd2_j1 (by simp [hj₁_bad.symm]) (by simp [hj₀.symm])
        (hndom2_of d₂ (pCL jBad1))
        ⟨iW, by
          rintro (rfl | h)
          · exact starProd_ne_row (by omega) hiW (.inl 0) rfl
          · simp at h⟩
        (fun d₃ ↦ ?_)
      obtain ⟨iStar, hiS_2, hiS_3⟩ := exists_ne_ne_fin hm
        (starRowOf (by omega) d₂) (starRowOf (by omega) d₃)
      have hd2_no := starProd_ne_row (by omega) (n := 3) hiS_2
      have hd3_no := starProd_ne_row (by omega) (n := 3) hiS_3
      refine ⟨iStar, by simp, by simp, by simp, hd2_no _, hd2_no _, hd2_no _,
        hd3_no _, hd3_no _, hd3_no _, ?_⟩
      have hset : insert d₃ (insert d₂ ({pCL jBad1} : Set (StarProdVert m 3))) =
          {d₃, d₂, pCL jBad1} := rfl
      rw [hset]
      refine hndom3_of_pLC_col d₃ d₂ (pCL jBad1) iStar jBad1 hd3_no hd2_no rfl
        (fun h ↦ by
          subst h
          obtain ⟨j3, hj3_1, hj3_2⟩ := exists_ne_ne_fin (by omega : 3 ≤ 3) jBad1
            (starColOf (by omega) d₂)
          exact not_isDominatingSet_three_starProd
            (by simp [closedNeighborSet_pLL])
            (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hiS_2 hj3_2)
            (by simp [closedNeighborSet_pLL, hj3_1.symm]))
        (fun h ↦ by
          subst h
          obtain ⟨j3, hj3_1, hj3_3⟩ := exists_ne_ne_fin (by omega : 3 ≤ 3) jBad1
            (starColOf (by omega) d₃)
          exact not_isDominatingSet_three_starProd
            (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hiS_3 hj3_3)
            (by simp [closedNeighborSet_pLL])
            (by simp [closedNeighborSet_pLL, hj3_1.symm]))
  · -- Case 4: `d₁ = pLL iBad1 jBad1`
    obtain ⟨j₀, hj₀⟩ := exists_ne_fin (by omega : 2 ≤ 3) jBad1
    obtain ⟨j₁, hj₁_0, hj₁_bad⟩ := exists_ne_ne_fin (by omega : 3 ≤ 3) j₀ jBad1
    rw [stallerWinsIn_succ]
    refine Or.inr ⟨hndom1, pCL j₀, by simp, Or.inr ⟨hndom1, ⟨pCC, by simp⟩, fun d₂ hd₂ ↦ ?_⟩⟩
    have hd2_1 : d₂ ≠ pLL iBad1 jBad1 := fun h ↦ hd₂ (Or.inl (by simp [h]))
    have hd2_s1 : d₂ ≠ pCL j₀ := fun h ↦ hd₂ (Or.inr (by simp [h]))
    obtain ⟨iW, hiW⟩ := exists_ne_fin (by omega : 2 ≤ m) (starRowOf (by omega) d₂)
    by_cases hd2_j1 : d₂ = pCL j₁
    · subst hd2_j1
      refine hcol_finish hj₀.symm (by simp) (by simp [hj₁_0]) (by simp [hj₁_bad]) (by simp)
        (by simp) (hndom2_of (pCL j₁) (pLL iBad1 jBad1)) ⟨iBad1, by simp⟩ (fun d₃ ↦ ?_)
      obtain ⟨iStar, hiS_1, hiS_3⟩ := exists_ne_ne_fin hm iBad1 (starRowOf (by omega) d₃)
      have hd3_no := starProd_ne_row (by omega) (n := 3) hiS_3
      refine ⟨iStar, by simp [hiS_1.symm], by simp [hiS_1.symm], by simp [hiS_1.symm],
        by simp, by simp, by simp, hd3_no _, hd3_no _, hd3_no _, ?_⟩
      have hset : insert d₃ (insert (pCL j₁) ({pLL iBad1 jBad1} : Set (StarProdVert m 3))) =
          {d₃, pCL j₁, pLL iBad1 jBad1} := rfl
      rw [hset]
      have hdom_aux := hndom3_of_pLC_col d₃ (pLL iBad1 jBad1) (pCL j₁) iStar j₁ hd3_no
        (fun y ↦ by simp [hiS_1.symm]) rfl
        (fun h ↦ by
          subst h
          exact not_isDominatingSet_three_starProd (i := iStar) (j := j₀)
            (by simp [closedNeighborSet_pLL])
            (by simp [closedNeighborSet_pLL, hiS_1.symm, hj₀.symm])
            (by simp [closedNeighborSet_pLL, hj₁_0]))
        (by simp)
      intro hdom
      exact hdom_aux (fun v hv ↦ by
        obtain ⟨w, hw, hadj⟩ := hdom v (by
          rintro (rfl | rfl | rfl) <;> apply hv <;> simp)
        exact ⟨w, by rcases hw with rfl | rfl | rfl <;> simp, hadj⟩)
    · refine hcol_finish hj₁_0 hd2_1 hd2_s1 hd2_j1 (by simp) (by simp)
        (hndom2_of d₂ (pLL iBad1 jBad1))
        ⟨iW, by
          rintro (rfl | h)
          · exact starProd_ne_row (by omega) hiW (.inl 0) rfl
          · simp at h⟩
        (fun d₃ ↦ ?_)
      obtain ⟨iStar, hiS_2, hiS_3⟩ := exists_ne_ne_fin hm
        (starRowOf (by omega) d₂) (starRowOf (by omega) d₃)
      have hd2_no := starProd_ne_row (by omega) (n := 3) hiS_2
      have hd3_no := starProd_ne_row (by omega) (n := 3) hiS_3
      refine ⟨iStar, ?_, ?_, ?_, hd2_no _, hd2_no _, hd2_no _,
        hd3_no _, hd3_no _, hd3_no _, ?_⟩
      · exact fun h ↦ pLC_ne_pLL _ _ _ h.symm
      · exact fun h ↦ hj₀ (pLL_inj_iff.mp h).2.symm
      · exact fun h ↦ hj₁_bad (pLL_inj_iff.mp h).2.symm
      have hset : insert d₃ (insert d₂ ({pLL iBad1 jBad1} : Set (StarProdVert m 3))) =
          {d₃, d₂, pLL iBad1 jBad1} := rfl
      rw [hset]
      by_cases hpcc : d₂ = pCC ∨ d₃ = pCC
      · rcases hpcc with rfl | rfl
        · obtain ⟨j3, hj3_1, hj3_3⟩ := exists_ne_ne_fin (by omega : 3 ≤ 3) jBad1
            (starColOf (by omega) d₃)
          exact not_isDominatingSet_three_starProd
            (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hiS_3 hj3_3)
            (by simp [closedNeighborSet_pLL])
            (by simp [closedNeighborSet_pLL, hj3_1.symm])
        · obtain ⟨j3, hj3_1, hj3_2⟩ := exists_ne_ne_fin (by omega : 3 ≤ 3) jBad1
            (starColOf (by omega) d₂)
          exact not_isDominatingSet_three_starProd
            (by simp [closedNeighborSet_pLL])
            (not_mem_closedNeighborSet_pLL_of_ne (by omega) (by omega) hiS_2 hj3_2)
            (by simp [closedNeighborSet_pLL, hj3_1.symm])
      · push Not at hpcc
        by_cases hi_eq : iStar = iBad1
        · intro hdom
          have hcl_only : ∀ j' : Fin 3, j' ≠ jBad1 →
              d₃ = pCL j' ∨ d₂ = pCL j' := by
            intro j' hj'
            have hex : ∃ w ∈ ({d₃, d₂, pLL iBad1 jBad1} : Set (StarProdVert m 3)),
                G.Adj (pLL iBad1 j') w ∨ pLL iBad1 j' = w := by
              by_cases hm' : pLL iBad1 j' ∈ ({d₃, d₂, pLL iBad1 jBad1} : Set (StarProdVert m 3))
              · exact ⟨_, hm', Or.inr rfl⟩
              · obtain ⟨w, hw, hadj⟩ := hdom (pLL iBad1 j') hm'
                exact ⟨w, hw, Or.inl hadj⟩
            obtain ⟨w, hw, hdw⟩ := hex
            have hnot_row : ∀ y : StarVert 3, w ≠ (.inr iBad1, y) := by
              rcases hw with rfl | rfl | rfl
              · exact fun y ↦ hi_eq ▸ hd3_no y
              · exact fun y ↦ hi_eq ▸ hd2_no y
              · exfalso
                rcases hdw with hadj | heq
                · have hmem : pLL iBad1 jBad1 ∈ G.closedNeighborSet (pLL iBad1 j') := Or.inr hadj
                  rw [closedNeighborSet_pLL] at hmem
                  rcases hmem with h1 | h2 | h3
                  · exact hj' (pLL_inj_iff.mp h1).2.symm
                  · exact pCL_ne_pLL _ _ _ h2.symm
                  · exact pLC_ne_pLL _ _ _ h3.symm
                · exact hj' (pLL_inj_iff.mp heq).2
            have hw_cl : w = pCL j' := by
              have hmem : w ∈ G.closedNeighborSet (pLL iBad1 j') := by
                rcases hdw with hadj | rfl
                · exact Or.inr hadj
                · exact Or.inl rfl
              rw [closedNeighborSet_pLL] at hmem
              rcases hmem with rfl | rfl | rfl
              · exact absurd rfl (hnot_row (.inr j'))
              · rfl
              · exact absurd rfl (hnot_row (.inl 0))
            rcases hw with rfl | rfl | rfl
            · exact Or.inl hw_cl
            · exact Or.inr hw_cl
            · exact absurd hw_cl (pCL_ne_pLL _ _ _).symm
          rcases hcl_only j₀ hj₀ with h3 | h2
          · rcases hcl_only j₁ hj₁_bad with h3' | h2'
            · exact hj₁_0 (pCL_inj_iff.mp (h3'.symm.trans h3))
            · exact hd2_j1 h2'
          · exact hd2_s1 h2
        · intro hdom
          obtain ⟨w, hw, hadj⟩ := hdom (pLC iStar) (by
            rintro (rfl | rfl | h)
            · exact hd3_no (.inl 0) rfl
            · exact hd2_no (.inl 0) rfl
            · exact pLC_ne_pLL _ _ _ h)
          rcases hw with h3w | h2w | hmem
          · have hmem' : d₃ ∈ G.closedNeighborSet (pLC iStar) := h3w ▸ Or.inr hadj
            rw [closedNeighborSet_pLC] at hmem'
            rcases hmem' with ha1 | ha2 | ⟨j, ha3⟩
            · exact hd3_no (.inl 0) ha1
            · exact hpcc.2 ha2
            · exact hd3_no (.inr j) ha3.symm
          · have hmem' : d₂ ∈ G.closedNeighborSet (pLC iStar) := h2w ▸ Or.inr hadj
            rw [closedNeighborSet_pLC] at hmem'
            rcases hmem' with hb1 | hb2 | ⟨j, hb3⟩
            · exact hd2_no (.inl 0) hb1
            · exact hpcc.1 hb2
            · exact hd2_no (.inr j) hb3.symm
          · rw [Set.mem_singleton_iff.mp hmem] at hadj
            have hmem' : pLL iBad1 jBad1 ∈ G.closedNeighborSet (pLC iStar) := Or.inr hadj
            rw [closedNeighborSet_pLC] at hmem'
            rcases hmem' with h1 | h2 | ⟨j, h3⟩
            · exact pLC_ne_pLL _ _ _ h1.symm
            · exact pCC_ne_pLL _ _ h2.symm
            · exact hi_eq (pLL_inj_iff.mp h3).1

/-- Weight-`2` row guard for `starProdGraph m 3`. -/
private lemma not_stallerWinsIn_of_three_cols {m : ℕ} :
    ∀ (k : ℕ) (U : Finset (Fin m)) (X Y : Set (StarProdVert m 3)),
      Disjoint X Y →
      (∀ j : Fin 3, pCL j ∈ X) →
      (∀ i : Fin m, i ∈ U → pLC i ∉ X ∧ ∀ j : Fin 3, pLL i j ∉ X) →
      (∀ i : Fin m, i ∉ U → pLC i ∈ X ∨ ∃ j : Fin 3, pLL i j ∈ X) →
      k + Y.ncard ≤ m + 1 →
      (Y ∩ ⋃ i ∈ U, ({pLC i, pLL i 0, pLL i 1, pLL i 2} : Set (StarProdVert m 3))).ncard ≤ 2 →
      ¬ (starProdGraph m 3).StallerWinsIn k X Y := by
  classical
  let G := starProdGraph m 3
  let rowSet (i : Fin m) : Set (StarProdVert m 3) := {pLC i, pLL i 0, pLL i 1, pLL i 2}
  have hrow_card : ∀ i : Fin m, (rowSet i).ncard = 4 := fun i ↦ by
    simp only [rowSet]
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  have hrow_disj : ∀ ⦃i₁ i₂ : Fin m⦄, i₁ ≠ i₂ → Disjoint (rowSet i₁) (rowSet i₂) := by
    intro i₁ i₂ hne; rw [Set.disjoint_left]
    rintro _ (rfl | rfl | rfl | rfl) (h | h | h | h) <;> simp [hne] at h
  have hnwin : ∀ (U : Finset (Fin m)) (X Y' : Set (StarProdVert m 3)),
      Disjoint X Y' → (∀ j : Fin 3, pCL j ∈ X) →
      (∀ i : Fin m, i ∉ U → pLC i ∈ X ∨ ∃ j : Fin 3, pLL i j ∈ X) →
      Y'.ncard ≤ m + 1 → (∀ i ∈ U, (Y' ∩ rowSet i).ncard ≤ 3) →
      ¬ G.IsStallerWinningSet Y' := by
    rintro U X Y' hXY' hCL hblocked hcard hrow ⟨z, hz⟩
    rcases starProdVert_cases z with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
    · have := Set.ncard_le_ncard hz (Set.toFinite Y')
      rw [ncard_closedNeighborSet_pCC] at this; omega
    · by_cases hi : i ∈ U
      · have hsub : rowSet i ⊆ G.closedNeighborSet (pLC i) := by
          rintro _ (rfl | rfl | rfl | rfl) <;> rw [closedNeighborSet_pLC] <;> simp
        have hle := Set.ncard_le_ncard (fun x hx ↦ Set.mem_inter (hz (hsub hx)) hx) (Set.toFinite _)
        rw [hrow_card i] at hle; have := hrow i hi; omega
      · rcases hblocked i hi with hX | ⟨j, hX⟩
        · exact hXY'.le_bot ⟨hX, hz (G.self_mem_closedNeighborSet _)⟩
        · exact hXY'.le_bot ⟨hX, hz (Or.inr (starProdGraph_adj_pLC_pLL i j))⟩
    · exact hXY'.le_bot ⟨hCL j, hz (G.self_mem_closedNeighborSet _)⟩
    · exact hXY'.le_bot ⟨hCL j, hz (Or.inr (starProdGraph_adj_pCL_pLL i j).symm)⟩
  intro k
  induction k with
  | zero =>
    intro U X Y hXY hCL hunblocked hblocked hle hw hwin
    rw [stallerWinsIn_zero] at hwin
    refine hnwin U X Y hXY hCL hblocked (by omega) (fun i hi ↦ ?_) hwin
    have hsub : Y ∩ rowSet i ⊆ Y ∩ ⋃ i' ∈ U, rowSet i' :=
      Set.inter_subset_inter_right Y (Set.subset_biUnion_of_mem hi)
    have hle' := Set.ncard_le_ncard hsub (Set.toFinite _)
    change (Y ∩ ⋃ i' ∈ U, rowSet i').ncard ≤ 2 at hw
    omega
  | succ k' ih =>
    intro U X Y hXY hCL hunblocked hblocked hle hw hwin
    change (Y ∩ ⋃ i' ∈ U, rowSet i').ncard ≤ 2 at hw
    have hnY : ¬ G.IsStallerWinningSet Y :=
      hnwin U X Y hXY hCL hblocked (by omega) (fun i hi ↦ by
        have hsub : Y ∩ rowSet i ⊆ Y ∩ ⋃ i' ∈ U, rowSet i' :=
          Set.inter_subset_inter_right Y (Set.subset_biUnion_of_mem hi)
        have hle' := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega)
    rw [stallerWinsIn_succ] at hwin
    rcases hwin with hY | ⟨hndom, s, hs, hturn⟩
    · exact hnY hY
    · have hXY_s : Disjoint X (insert s Y) :=
        Set.disjoint_insert_right.mpr ⟨fun hsX ↦ hs (Or.inl hsX), hXY⟩
      have hcard_s : (insert s Y).ncard = Y.ncard + 1 :=
        Set.ncard_insert_of_notMem fun hsY ↦ hs (Or.inr hsY)
      have hnYs : ¬ G.IsStallerWinningSet (insert s Y) := by
        refine hnwin U X (insert s Y) hXY_s hCL hblocked (by omega) (fun i hi ↦ ?_)
        have hsub : Y ∩ rowSet i ⊆ Y ∩ ⋃ i' ∈ U, rowSet i' :=
          Set.inter_subset_inter_right Y (Set.subset_biUnion_of_mem hi)
        have hle' := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hinc : (insert s Y ∩ rowSet i).ncard ≤ (Y ∩ rowSet i).ncard + 1 := by
          by_cases hs_r : s ∈ rowSet i
          · rw [Set.insert_inter_of_mem hs_r]
            exact (Set.ncard_insert_le s (Y ∩ rowSet i)).trans (by omega)
          · rw [Set.insert_inter_of_notMem hs_r]; omega
        omega
      rcases hturn with hYs | ⟨_, _, hall⟩
      · exact hnYs hYs
      · have hU_nonempty : U.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          subst hempty
          apply hndom
          intro v hv_nX
          rcases starProdVert_cases v with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
          · exact ⟨pCL 0, hCL 0, starProdGraph_adj_pCC_pCL 0⟩
          · rcases hblocked i (Finset.notMem_empty i) with hX | ⟨j, hX⟩
            · exact absurd hX hv_nX
            · exact ⟨pLL i j, hX, starProdGraph_adj_pLC_pLL i j⟩
          · exact absurd (hCL j) hv_nX
          · exact ⟨pCL j, hCL j, (starProdGraph_adj_pCL_pLL i j).symm⟩
        by_cases hs_u : ∃ i₀ ∈ U, s ∈ rowSet i₀
        · obtain ⟨i₀, hi₀, hs_r⟩ := hs_u
          have hsub_i0 : (insert s Y ∩ rowSet i₀).ncard ≤ 3 := by
            have hsub : Y ∩ rowSet i₀ ⊆ Y ∩ ⋃ i' ∈ U, rowSet i' :=
              Set.inter_subset_inter_right Y (Set.subset_biUnion_of_mem hi₀)
            have hle' := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.insert_inter_of_mem hs_r]
            exact (Set.ncard_insert_le s (Y ∩ rowSet i₀)).trans (by omega)
          have hex_d : ∃ d ∈ rowSet i₀, d ∉ insert s Y := by
            by_contra hall_d; push Not at hall_d
            have hle'' : (rowSet i₀).ncard ≤ (insert s Y ∩ rowSet i₀).ncard :=
              Set.ncard_le_ncard (fun x hx ↦ Set.mem_inter (hall_d x hx) hx) (Set.toFinite _)
            rw [hrow_card i₀] at hle''; omega
          obtain ⟨d, hd_r, hd_nY⟩ := hex_d
          have hd_nX : d ∉ X := fun hdX ↦ by
            obtain ⟨hn_lc, hn_ll⟩ := hunblocked i₀ hi₀
            rcases hd_r with rfl | rfl | rfl | rfl
            · exact hn_lc hdX
            · exact hn_ll 0 hdX
            · exact hn_ll 1 hdX
            · exact hn_ll 2 hdX
          have hd_un : d ∉ X ∪ insert s Y := fun hm ↦ hm.elim hd_nX hd_nY
          have hXY' : Disjoint (insert d X) (insert s Y) :=
            Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd_un (Or.inr hm), hXY_s⟩
          refine ih (U.erase i₀) (insert d X) (insert s Y) hXY'
            (fun j ↦ Set.mem_insert_of_mem d (hCL j))
            (fun i hi ↦ by
              have hne := (Finset.mem_erase.mp hi).1
              obtain ⟨hn_lc, hn_ll⟩ := hunblocked i (Finset.mem_erase.mp hi).2
              refine ⟨?_, fun j ↦ ?_⟩
              · rintro (rfl | hx)
                · exact Set.disjoint_left.mp (hrow_disj hne) (by simp [rowSet]) hd_r
                · exact hn_lc hx
              · rintro (rfl | hx)
                · exact Set.disjoint_left.mp (hrow_disj hne)
                    (by fin_cases j <;> simp [rowSet]) hd_r
                · exact hn_ll j hx)
            (fun i hi ↦ by
              by_cases hii₀ : i = i₀
              · subst hii₀
                rcases hd_r with rfl | rfl | rfl | rfl <;>
                  first | exact Or.inl (Set.mem_insert _ _) |
                    exact Or.inr ⟨_, Set.mem_insert _ _⟩
              · rcases hblocked i (fun hiU ↦ hi (Finset.mem_erase.mpr ⟨hii₀, hiU⟩)) with
                    hX | ⟨j, hX⟩
                · exact Or.inl (Set.mem_insert_of_mem d hX)
                · exact Or.inr ⟨j, Set.mem_insert_of_mem d hX⟩)
            (by omega) ?_ (hall d hd_un)
          have hsub_u : insert s Y ∩ ⋃ i ∈ U.erase i₀, rowSet i ⊆
              Y ∩ ⋃ i ∈ U, rowSet i := by
            rintro x ⟨hx_sY, hx_bi⟩
            simp only [Set.mem_iUnion, Finset.mem_erase] at hx_bi
            obtain ⟨i, ⟨hne, hiU⟩, hx_r⟩ := hx_bi
            have hx_ne_s : x ≠ s := fun h ↦ by
              subst h; exact Set.disjoint_left.mp (hrow_disj hne) hx_r hs_r
            exact ⟨hx_sY.resolve_left hx_ne_s, Set.mem_biUnion hiU hx_r⟩
          exact (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans hw
        · push Not at hs_u
          obtain ⟨i₁, hi₁⟩ := hU_nonempty
          have hsub_i1 : (insert s Y ∩ rowSet i₁).ncard ≤ 2 := by
            rw [Set.insert_inter_of_notMem (hs_u i₁ hi₁)]
            have hsub : Y ∩ rowSet i₁ ⊆ Y ∩ ⋃ i' ∈ U, rowSet i' :=
              Set.inter_subset_inter_right Y (Set.subset_biUnion_of_mem hi₁)
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hw
          have hex_d : ∃ d ∈ rowSet i₁, d ∉ insert s Y := by
            by_contra hall_d; push Not at hall_d
            have hle'' : (rowSet i₁).ncard ≤ (insert s Y ∩ rowSet i₁).ncard :=
              Set.ncard_le_ncard (fun x hx ↦ Set.mem_inter (hall_d x hx) hx) (Set.toFinite _)
            rw [hrow_card i₁] at hle''; omega
          obtain ⟨d, hd_r, hd_nY⟩ := hex_d
          have hd_nX : d ∉ X := fun hdX ↦ by
            obtain ⟨hn_lc, hn_ll⟩ := hunblocked i₁ hi₁
            rcases hd_r with rfl | rfl | rfl | rfl
            · exact hn_lc hdX
            · exact hn_ll 0 hdX
            · exact hn_ll 1 hdX
            · exact hn_ll 2 hdX
          have hd_un : d ∉ X ∪ insert s Y := fun hm ↦ hm.elim hd_nX hd_nY
          have hXY' : Disjoint (insert d X) (insert s Y) :=
            Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd_un (Or.inr hm), hXY_s⟩
          refine ih (U.erase i₁) (insert d X) (insert s Y) hXY'
            (fun j ↦ Set.mem_insert_of_mem d (hCL j))
            (fun i hi ↦ by
              have hne := (Finset.mem_erase.mp hi).1
              obtain ⟨hn_lc, hn_ll⟩ := hunblocked i (Finset.mem_erase.mp hi).2
              refine ⟨?_, fun j ↦ ?_⟩
              · rintro (rfl | hx)
                · exact Set.disjoint_left.mp (hrow_disj hne) (by simp [rowSet]) hd_r
                · exact hn_lc hx
              · rintro (rfl | hx)
                · exact Set.disjoint_left.mp (hrow_disj hne)
                    (by fin_cases j <;> simp [rowSet]) hd_r
                · exact hn_ll j hx)
            (fun i hi ↦ by
              by_cases hii₁ : i = i₁
              · subst hii₁
                rcases hd_r with rfl | rfl | rfl | rfl <;>
                  first | exact Or.inl (Set.mem_insert _ _) |
                    exact Or.inr ⟨_, Set.mem_insert _ _⟩
              · rcases hblocked i (fun hiU ↦ hi (Finset.mem_erase.mpr ⟨hii₁, hiU⟩)) with
                    hX | ⟨j, hX⟩
                · exact Or.inl (Set.mem_insert_of_mem d hX)
                · exact Or.inr ⟨j, Set.mem_insert_of_mem d hX⟩)
            (by omega) ?_ (hall d hd_un)
          have hsub_u : insert s Y ∩ ⋃ i ∈ U.erase i₁, rowSet i ⊆
              Y ∩ ⋃ i ∈ U, rowSet i := by
            rintro x ⟨hx_sY, hx_bi⟩
            simp only [Set.mem_iUnion, Finset.mem_erase] at hx_bi
            obtain ⟨i, ⟨_, hiU⟩, hx_r⟩ := hx_bi
            have hx_ne_s : x ≠ s := fun h ↦ hs_u i hiU (h ▸ hx_r)
            exact ⟨hx_sY.resolve_left hx_ne_s, Set.mem_biUnion hiU hx_r⟩
          exact (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans hw

/-- Sharp D-game lower bound on $K_{1,m} \mathbin{\square} K_{1,3}$ ($m \ge 3$): Dominator opens
at `pCL 0` and prevents Staller from winning in `m + 1` moves. -/
private lemma not_stallerWinsIn_dgame_starProd_three_right {m : ℕ} (hm : 3 ≤ m) :
    ¬ (starProdGraph m 3).DominatorTurnStallerWinsIn (m + 1) ∅ ∅ := by
  classical
  let G := starProdGraph m 3
  intro hwin
  rw [dominatorTurnStallerWinsIn_iff] at hwin
  rcases hwin with h | ⟨_, _, hall⟩
  · exact G.not_isStallerWinningSet_empty h
  · have hw1 := hall (pCL 0) (by simp)
    rw [stallerWinsIn_succ] at hw1
    rcases hw1 with h0 | ⟨_, s₁, hs₁, hturn₁⟩
    · exact G.not_isStallerWinningSet_empty h0
    · have hs₁_ne0 : s₁ ≠ pCL 0 := fun h ↦ hs₁ (Or.inl (by simp [h]))
      have hnY1 : ¬ G.IsStallerWinningSet {s₁} := fun hw ↦
        starProdGraph_not_isStallerWinningSet_pair hm (by omega) s₁ s₁ (by simpa using hw)
      rcases hturn₁ with h1 | ⟨_, _, hall₁⟩
      · exact hnY1 (by simpa using h1)
      · have fin3_third : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
            ∀ x : Fin 3, x ≠ a → x ≠ b → x = c := by decide
        have hpg_1 : ∀ (j_open j_stall : Fin 3) (i_ex : Fin m) (d_kill : StarProdVert m 3)
            (X Y : Set (StarProdVert m 3)),
            j_open ≠ j_stall → j_open ≠ 0 → j_stall ≠ 0 → Disjoint X Y →
            pCL 0 ∈ X → pCL j_open ∈ X → d_kill ∈ X → pCL j_stall ∈ Y → Y.ncard = 2 →
            (∀ i : Fin m, i ≠ i_ex → pLC i ∉ Y ∧ pLL i j_stall ∉ Y) →
            (pLC i_ex ∈ X ∨ pLL i_ex j_stall ∈ X) →
            ¬ G.StallerWinsIn (m - 1) X Y := by
          intro j_open j_stall i_ex d_kill X Y hne hop hst hXY hX0 hXop hXd hYst hYcard
            hYrows hXex
          have hdisj_pairs : ∀ ⦃i₁ i₂ : Fin m⦄, i₁ ≠ i₂ →
              Disjoint ({pLC i₁, pLL i₁ j_stall} : Set (StarProdVert m 3))
                {pLC i₂, pLL i₂ j_stall} := by
            intro i₁ i₂ hii; rw [Set.disjoint_left]
            rintro _ (rfl | rfl) (h | h) <;> simp [hii] at h
          refine not_stallerWinsIn_of_pairGuard (G := G)
            (fun i : Fin m ↦ pLC i) (fun i : Fin m ↦ pLL i j_stall)
            (fun i ↦ by simp) hdisj_pairs (m - 1) hXY (fun i ↦ ?_) (fun z ↦ ?_)
          · by_cases hi : i = i_ex
            · subst hi; exact Or.inl hXex
            · exact Or.inr (hYrows i hi)
          · rcases starProdVert_cases z with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
            · exact Or.inl ⟨pCL 0, hX0, Or.inr (starProdGraph_adj_pCC_pCL 0)⟩
            · exact Or.inr (Or.inr ⟨i, by
                rintro _ (rfl | rfl) <;> rw [closedNeighborSet_pLC] <;> simp⟩)
            · by_cases hj0 : j = 0
              · subst hj0; exact Or.inl ⟨pCL 0, hX0, Or.inl rfl⟩
              · by_cases hjop : j = j_open
                · subst hjop; exact Or.inl ⟨pCL j, hXop, Or.inl rfl⟩
                · have hjst : j = j_stall := fin3_third 0 j_open j_stall
                    hop.symm hst.symm hne j hj0 hjop
                  subst hjst; right; left; rw [ncard_closedNeighborSet_pCL, hYcard]; omega
            · by_cases hj0 : j = 0
              · subst hj0; exact Or.inl ⟨pCL 0, hX0, Or.inr (starProdGraph_adj_pCL_pLL i 0).symm⟩
              · by_cases hjop : j = j_open
                · subst hjop
                  exact Or.inl ⟨pCL j, hXop, Or.inr (starProdGraph_adj_pCL_pLL i j).symm⟩
                · have hjst : j = j_stall := fin3_third 0 j_open j_stall
                    hop.symm hst.symm hne j hj0 hjop
                  subst hjst
                  exact Or.inr (Or.inr ⟨i, by
                    rintro _ (rfl | rfl) <;> rw [closedNeighborSet_pLL] <;> simp⟩)
        have hkill_col_pair : ∀ (j_open j_stall : Fin 3)
            (s_other : StarProdVert m 3) (X Y : Set (StarProdVert m 3)),
            j_open ≠ j_stall → j_open ≠ 0 → j_stall ≠ 0 →
            s_other ≠ pCL 0 → s_other ≠ pCL j_open → s_other ≠ pCL j_stall →
            X = insert (pCL j_open) {pCL 0} →
            (Y = insert s_other {pCL j_stall} ∨ Y = insert (pCL j_stall) {s_other}) →
            (∀ d₃ ∉ X ∪ Y, G.StallerWinsIn (m - 1) (insert d₃ X) Y) → False := by
          intro j_open j_stall s_other X Y hne hop hst h0 ho hs hX hY hcont
          subst hX
          have hYcard : Y.ncard = 2 := by
            rcases hY with rfl | rfl
            · rw [Set.ncard_insert_of_notMem (by simp [hs]), Set.ncard_singleton]
            · rw [Set.ncard_insert_of_notMem (by simp [hs.symm]), Set.ncard_singleton]
          have hXY2 : Disjoint (insert (pCL j_open) ({pCL 0} : Set (StarProdVert m 3))) Y := by
            rw [Set.disjoint_insert_left]
            refine ⟨?_, ?_⟩
            · rcases hY with rfl | rfl <;> simp [ho.symm, hne]
            · rw [Set.disjoint_singleton_left]
              rcases hY with rfl | rfl
              · simp [h0.symm, hst.symm]
              · simp [hst.symm, h0.symm]
          have hYst : pCL j_stall ∈ Y := by
            rcases hY with rfl | rfl <;> simp
          have hstep : ∀ (i_ex : Fin m) (d_kill : StarProdVert m 3),
              d_kill ∉ insert (pCL j_open) {pCL 0} ∪ Y →
              (∀ i : Fin m, i ≠ i_ex → pLC i ∉ Y ∧ pLL i j_stall ∉ Y) →
              (d_kill = pLC i_ex ∨ d_kill = pLL i_ex j_stall) → False := by
            intro i_ex d_kill hd_un hYrows hd_eq
            have hXY3 : Disjoint (insert d_kill (insert (pCL j_open) {pCL 0})) Y :=
              Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd_un (Or.inr hm), hXY2⟩
            refine hpg_1 j_open j_stall i_ex d_kill _ Y hne hop hst hXY3 (by simp) (by simp)
              (by simp) hYst hYcard hYrows ?_ (hcont d_kill hd_un)
            rcases hd_eq with rfl | rfl
            · exact Or.inl (by simp)
            · exact Or.inr (by simp)
          rcases starProdVert_cases s_other with rfl | ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩ | ⟨i₀, j₀, rfl⟩
          · refine hstep ⟨0, by omega⟩ (pLC ⟨0, by omega⟩) ?_ (fun i _ ↦ ?_) (Or.inl rfl)
            · rcases hY with rfl | rfl <;> simp
            · rcases hY with rfl | rfl <;> simp
          · refine hstep i₀ (pLL i₀ j_stall) ?_ (fun i hi ↦ ?_) (Or.inr rfl)
            · rcases hY with rfl | rfl <;> simp
            · rcases hY with rfl | rfl <;> simp [hi]
          · exfalso
            by_cases hj0 : j₀ = 0
            · exact h0 (congrArg pCL hj0)
            · by_cases hjop : j₀ = j_open
              · exact ho (congrArg pCL hjop)
              · exact hs (congrArg pCL
                  (fin3_third 0 j_open j_stall hop.symm hst.symm hne j₀ hj0 hjop))
          · refine hstep i₀ (pLC i₀) ?_ (fun i hi ↦ ?_) (Or.inl rfl)
            · rcases hY with rfl | rfl <;> simp
            · rcases hY with rfl | rfl <;> simp [hi]
        have succ_turn : ∀ (k : ℕ) {X Y : Set (StarProdVert m 3)},
            G.StallerWinsIn (k + 1) X Y →
            G.IsStallerWinningSet Y ∨
              (¬ G.IsDominatingSet X ∧ ∃ s ∉ X ∪ Y,
                G.IsStallerWinningSet (insert s Y) ∨
                (¬ G.IsDominatingSet X ∧ (∃ d, d ∉ X ∪ insert s Y) ∧
                  ∀ d ∉ X ∪ insert s Y, G.StallerWinsIn k (insert d X) (insert s Y))) := by
          intro k X Y hw; rwa [stallerWinsIn_succ] at hw
        obtain ⟨k', hk'⟩ : ∃ k', m = k' + 1 := ⟨m - 1, by omega⟩
        have hstep_m : ∀ (d_o : StarProdVert m 3),
            d_o ∉ insert (pCL 0) (∅ : Set (StarProdVert m 3)) ∪
              insert s₁ (∅ : Set (StarProdVert m 3)) →
            G.StallerWinsIn (k' + 1) (insert d_o (insert (pCL 0) ∅)) (insert s₁ ∅) := by
          intro d_o hd_o
          have h_m : m = k' + 1 := hk'
          simpa [← h_m] using hall₁ d_o hd_o
        by_cases hs₁_1 : s₁ = pCL 1
        · subst hs₁_1
          have hw2 := succ_turn k' (hstep_m (pCL 2) (by simp))
          rcases hw2 with h1 | ⟨_, s₂, hs₂, hturn₂⟩
          · exact hnY1 (by simpa using h1)
          · have hs₂_ne_cl0 : s₂ ≠ pCL 0 := fun h ↦ hs₂ (Or.inl (Or.inr (by simp [h])))
            have hs₂_ne_cl2 : s₂ ≠ pCL 2 := fun h ↦ hs₂ (Or.inl (Or.inl h))
            have hs₂_ne_cl1 : s₂ ≠ pCL 1 := fun h ↦ hs₂ (Or.inr (by simp [h]))
            rcases hturn₂ with h2 | ⟨_, _, hall₂⟩
            · exact starProdGraph_not_isStallerWinningSet_pair hm (by omega) s₂ (pCL 1)
                (by simpa using h2)
            · refine hkill_col_pair 2 1 s₂ _ _ (by decide) (by decide) (by decide)
                hs₂_ne_cl0 hs₂_ne_cl2 hs₂_ne_cl1 rfl (Or.inl rfl) fun d₃ hd₃ ↦ ?_
              have hk'_eq : k' = m - 1 := by omega
              have h_fin := hall₂ d₃ (by simpa using hd₃)
              convert (hk'_eq ▸ h_fin) using 2
              · ext x; simp
              · ext x; simp
        · have hw2 := succ_turn k' (hstep_m (pCL 1) (by
            intro hmem
            rcases hmem with h | h
            · simp at h
            · simp at h; exact hs₁_1 h.symm))
          rcases hw2 with h1 | ⟨_, s₂, hs₂, hturn₂⟩
          · exact hnY1 (by simpa using h1)
          · have hs₂_ne_cl0 : s₂ ≠ pCL 0 := fun h ↦ hs₂ (Or.inl (Or.inr (by simp [h])))
            have hs₂_ne_cl1 : s₂ ≠ pCL 1 := fun h ↦ hs₂ (Or.inl (Or.inl h))
            have hs₂_ne_s1 : s₂ ≠ s₁ := fun h ↦ hs₂ (Or.inr (by simp [h]))
            rcases hturn₂ with h2 | ⟨_, _, hall₂⟩
            · exact starProdGraph_not_isStallerWinningSet_pair hm (by omega) s₂ s₁
                (by simpa using h2)
            · by_cases hs₂_2 : s₂ = pCL 2
              · subst hs₂_2
                refine hkill_col_pair 1 2 s₁ _ _ (by decide) (by decide) (by decide)
                  hs₁_ne0 hs₁_1 hs₂_ne_s1.symm rfl (Or.inr rfl) fun d₃ hd₃ ↦ ?_
                have hk'_eq : k' = m - 1 := by omega
                have h_fin := hall₂ d₃ (by simpa using hd₃)
                convert (hk'_eq ▸ h_fin) using 2
                · ext x; simp
                · ext x; simp
              · by_cases hs₁_2 : s₁ = pCL 2
                · subst hs₁_2
                  refine hkill_col_pair 1 2 s₂ _ _ (by decide) (by decide) (by decide)
                    hs₂_ne_cl0 hs₂_ne_cl1 hs₂_2 rfl (Or.inl rfl) fun d₃ hd₃ ↦ ?_
                  have hk'_eq : k' = m - 1 := by omega
                  have h_fin := hall₂ d₃ (by simpa using hd₃)
                  convert (hk'_eq ▸ h_fin) using 2
                  · ext x; simp
                  · ext x; simp
                · have hd3_un : pCL 2 ∉
                      insert (pCL 1) (insert (pCL 0) (∅ : Set (StarProdVert m 3))) ∪
                        insert s₂ (insert s₁ (∅ : Set (StarProdVert m 3))) := by
                    rintro ((h | h | h) | h | h | h)
                    · simp at h
                    · simp at h
                    · exact False.elim h
                    · exact hs₂_2 h.symm
                    · exact hs₁_2 (by simpa using h.symm)
                    · exact False.elim h
                  have hcardY2 : (insert s₂ ({s₁} : Set (StarProdVert m 3))).ncard = 2 := by
                    rw [Set.ncard_insert_of_notMem (by simp [hs₂_ne_s1]), Set.ncard_singleton]
                  have hXY3 : Disjoint
                      (insert (pCL 2) (insert (pCL 1) ({pCL 0} : Set (StarProdVert m 3))))
                      (insert s₂ {s₁}) := by
                    rw [Set.disjoint_insert_left]
                    refine ⟨fun hm ↦ hm.elim (fun h ↦ hs₂_2 h.symm)
                        (fun h ↦ hs₁_2 (by simpa using h.symm)), ?_⟩
                    rw [Set.disjoint_insert_left]
                    refine ⟨fun hm ↦ hm.elim (fun h ↦ hs₂_ne_cl1 h.symm)
                        (fun h ↦ hs₁_1 (by simpa using h.symm)), ?_⟩
                    rw [Set.disjoint_singleton_left]
                    exact fun hm ↦ hm.elim (fun h ↦ hs₂_ne_cl0 h.symm)
                      (fun h ↦ hs₁_ne0 (by simpa using h.symm))
                  have hk'_eq : k' = m - 1 := by omega
                  have h_fin := hall₂ (pCL 2) hd3_un
                  have h_fin' : G.StallerWinsIn (m - 1)
                      (insert (pCL 2) (insert (pCL 1) {pCL 0})) (insert s₂ {s₁}) := by
                    convert (hk'_eq ▸ h_fin) using 2
                    · ext x; simp
                    · ext x; simp
                  refine absurd h_fin' ?_
                  refine not_stallerWinsIn_of_three_cols (m - 1) Finset.univ
                    (insert (pCL 2) (insert (pCL 1) {pCL 0})) (insert s₂ {s₁}) hXY3
                    (fun j ↦ by fin_cases j <;> simp)
                    (fun i _ ↦ ⟨by simp, fun j ↦ by simp⟩)
                    (fun i hi ↦ absurd (Finset.mem_univ i) hi)
                    (by rw [hcardY2]; omega) ?_
                  refine (Set.ncard_le_ncard (Set.inter_subset_left :
                      (insert s₂ ({s₁} : Set (StarProdVert m 3))) ∩ _ ⊆ _)
                    (Set.toFinite (insert s₂ {s₁}))).trans ?_
                  rw [hcardY2]

/-- Exact D-game Staller Maker–Breaker domination number on $K_{1,3} \mathbin{\square} K_{1,3}$:
$\gamma_{\mathrm{SMB}}(K_{1,3} \mathbin{\square} K_{1,3}) = 5$. -/
theorem smbdNumber_star_three_three :
    (completeBipartiteGraph (Fin 1) (Fin 3) □
      completeBipartiteGraph (Fin 1) (Fin 3)).smbdNumber = 5 := by
  have hcast : (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) := rfl
  rw [hcast, SimpleGraph.smbdNumber_eq_natCast_iff]
  refine ⟨stallerWinsIn_dgame_starProd_three_right (le_refl 3), fun k hlt hwin ↦ ?_⟩
  exact not_stallerWinsIn_dgame_starProd_three_right (le_refl 3) (hwin.mono_steps (by omega))

/-- Exact D-game Staller Maker–Breaker domination number on $K_{1,m} \mathbin{\square} K_{1,n}$
for $m \ge n \ge 3$: $\gamma_{\mathrm{SMB}}(K_{1,m} \mathbin{\square} K_{1,n}) = m + 2$ if $n = 3$
(in particular $5$ at $m = n = 3$, and $6$ at $m = 4, n = 3$) and $4$ if $n \ge 4$. -/
theorem smbdNumber_star_boxProd {m n : ℕ} (hmn : n ≤ m) (hn : 3 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin m) □
      completeBipartiteGraph (Fin 1) (Fin n)).smbdNumber = if n = 3 then m + 2 else 4 := by
  by_cases hn3 : n = 3
  · subst hn3
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), SimpleGraph.smbdNumber_eq_natCast_iff]
    refine ⟨stallerWinsIn_dgame_starProd_three_right hmn, fun k hlt hwin ↦ ?_⟩
    exact not_stallerWinsIn_dgame_starProd_three_right hmn (hwin.mono_steps (by omega))
  · have hn4 : 4 ≤ n := by omega
    have hm4 : 4 ≤ m := le_trans hn4 hmn
    have h4 : (completeBipartiteGraph (Fin 1) (Fin m) □
        completeBipartiteGraph (Fin 1) (Fin n)).smbdNumber = ((4 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.smbdNumber_eq_natCast_iff]
      refine ⟨stallerWinsIn_four_dgame_starProd_of_four_le hm4 hn4, fun k hlt hwin ↦ ?_⟩
      exact not_stallerWinsIn_three_dgame_starProd (by omega) (by omega)
        (hwin.mono_steps (by omega))
    simpa [hn3] using h4

/-- Discrepancy witness for Theorem 4.5 (`arXiv:2310.04103v3`, line 2132): on
$K_{1,4} \mathbin{\square} K_{1,3}$, $\gamma_{\mathrm{SMB}}(K_{1,4} \mathbin{\square} K_{1,3})
= 6$. -/
theorem smbdNumber_star_four_three_eq_six :
    (completeBipartiteGraph (Fin 1) (Fin 4) □
      completeBipartiteGraph (Fin 1) (Fin 3)).smbdNumber = 6 := by
  simpa using smbdNumber_star_boxProd (m := 4) (n := 3) (by decide) (by decide)

/-- Discrepancy witness for Theorem 4.5 (`arXiv:2310.04103v3`, line 2132):
$\gamma_{\mathrm{SMB}}(K_{1,4} \mathbin{\square} K_{1,3}) \ne 5$. -/
theorem smbdNumber_star_four_three_ne_five :
    (completeBipartiteGraph (Fin 1) (Fin 4) □
      completeBipartiteGraph (Fin 1) (Fin 3)).smbdNumber ≠ 5 := by
  rw [smbdNumber_star_four_three_eq_six]
  decide

/-- Refutation of the universal `n = 3 ↦ 5` clause of Theorem 4.5 (`arXiv:2310.04103v3`,
lines 2130–2137) for $m \ge n \ge 3$. -/
theorem not_forall_smbdNumber_star_boxProd_eq_five :
    ¬ (∀ m n : ℕ, n ≤ m → 3 ≤ n →
      (completeBipartiteGraph (Fin 1) (Fin m) □
        completeBipartiteGraph (Fin 1) (Fin n)).smbdNumber =
        if n = 3 then 5 else 4) := by
  intro h
  have h43 := h 4 3 (by decide) (by decide)
  simp only [↓reduceIte] at h43
  exact smbdNumber_star_four_three_ne_five h43

/-- Outcome of $K_{1,2} \mathbin{\square} K_{1,2}$ (Theorem 4.3, Case 1): since
$K_{1,2} \simeq_g P_3$, Dominator wins both games and
$o(K_{1,2} \mathbin{\square} K_{1,2}) = \mathcal{D}$. -/
theorem mbdOutcome_star_boxProd_two_two :
    (completeBipartiteGraph (Fin 1) (Fin 2) □
      completeBipartiteGraph (Fin 1) (Fin 2)).mbdOutcome = .D := by
  rw [(starBoxProdCongrIso starTwoIsoPathThree starTwoIsoPathThree).mbdOutcome_eq]
  exact mbdOutcome_pathGraph_boxProd (by decide) (by decide)

/-- Outcome of $K_{1,2} \mathbin{\square} K_{1,n}$ for $n \ge 3$ (Theorem 4.3, Case 2):
the first player wins both games, so $o(K_{1,2} \mathbin{\square} K_{1,n}) = \mathcal{N}$. -/
theorem mbdOutcome_star_boxProd_two_right {n : ℕ} (hn : 3 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin 2) □
      completeBipartiteGraph (Fin 1) (Fin n)).mbdOutcome = .N := by
  rw [SimpleGraph.mbdOutcome_eq_N_iff]
  exact ⟨⟨n + 2, dominatorWinsIn_starProd_two⟩, ⟨n + 2, stallerWinsIn_starProd_two hn⟩⟩

/-- Outcome of $K_{1,m} \mathbin{\square} K_{1,n}$ for $m, n \ge 3$ (Theorem 4.3, Cases 1, 3, 4):
Staller wins both games, so $o(K_{1,m} \mathbin{\square} K_{1,n}) = \mathcal{S}$. -/
theorem mbdOutcome_star_boxProd_of_three_le {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin m) □
      completeBipartiteGraph (Fin 1) (Fin n)).mbdOutcome = .S := by
  rw [SimpleGraph.mbdOutcome_eq_S_iff_dGame]
  by_cases hmn : n ≤ m
  · by_cases hn3 : n = 3
    · subst hn3; exact ⟨m + 2, stallerWinsIn_dgame_starProd_three_right hmn⟩
    · exact ⟨4, stallerWinsIn_four_dgame_starProd_of_four_le (by omega) (by omega)⟩
  · have hnm : m ≤ n := by omega
    have e : starProdGraph n m ≃g starProdGraph m n :=
      SimpleGraph.boxProdComm (starGraph n) (starGraph m)
    by_cases hm3 : m = 3
    · subst hm3
      refine ⟨n + 2, ?_⟩
      have hwin := (e.dominatorTurnStallerWinsIn_image_iff (k := n + 2) (X := ∅) (Y := ∅)).mpr
        (stallerWinsIn_dgame_starProd_three_right hnm)
      rw [Set.image_empty] at hwin
      exact hwin
    · have hm4 : 4 ≤ m := by omega
      have hn4 : 4 ≤ n := by omega
      refine ⟨4, ?_⟩
      have hwin := (e.dominatorTurnStallerWinsIn_image_iff (k := 4) (X := ∅) (Y := ∅)).mpr
        (stallerWinsIn_four_dgame_starProd_of_four_le hn4 hm4)
      rw [Set.image_empty] at hwin
      exact hwin

/-- Complete outcome classification for Cartesian products of stars
$K_{1,m} \mathbin{\square} K_{1,n}$ ($2 \le m \le n$, Theorem 4.3): $\mathcal{D}$ for
$m = n = 2$, $\mathcal{N}$ for $m = 2$ and $n \ge 3$, and $\mathcal{S}$ for $3 \le m \le n$. -/
theorem mbdOutcome_star_boxProd {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin m) □
      completeBipartiteGraph (Fin 1) (Fin n)).mbdOutcome =
      if m = 2 ∧ n = 2 then .D else if m = 2 then .N else .S := by
  by_cases hm2 : m = 2
  · subst hm2
    by_cases hn2 : n = 2
    · subst hn2; simp [mbdOutcome_star_boxProd_two_two]
    · have hn3 : 3 ≤ n := by omega
      simp [hn2, mbdOutcome_star_boxProd_two_right hn3]
  · have hm3 : 3 ≤ m := by omega
    have hn3 : 3 ≤ n := le_trans hm3 hmn
    simp [hm2, mbdOutcome_star_boxProd_of_three_le hm3 hn3]

end Papers.arxiv_2310_04103
