module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Zixiang Xu, Yixuan Zhang, "A
   new variant of the Erd\H{o}s-Gy\'{a}rf\'{a}s problem on $K_{5}$", arXiv:2306.14682 (v2),
   https://arxiv.org/abs/2306.14682. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14682.StarInvariants

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Canonical Figure 3.2 Colorings, Figure 3.3, and Low-Star Classification

This module formalizes the five canonical `(2, 2, 2, 2, 2)` edge colorings of $K_5$ depicted in
Figure 3.2 (`fig:possibleK5`), the three-star subgraph configuration in Figure 3.3 (`fig:ThreeK12`),
and the vertex-permutation classification of `(2, 2, 2, 2, 2)` copies of $K_5$ under $\psi_\beta$
having $k \in \{0, 1, 3\}$ monochromatic copies of $K_{1,2}$ from Section 3.3 of Ge, Xu, and Zhang
(`arXiv:2306.14682v2`).

## Main declarations

- `Papers.«arxiv-2306.14682».fig32ZeroStars`, `Papers.«arxiv-2306.14682».fig32OneStar`,
  `Papers.«arxiv-2306.14682».fig32ThreeStars`, `Papers.«arxiv-2306.14682».fig32FourStars`,
  `Papers.«arxiv-2306.14682».fig32FiveStars`: the five canonical `(2, 2, 2, 2, 2)` edge colorings
  of $K_5$ in Figure 3.2 (`fig:possibleK5`).
- `Papers.«arxiv-2306.14682».three_stars_contains_fig33`: Figure 3.3 (`fig:ThreeK12`) subgraph.
- `Papers.«arxiv-2306.14682».classify_zero_stars`, `Papers.«arxiv-2306.14682».classify_one_star`,
  `Papers.«arxiv-2306.14682».classify_three_stars`: classification of the $k = 0, 1, 3$ cases of
  Proposition 3.2 (`Allpossible`).

## Source correspondence

- `main.tex` (`arXiv:2306.14682v2`, Section 3.3, Figure 3.2
  `fig:possibleK5`, Figure 3.3 `fig:ThreeK12`, and the $k \in \{0, 1, 3\}$ cases of
  Proposition 3.2 `Allpossible`).
-/

public section

namespace Papers.arxiv_2306_14682

open Finset SimpleGraph

/-! ### Five canonical `(2, 2, 2, 2, 2)` edge colorings of $K_5$ (Figure 3.2) -/

section CanonicalColorings

/-- First graph in Figure 3.2 (`k = 0` monochromatic copies of $K_{1,2}$, Subsection 4.1), with
vertices `(0, 1, 2, 3, 4) = (a, b, c, d, e)` and color pairs `{ab, ce}`, `{ac, de}`, `{ad, bc}`,
`{ae, bd}`, `{be, cd}`. -/
@[expose]
def fig32ZeroStars : (⊤ : SimpleGraph (Fin 5)).edgeSet → Fin 5 :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦
      let p := if u ≤ v then (u, v) else (v, u)
      if p = (0, 1) ∨ p = (2, 4) then 0
      else if p = (0, 2) ∨ p = (3, 4) then 1
      else if p = (0, 3) ∨ p = (1, 2) then 2
      else if p = (0, 4) ∨ p = (1, 3) then 3
      else 4)
    (by decide)

/-- Second graph in Figure 3.2 (`k = 1` monochromatic copy of $K_{1,2}$, Subsection 4.3), with
vertices `(0, 1, 2, 3, 4) = (a, b, c, d, e)` and color pairs `{ab, cd}`, `{bc, ce}`, `{ae, bd}`,
`{ad, be}`, `{ac, de}`. -/
@[expose]
def fig32OneStar : (⊤ : SimpleGraph (Fin 5)).edgeSet → Fin 5 :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦
      let p := if u ≤ v then (u, v) else (v, u)
      if p = (0, 1) ∨ p = (2, 3) then 0
      else if p = (1, 2) ∨ p = (2, 4) then 1
      else if p = (0, 4) ∨ p = (1, 3) then 2
      else if p = (0, 3) ∨ p = (1, 4) then 3
      else 4)
    (by decide)

/-- Third (middle) graph in Figure 3.2 (`k = 3` monochromatic copies of $K_{1,2}$,
Subsection 4.4), with vertices `(0, 1, 2, 3, 4) = (a, b, c, d, e)` and color pairs `{ab, cd}`,
`{bc, ce}`, `{ad, ae}`, `{be, de}`, `{ac, bd}`. -/
@[expose]
def fig32ThreeStars : (⊤ : SimpleGraph (Fin 5)).edgeSet → Fin 5 :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦
      let p := if u ≤ v then (u, v) else (v, u)
      if p = (0, 1) ∨ p = (2, 3) then 0
      else if p = (1, 2) ∨ p = (2, 4) then 1
      else if p = (0, 3) ∨ p = (0, 4) then 2
      else if p = (1, 4) ∨ p = (3, 4) then 3
      else 4)
    (by decide)

/-- Fourth graph in Figure 3.2 (`k = 4` monochromatic copies of $K_{1,2}$, Subsection 4.5), with
vertices `(0, 1, 2, 3, 4) = (a, b, c, d, e)` and color pairs `{ab, cd}`, `{bc, ce}`, `{ad, de}`,
`{bd, be}`, `{ac, ae}`. -/
@[expose]
def fig32FourStars : (⊤ : SimpleGraph (Fin 5)).edgeSet → Fin 5 :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦
      let p := if u ≤ v then (u, v) else (v, u)
      if p = (0, 1) ∨ p = (2, 3) then 0
      else if p = (1, 2) ∨ p = (2, 4) then 1
      else if p = (0, 3) ∨ p = (3, 4) then 2
      else if p = (1, 3) ∨ p = (1, 4) then 3
      else 4)
    (by decide)

/-- Fifth graph in Figure 3.2 (`k = 5` monochromatic copies of $K_{1,2}$, Subsection 4.2), with
vertices `(0, 1, 2, 3, 4) = (a, b, c, d, e)` and color pairs `{ab, ac}`, `{ad, de}`, `{ae, ce}`,
`{bc, cd}`, `{bd, be}`. -/
@[expose]
def fig32FiveStars : (⊤ : SimpleGraph (Fin 5)).edgeSet → Fin 5 :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦
      let p := if u ≤ v then (u, v) else (v, u)
      if p = (0, 1) ∨ p = (0, 2) then 0
      else if p = (0, 3) ∨ p = (3, 4) then 1
      else if p = (0, 4) ∨ p = (2, 4) then 2
      else if p = (1, 2) ∨ p = (2, 3) then 3
      else 4)
    (by decide)

private def k5e01 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, 1), by decide⟩
private def k5e02 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, 2), by decide⟩
private def k5e03 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, 3), by decide⟩
private def k5e04 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, 4), by decide⟩
private def k5e12 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(1, 2), by decide⟩
private def k5e13 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(1, 3), by decide⟩
private def k5e14 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(1, 4), by decide⟩
private def k5e23 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(2, 3), by decide⟩
private def k5e24 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(2, 4), by decide⟩
private def k5e34 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(3, 4), by decide⟩

private lemma k5_edges_univ : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet) =
    {k5e01, k5e02, k5e03, k5e04, k5e12, k5e13, k5e14, k5e23, k5e24, k5e34} := by
  decide

private lemma k5_edge_cases (e : (⊤ : SimpleGraph (Fin 5)).edgeSet) :
    e = k5e01 ∨ e = k5e02 ∨ e = k5e03 ∨ e = k5e04 ∨ e = k5e12 ∨
    e = k5e13 ∨ e = k5e14 ∨ e = k5e23 ∨ e = k5e24 ∨ e = k5e34 := by
  have hm : e ∈ ({k5e01, k5e02, k5e03, k5e04, k5e12, k5e13, k5e14, k5e23, k5e24, k5e34} :
      Finset _) := k5_edges_univ ▸ Finset.mem_univ e
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

private lemma no_three_same_color {K : Type*} [DecidableEq K]
    {C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K}
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦ C e' = C e)).card = 2)
    {e₁ e₂ e₃ : (⊤ : SimpleGraph (Fin 5)).edgeSet}
    (h12 : e₁ ≠ e₂) (hc12 : C e₁ = C e₂) (hc13 : C e₁ = C e₃)
    (h31 : e₃ ≠ e₁) (h32 : e₃ ≠ e₂) : False := by
  have hsub : ({e₁, e₂, e₃} : Finset _) ⊆ Finset.univ.filter (fun e' ↦ C e' = C e₁) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc12.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc13.symm⟩
  have hcard3 : ({e₁, e₂, e₃} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h32.symm]
  have hle := Finset.card_le_card hsub
  rw [hcard3, h2 e₁] at hle
  omega

private lemma exists_partner {K : Type*} [DecidableEq K]
    {C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K}
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦ C e' = C e)).card = 2)
    (e : (⊤ : SimpleGraph (Fin 5)).edgeSet) :
    ∃ w : (⊤ : SimpleGraph (Fin 5)).edgeSet, w ≠ e ∧ C w = C e := by
  obtain ⟨w, hw_mem, hw_ne⟩ := Finset.exists_mem_ne
    (s := Finset.univ.filter (fun e' ↦ C e' = C e))
    (by
      rw [h2 e]
      decide) e
  exact ⟨w, hw_ne, (Finset.mem_filter.mp hw_mem).2⟩

/-- If `M : E → Fin 5` partitions `E(K_5)` into five pairs `{p c, q c}` (`c = 0..4`) and a
`(2, 2, 2, 2, 2)` coloring `C'` agrees on the first four pairs `c = 0, 1, 2, 3`, then `C'` agrees
on all five pairs and induces the exact same edge-equivalence relation as `M`. -/
theorem color_iff_of_four_pairs {K : Type*} [DecidableEq K]
    {C' : (⊤ : SimpleGraph (Fin 5)).edgeSet → K}
    (h2' : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦ C' e' = C' e)).card = 2)
    {M : (⊤ : SimpleGraph (Fin 5)).edgeSet → Fin 5}
    (p q : Fin 5 → (⊤ : SimpleGraph (Fin 5)).edgeSet)
    (hfiber : ∀ c : Fin 5, Finset.univ.filter (fun e ↦ M e = c) = {p c, q c})
    (hne : ∀ c : Fin 5, p c ≠ q c)
    (hp0 : C' (p 0) = C' (q 0)) (hp1 : C' (p 1) = C' (q 1))
    (hp2 : C' (p 2) = C' (q 2)) (hp3 : C' (p 3) = C' (q 3)) :
    ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet, C' e₁ = C' e₂ ↔ M e₁ = M e₂ := by
  have hM_p : ∀ c : Fin 5, M (p c) = c := fun c ↦ by
    have hm : p c ∈ Finset.univ.filter (fun e ↦ M e = c) := by
      rw [hfiber c]
      simp
    exact (Finset.mem_filter.mp hm).2
  have hM_q : ∀ c : Fin 5, M (q c) = c := fun c ↦ by
    have hm : q c ∈ Finset.univ.filter (fun e ↦ M e = c) := by
      rw [hfiber c]
      simp
    exact (Finset.mem_filter.mp hm).2
  have hpair_lt4 : ∀ c : Fin 5, c ≠ 4 → C' (p c) = C' (q c) := by
    intro c hc
    fin_cases c
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact absurd rfl hc
  have hp4 : C' (p 4) = C' (q 4) := by
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' (p 4)
    have hw_in : w ∈ ({p (M w), q (M w)} : Finset _) := by
      rw [← hfiber (M w)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩
    by_cases hc4 : M w = 4
    · rw [hc4] at hw_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with hwp | hwq
      · exact absurd hwp hw_ne
      · rw [← hwq]
        exact hw_col.symm
    · exfalso
      have hp4_ne_pc : p 4 ≠ p (M w) := fun h ↦ hc4 ((hM_p (M w)).symm.trans (h ▸ hM_p 4))
      have hp4_ne_qc : p 4 ≠ q (M w) := fun h ↦ hc4 ((hM_q (M w)).symm.trans (h ▸ hM_p 4))
      have hpc_qc := hpair_lt4 (M w) hc4
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with hw_p | hw_q
      · rw [hw_p] at hw_col
        exact no_three_same_color h2' (hne (M w)) hpc_qc hw_col hp4_ne_pc hp4_ne_qc
      · rw [hw_q] at hw_col
        exact no_three_same_color h2' (hne (M w)) hpc_qc (hpc_qc.trans hw_col) hp4_ne_pc hp4_ne_qc
  have hall : ∀ c : Fin 5, C' (p c) = C' (q c) := fun c ↦ by
    by_cases hc4 : c = 4
    · exact hc4 ▸ hp4
    · exact hpair_lt4 c hc4
  intro e₁ e₂
  constructor
  · intro hcol
    have he₁_in : e₁ ∈ ({p (M e₁), q (M e₁)} : Finset _) := by
      rw [← hfiber (M e₁)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, rfl⟩
    by_contra hM_ne
    have he₂_not : e₂ ∉ ({p (M e₁), q (M e₁)} : Finset _) := by
      rw [← hfiber (M e₁)]
      intro hm
      exact hM_ne (Finset.mem_filter.mp hm).2.symm
    have he₂_ne_p : e₂ ≠ p (M e₁) := fun h ↦ he₂_not (by simp [h])
    have he₂_ne_q : e₂ ≠ q (M e₁) := fun h ↦ he₂_not (by simp [h])
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁_in
    rcases he₁_in with he₁_p | he₁_q
    · rw [he₁_p] at hcol
      exact no_three_same_color h2' (hne (M e₁)) (hall (M e₁)) hcol he₂_ne_p he₂_ne_q
    · rw [he₁_q] at hcol
      exact no_three_same_color h2' (hne (M e₁)) (hall (M e₁)) ((hall (M e₁)).trans hcol)
        he₂_ne_p he₂_ne_q
  · intro hMeq
    have he₁_in : e₁ ∈ ({p (M e₁), q (M e₁)} : Finset _) := by
      rw [← hfiber (M e₁)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, rfl⟩
    have he₂_in : e₂ ∈ ({p (M e₁), q (M e₁)} : Finset _) := by
      rw [← hfiber (M e₁)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, hMeq.symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁_in he₂_in
    rcases he₁_in with he₁_p | he₁_q
    · rcases he₂_in with he₂_p | he₂_q
      · rw [he₁_p, he₂_p]
      · rw [he₁_p, he₂_q]
        exact hall (M e₁)
    · rcases he₂_in with he₂_p | he₂_q
      · rw [he₁_q, he₂_p]
        exact (hall (M e₁)).symm
      · rw [he₁_q, he₂_q]

/-- Extract the edge-color equality `C ⟨s(u, x), _⟩ = C ⟨s(u, y), _⟩` from
`(u, s(x, y)) ∈ monoStars C`. -/
theorem col_eq_of_monoStar {K : Type*} [DecidableEq K]
    {C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K}
    {u x y : Fin 5} (hms : (u, s(x, y)) ∈ monoStars C) (hux : u ≠ x) (huy : u ≠ y) :
    C ⟨s(u, x), hux⟩ = C ⟨s(u, y), huy⟩ := by
  obtain ⟨x', y', _, _, _, hp', hc'⟩ := mem_monoStars.mp hms
  rcases Sym2.eq_iff.mp hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hc'
  · exact hc'.symm

/-- **Figure 3.3 (`fig:ThreeK12`) subgraph**: every `(2, 2, 2, 2, 2)` coloring of $K_5$ induced by
$\psi_\beta$ with `3` monochromatic copies of $K_{1,2}$ contains, after a suitable permutation
`σ : Equiv.Perm (Fin 5)` of the five vertices `(0, 1, 2, 3, 4) = (a, b, c, d, e)`, the three
monochromatic stars `(0, s(3, 4))`, `(2, s(1, 4))`, and `(4, s(1, 3))` depicted in Figure 3.3. -/
theorem three_stars_contains_fig33 (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (hk3 : (monoStars (inducedPsiLabeling β f hf)).card = 3) :
    ∃ σ : Equiv.Perm (Fin 5),
      let C' := inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective)
      (0, s(3, 4)) ∈ monoStars C' ∧
      (2, s(1, 4)) ∈ monoStars C' ∧
      (4, s(1, 3)) ∈ monoStars C' := by
  set C := inducedPsiLabeling β f hf
  obtain ⟨hvec_dich, e, ⟨⟨re, hre⟩, hvec_e⟩, huniq_e⟩ :=
    existsUnique_core_specialVec_two_zero β f hf h2 hk3
  have ht_e : oppStarCount C e = 0 := by
    have h20 := (Prod.mk.inj hvec_e).2
    rwa [specialVec_snd] at h20
  have herase_card : ((monoStars C).erase (e, re)).card = 2 := by
    rw [Finset.card_erase_of_mem hre, hk3]
  obtain ⟨⟨u₁, ru₁⟩, ⟨u₂, ru₂⟩, hu12_p, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have hru₁_er : (u₁, ru₁) ∈ (monoStars C).erase (e, re) := herase_eq ▸ by simp
  have hru₂_er : (u₂, ru₂) ∈ (monoStars C).erase (e, re) := herase_eq ▸ by simp
  have hru₁ : (u₁, ru₁) ∈ monoStars C := Finset.mem_of_mem_erase hru₁_er
  have hru₂ : (u₂, ru₂) ∈ monoStars C := Finset.mem_of_mem_erase hru₂_er
  have hu₁_ne_e : u₁ ≠ e := fun h ↦ by
    subst h
    exact (Finset.mem_erase.mp hru₁_er).1
      (Prod.ext rfl (core_unique_of_colorType_22222 β f hf h2 hru₁ hre))
  have hu₂_ne_e : u₂ ≠ e := fun h ↦ by
    subst h
    exact (Finset.mem_erase.mp hru₂_er).1
      (Prod.ext rfl (core_unique_of_colorType_22222 β f hf h2 hru₂ hre))
  have hu₁_ne_u₂ : u₁ ≠ u₂ := fun h ↦ by
    subst h
    exact hu12_p (Prod.ext rfl (core_unique_of_colorType_22222 β f hf h2 hru₁ hru₂))
  have hs_u₁ : rootStarCount C u₁ = 0 := by
    rcases hvec_dich u₁ ⟨ru₁, hru₁⟩ with h20 | h02
    · exact absurd (huniq_e u₁ ⟨⟨ru₁, hru₁⟩, h20⟩) hu₁_ne_e
    · have h0 := (Prod.mk.inj h02).1
      rwa [specialVec_fst] at h0
  have hs_u₂ : rootStarCount C u₂ = 0 := by
    rcases hvec_dich u₂ ⟨ru₂, hru₂⟩ with h20 | h02
    · exact absurd (huniq_e u₂ ⟨⟨ru₂, hru₂⟩, h20⟩) hu₂_ne_e
    · have h0 := (Prod.mk.inj h02).1
      rwa [specialVec_fst] at h0
  have hnot_root_u : ∀ u : Fin 5, rootStarCount C u = 0 →
      ∀ (w : Fin 5) (rw' : Sym2 (Fin 5)), (w, rw') ∈ monoStars C → u ∉ rw' := by
    intro u hsu w rw' hms hu_in
    have hpos : 0 < ((monoStars C).filter (fun vr ↦ u ∈ vr.2)).card := Finset.card_pos.mpr
      ⟨(w, rw'), Finset.mem_filter.mpr ⟨hms, hu_in⟩⟩
    rw [← rootStarCount_def] at hpos
    omega
  have he_in_ru₁ : e ∈ ru₁ := by
    by_contra hnot
    have hpos : 0 < ((monoStars C).filter (fun vr ↦ vr.1 ≠ e ∧ e ∉ vr.2)).card :=
      Finset.card_pos.mpr ⟨(u₁, ru₁), Finset.mem_filter.mpr ⟨hru₁, hu₁_ne_e, hnot⟩⟩
    rw [← oppStarCount_def] at hpos
    omega
  have he_in_ru₂ : e ∈ ru₂ := by
    by_contra hnot
    have hpos : 0 < ((monoStars C).filter (fun vr ↦ vr.1 ≠ e ∧ e ∉ vr.2)).card :=
      Finset.card_pos.mpr ⟨(u₂, ru₂), Finset.mem_filter.mpr ⟨hru₂, hu₂_ne_e, hnot⟩⟩
    rw [← oppStarCount_def] at hpos
    omega
  have hrem2_card : ((Finset.univ : Finset (Fin 5)) \ {u₁, u₂, e}).card = 2 := by
    have hc3 : ({u₁, u₂, e} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu₁_ne_u₂, hu₁_ne_e]),
        Finset.card_pair hu₂_ne_e]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hc3]
  obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hrem2_card
  have hmem_pq : ∀ z : Fin 5, z ≠ u₁ → z ≠ u₂ → z ≠ e → z = p ∨ z = q := by
    intro z h1 h2 h3
    have hz : z ∈ ({p, q} : Finset (Fin 5)) :=
      hpq_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [h1, h2, h3]⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
  have hre_eq : re = s(p, q) := by
    obtain ⟨x, y, hex, hey, hxy, rfl, _⟩ := mem_monoStars.mp hre
    have hx := hmem_pq x (fun h ↦ hnot_root_u u₁ hs_u₁ e _ hre (by simp [h]))
      (fun h ↦ hnot_root_u u₂ hs_u₂ e _ hre (by simp [h])) hex.symm
    have hy := hmem_pq y (fun h ↦ hnot_root_u u₁ hs_u₁ e _ hre (by simp [h]))
      (fun h ↦ hnot_root_u u₂ hs_u₂ e _ hre (by simp [h])) hey.symm
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · rfl
    · rcases hy with rfl | rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy
  have hru₁_cases : ru₁ = s(p, e) ∨ ru₁ = s(q, e) := by
    obtain ⟨x, y, hu₁x, hu₁y, hxy, rfl, _⟩ := mem_monoStars.mp hru₁
    rcases Sym2.mem_iff.mp he_in_ru₁ with rfl | rfl
    · have hy := hmem_pq y hu₁y.symm (fun h ↦ hnot_root_u u₂ hs_u₂ u₁ _ hru₁ (by simp [h]))
        hxy.symm
      rcases hy with rfl | rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr Sym2.eq_swap
    · have hx := hmem_pq x hu₁x.symm (fun h ↦ hnot_root_u u₂ hs_u₂ u₁ _ hru₁ (by simp [h])) hxy
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hru₂_cases : ru₂ = s(p, e) ∨ ru₂ = s(q, e) := by
    obtain ⟨x, y, hu₂x, hu₂y, hxy, rfl, _⟩ := mem_monoStars.mp hru₂
    rcases Sym2.mem_iff.mp he_in_ru₂ with rfl | rfl
    · have hy := hmem_pq y (fun h ↦ hnot_root_u u₁ hs_u₁ u₂ _ hru₂ (by simp [h]))
        hu₂y.symm hxy.symm
      rcases hy with rfl | rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr Sym2.eq_swap
    · have hx := hmem_pq x (fun h ↦ hnot_root_u u₁ hs_u₁ u₂ _ hru₂ (by simp [h])) hu₂x.symm hxy
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hsurj_of_bd : ∀ (b d : Fin 5), (b = p ∧ d = q ∨ b = q ∧ d = p) →
      ∀ w : Fin 5, w = u₁ ∨ w = b ∨ w = u₂ ∨ w = d ∨ w = e := by
    intro b d hbd w
    by_cases hw3 : w ∈ ({u₁, u₂, e} : Finset (Fin 5))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
      rcases hw3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rcases hmem_pq w (fun h ↦ hw3 (by simp [h]))
        (fun h ↦ hw3 (by simp [h])) (fun h ↦ hw3 (by simp [h])) with rfl | rfl
      · rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl rfl)
  have hru_ne : ru₁ ≠ ru₂ := by
    intro hsame
    have hnot_same : ∀ (b d : Fin 5), (b = p ∧ d = q ∨ b = q ∧ d = p) →
        ru₁ = s(b, e) → ru₂ = s(b, e) → False := by
      intro b d hbd hru1_eq hru2_eq
      have hre_bd : re = s(b, d) := by
        rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hre_eq
        · exact hre_eq.trans Sym2.eq_swap
      let σ := permOfSurj5 u₁ b u₂ d e (hsurj_of_bd b d hbd)
      let f' := f ∘ σ
      have hf' : Function.Injective f' := hf.comp σ.injective
      set C' := inducedPsiLabeling β f' hf'
      have h2' : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
          (Finset.univ.filter (fun e' ↦ C' e' = C' e)).card = 2 :=
        colorType_22222_comp_perm β f hf σ h2
      have hk3' : (monoStars C').card = 3 :=
        (card_monoStars_comp_perm β f hf σ).trans hk3
      have hms0 : (0, s(1, 4)) ∈ monoStars C' := by
        refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
        change (σ 0, s(σ 1, σ 4)) ∈ monoStars C
        have hs0 : σ 0 = u₁ := by simp [σ]
        have hs1 : σ 1 = b := by simp [σ]
        have hs4 : σ 4 = e := by simp [σ]
        rw [hs0, hs1, hs4, ← hru1_eq]
        exact hru₁
      have hms2 : (2, s(1, 4)) ∈ monoStars C' := by
        refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
        change (σ 2, s(σ 1, σ 4)) ∈ monoStars C
        have hs2 : σ 2 = u₂ := by simp [σ]
        have hs1 : σ 1 = b := by simp [σ]
        have hs4 : σ 4 = e := by simp [σ]
        rw [hs2, hs1, hs4, ← hru2_eq]
        exact hru₂
      have hms4 : (4, s(1, 3)) ∈ monoStars C' := by
        refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
        change (σ 4, s(σ 1, σ 3)) ∈ monoStars C
        have hs4 : σ 4 = e := by simp [σ]
        have hs1 : σ 1 = b := by simp [σ]
        have hs3 : σ 3 = d := by simp [σ]
        rw [hs4, hs1, hs3, ← hre_bd]
        exact hre
      have hc01_04 : C' k5e01 = C' k5e04 := col_eq_of_monoStar hms0 (by decide) (by decide)
      have hc12_24 : C' k5e12 = C' k5e24 :=
        (congrArg C' (Subtype.ext Sym2.eq_swap)).trans
          (col_eq_of_monoStar hms2 (by decide) (by decide))
      have hc14_34 : C' k5e14 = C' k5e34 :=
        (congrArg C' (Subtype.ext Sym2.eq_swap)).trans
          ((col_eq_of_monoStar hms4 (by decide) (by decide)).trans
            (congrArg C' (Subtype.ext Sym2.eq_swap)))
      have hno_3_core : ∀ r', (3, r') ∉ monoStars C' := by
        intro r' hr3'
        let S4 : Finset (Fin 5 × Sym2 (Fin 5)) :=
          {(0, s(1, 4)), (2, s(1, 4)), (4, s(1, 3)), (3, r')}
        have hsub4 : S4 ⊆ monoStars C' := by
          intro z hz
          simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hms0
          · exact hms2
          · exact hms4
          · exact hr3'
        have hc4 : S4.card = 4 := by
          dsimp only [S4]
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp),
            Finset.card_pair (by simp)]
        have hle := Finset.card_le_card hsub4
        rw [hc4, hk3'] at hle
        omega
      obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' k5e03
      rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_three_same_color h2' (by decide) hc01_04 hw_col (by decide) (by decide)
      · have hm0 : (0, s(2, 3)) ∈ monoStars C' :=
          mem_monoStars.mpr ⟨2, 3, by decide, by decide, by decide, rfl, hw_col⟩
        exact (by decide : (s(2, 3) : Sym2 (Fin 5)) ≠ s(1, 4))
          (core_unique_of_colorType_22222 β f' hf' h2' hm0 hms0)
      · exact hw_ne rfl
      · exact no_three_same_color h2' (by decide) hc01_04.symm hw_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc12_24 hw_col (by decide) (by decide)
      · exact hno_3_core s(0, 1) (mem_monoStars.mpr ⟨0, 1, by decide, by decide, by decide, rfl,
          (congrArg C' (Subtype.ext Sym2.eq_swap)).trans
            (hw_col.symm.trans (congrArg C' (Subtype.ext Sym2.eq_swap)))⟩)
      · exact no_three_same_color h2' (by decide) hc14_34 hw_col (by decide) (by decide)
      · exact hno_3_core s(0, 2) (mem_monoStars.mpr ⟨0, 2, by decide, by decide, by decide, rfl,
          (congrArg C' (Subtype.ext Sym2.eq_swap)).trans
            (hw_col.symm.trans (congrArg C' (Subtype.ext Sym2.eq_swap)))⟩)
      · exact no_three_same_color h2' (by decide) hc12_24.symm hw_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc14_34.symm hw_col (by decide) (by decide)
    rcases hru₁_cases with h1 | h1
    · exact hnot_same p q (Or.inl ⟨rfl, rfl⟩) h1 (hsame ▸ h1)
    · exact hnot_same q p (Or.inr ⟨rfl, rfl⟩) h1 (hsame ▸ h1)
  have hbuild : ∀ (b d : Fin 5), (b = p ∧ d = q ∨ b = q ∧ d = p) →
      ru₁ = s(d, e) → ru₂ = s(b, e) →
      ∃ σ : Equiv.Perm (Fin 5),
        let C' := inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective)
        (0, s(3, 4)) ∈ monoStars C' ∧
        (2, s(1, 4)) ∈ monoStars C' ∧
        (4, s(1, 3)) ∈ monoStars C' := by
    intro b d hbd hru1_eq hru2_eq
    have hre_bd : re = s(b, d) := by
      rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hre_eq
      · exact hre_eq.trans Sym2.eq_swap
    let σ := permOfSurj5 u₁ b u₂ d e (hsurj_of_bd b d hbd)
    refine ⟨σ, ?_, ?_, ?_⟩
    · refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
      change (σ 0, s(σ 3, σ 4)) ∈ monoStars C
      have hs0 : σ 0 = u₁ := by simp [σ]
      have hs3 : σ 3 = d := by simp [σ]
      have hs4 : σ 4 = e := by simp [σ]
      rw [hs0, hs3, hs4, ← hru1_eq]
      exact hru₁
    · refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
      change (σ 2, s(σ 1, σ 4)) ∈ monoStars C
      have hs2 : σ 2 = u₂ := by simp [σ]
      have hs1 : σ 1 = b := by simp [σ]
      have hs4 : σ 4 = e := by simp [σ]
      rw [hs2, hs1, hs4, ← hru2_eq]
      exact hru₂
    · refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
      change (σ 4, s(σ 1, σ 3)) ∈ monoStars C
      have hs4 : σ 4 = e := by simp [σ]
      have hs1 : σ 1 = b := by simp [σ]
      have hs3 : σ 3 = d := by simp [σ]
      rw [hs4, hs1, hs3, ← hre_bd]
      exact hre
  rcases hru₁_cases with h1 | h1
  · rcases hru₂_cases with h2 | h2
    · exact absurd (h1.trans h2.symm) hru_ne
    · exact hbuild q p (Or.inr ⟨rfl, rfl⟩) h1 h2
  · rcases hru₂_cases with h2 | h2
    · exact hbuild p q (Or.inl ⟨rfl, rfl⟩) h1 h2
    · exact absurd (h1.trans h2.symm) hru_ne

/-! ### Case-by-case classification for $k \in \{0, 1, 3\}$ -/

private lemma check_fin5_pred {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ c : Fin 5, P c := by
  intro c
  fin_cases c
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Classification of `(2, 2, 2, 2, 2)` copies of $K_5$ under $\psi_\beta$ with `k = 0`
monochromatic copies of $K_{1,2}$ (first graph in Figure 3.2). -/
theorem classify_zero_stars (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (hk0 : (monoStars (inducedPsiLabeling β f hf)).card = 0) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₁ =
        inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₂ ↔
        fig32ZeroStars e₁ = fig32ZeroStars e₂ := by
  have hno_star_orig : ∀ (v : Fin 5) (r : Sym2 (Fin 5)),
      (v, r) ∉ monoStars (inducedPsiLabeling β f hf) := by
    intro v r hmem
    have hpos : 0 < (monoStars (inducedPsiLabeling β f hf)).card :=
      Finset.card_pos.mpr ⟨(v, r), hmem⟩
    omega
  have hex_step1 : ∃ σ₁ : Equiv.Perm (Fin 5),
      inducedPsiLabeling β (f ∘ σ₁) (hf.comp σ₁.injective) k5e01 =
        inducedPsiLabeling β (f ∘ σ₁) (hf.comp σ₁.injective) k5e24 := by
    set C := inducedPsiLabeling β f hf
    have hswap : ∀ {u v : Fin 5} (huv : u ≠ v),
        C ⟨s(v, u), huv.symm⟩ = C ⟨s(u, v), huv⟩ :=
      fun huv ↦ congrArg C (Subtype.ext Sym2.eq_swap)
    have href : ∀ (v a b : Fin 5) (hva : v ≠ a) (hvb : v ≠ b),
        a ≠ b → C ⟨s(v, a), hva⟩ = C ⟨s(v, b), hvb⟩ → False :=
      fun v a b hva hvb hab hc ↦
        hno_star_orig v s(a, b) (mem_monoStars.mpr ⟨a, b, hva, hvb, hab, rfl, hc⟩)
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2 k5e01
    rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw_ne
    · exact absurd hw_col.symm (href 0 1 2 (by decide) (by decide) (by decide))
    · exact absurd hw_col.symm (href 0 1 3 (by decide) (by decide) (by decide))
    · exact absurd hw_col.symm (href 0 1 4 (by decide) (by decide) (by decide))
    · exact absurd ((hswap (by decide : (0 : Fin 5) ≠ 1)).trans hw_col.symm)
        (href 1 0 2 (by decide) (by decide) (by decide))
    · exact absurd ((hswap (by decide : (0 : Fin 5) ≠ 1)).trans hw_col.symm)
        (href 1 0 3 (by decide) (by decide) (by decide))
    · exact absurd ((hswap (by decide : (0 : Fin 5) ≠ 1)).trans hw_col.symm)
        (href 1 0 4 (by decide) (by decide) (by decide))
    · refine ⟨Equiv.swap 3 4, ?_⟩
      change inducedPsiLabeling β (f ∘ Equiv.swap 3 4) _ ⟨s(0, 1), by decide⟩ =
        inducedPsiLabeling β (f ∘ Equiv.swap 3 4) _ ⟨s(2, 4), by decide⟩
      rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk]
      have h1 : (f ∘ Equiv.swap 3 4) 0 = f 0 := rfl
      have h2' : (f ∘ Equiv.swap 3 4) 1 = f 1 := rfl
      have h3 : (f ∘ Equiv.swap 3 4) 2 = f 2 := rfl
      have h4 : (f ∘ Equiv.swap 3 4) 4 = f 3 := rfl
      rw [h1, h2', h3, h4]
      dsimp only [C, k5e01, k5e23] at hw_col
      rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk] at hw_col
      exact hw_col.symm
    · exact ⟨Equiv.refl (Fin 5), hw_col.symm⟩
    · refine ⟨Equiv.swap 2 3, ?_⟩
      change inducedPsiLabeling β (f ∘ Equiv.swap 2 3) _ ⟨s(0, 1), by decide⟩ =
        inducedPsiLabeling β (f ∘ Equiv.swap 2 3) _ ⟨s(2, 4), by decide⟩
      rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk]
      have h1 : (f ∘ Equiv.swap 2 3) 0 = f 0 := rfl
      have h2' : (f ∘ Equiv.swap 2 3) 1 = f 1 := rfl
      have h3 : (f ∘ Equiv.swap 2 3) 2 = f 3 := rfl
      have h4 : (f ∘ Equiv.swap 2 3) 4 = f 4 := rfl
      rw [h1, h2', h3, h4]
      dsimp only [C, k5e01, k5e34] at hw_col
      rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk] at hw_col
      exact hw_col.symm
  obtain ⟨σ₁, hc01_24_1⟩ := hex_step1
  let f₁ := f ∘ σ₁
  have hf₁ : Function.Injective f₁ := hf.comp σ₁.injective
  have h2_1 := colorType_22222_comp_perm β f hf σ₁ h2
  have hk0_1 : (monoStars (inducedPsiLabeling β f₁ hf₁)).card = 0 :=
    (card_monoStars_comp_perm β f hf σ₁).trans hk0
  have hex_step2 : ∃ σ₂ : Equiv.Perm (Fin 5),
      let C₂ := inducedPsiLabeling β (f₁ ∘ σ₂) (hf₁.comp σ₂.injective)
      C₂ k5e01 = C₂ k5e24 ∧ C₂ k5e03 = C₂ k5e12 := by
    set C₁ := inducedPsiLabeling β f₁ hf₁
    have h2_1' : ∀ e, (Finset.univ.filter (fun e' ↦ C₁ e' = C₁ e)).card = 2 := h2_1
    have hno1 : ∀ (v a b : Fin 5) (hva : v ≠ a) (hvb : v ≠ b),
        a ≠ b → C₁ ⟨s(v, a), hva⟩ = C₁ ⟨s(v, b), hvb⟩ → False := by
      intro v a b hva hvb hab hc
      have hpos : 0 < (monoStars C₁).card := Finset.card_pos.mpr
        ⟨(v, s(a, b)), mem_monoStars.mpr ⟨a, b, hva, hvb, hab, rfl, hc⟩⟩
      omega
    have hswap : ∀ {u v : Fin 5} (huv : u ≠ v),
        C₁ ⟨s(v, u), huv.symm⟩ = C₁ ⟨s(u, v), huv⟩ :=
      fun huv ↦ congrArg C₁ (Subtype.ext Sym2.eq_swap)
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2_1' k5e03
    rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hno1 0 1 3 (by decide) (by decide) (by decide) hw_col)
    · exact False.elim (hno1 0 2 3 (by decide) (by decide) (by decide) hw_col)
    · exact absurd rfl hw_ne
    · exact False.elim (hno1 0 3 4 (by decide) (by decide) (by decide) hw_col.symm)
    · exact ⟨Equiv.refl (Fin 5), hc01_24_1, hw_col.symm⟩
    · exact False.elim (hno1 3 0 1 (by decide) (by decide) (by decide)
        ((hswap (by decide : (0 : Fin 5) ≠ 3)).trans
          (hw_col.symm.trans (hswap (by decide : (1 : Fin 5) ≠ 3)).symm)))
    · refine ⟨Equiv.swap 2 4, ?_, ?_⟩
      · change inducedPsiLabeling β (f₁ ∘ Equiv.swap 2 4) _ ⟨s(0, 1), by decide⟩ =
          inducedPsiLabeling β (f₁ ∘ Equiv.swap 2 4) _ ⟨s(2, 4), by decide⟩
        rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk]
        have s0 : (f₁ ∘ Equiv.swap 2 4) 0 = f₁ 0 := rfl
        have s1 : (f₁ ∘ Equiv.swap 2 4) 1 = f₁ 1 := rfl
        have s2 : (f₁ ∘ Equiv.swap 2 4) 2 = f₁ 4 := rfl
        have s4 : (f₁ ∘ Equiv.swap 2 4) 4 = f₁ 2 := rfl
        rw [s0, s1, s2, s4, psiVal_symm β (f₁ 4) (f₁ 2)]
        dsimp only [C₁, k5e01, k5e24] at hc01_24_1
        rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk] at hc01_24_1
        exact hc01_24_1
      · change inducedPsiLabeling β (f₁ ∘ Equiv.swap 2 4) _ ⟨s(0, 3), by decide⟩ =
          inducedPsiLabeling β (f₁ ∘ Equiv.swap 2 4) _ ⟨s(1, 2), by decide⟩
        rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk]
        have s0 : (f₁ ∘ Equiv.swap 2 4) 0 = f₁ 0 := rfl
        have s3 : (f₁ ∘ Equiv.swap 2 4) 3 = f₁ 3 := rfl
        have s1 : (f₁ ∘ Equiv.swap 2 4) 1 = f₁ 1 := rfl
        have s2 : (f₁ ∘ Equiv.swap 2 4) 2 = f₁ 4 := rfl
        rw [s0, s3, s1, s2]
        dsimp only [C₁, k5e03, k5e14] at hw_col
        rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk] at hw_col
        exact hw_col.symm
    · exact False.elim (hno1 3 0 2 (by decide) (by decide) (by decide)
        ((hswap (by decide : (0 : Fin 5) ≠ 3)).trans
          (hw_col.symm.trans (hswap (by decide : (2 : Fin 5) ≠ 3)).symm)))
    · exact False.elim
        (no_three_same_color h2_1' (by decide) hc01_24_1.symm hw_col (by decide) (by decide))
    · exact False.elim (hno1 3 0 4 (by decide) (by decide) (by decide)
        ((hswap (by decide : (0 : Fin 5) ≠ 3)).trans hw_col.symm))
  obtain ⟨σ₂, hc01_24, hc03_12⟩ := hex_step2
  let σ := σ₁ * σ₂
  set C' := inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective)
  have h2' : ∀ e, (Finset.univ.filter (fun e' ↦ C' e' = C' e)).card = 2 :=
    colorType_22222_comp_perm β f hf σ h2
  have hk0' : (monoStars C').card = 0 := (card_monoStars_comp_perm β f hf σ).trans hk0
  have hno' : ∀ (v a b : Fin 5) (hva : v ≠ a) (hvb : v ≠ b),
      a ≠ b → C' ⟨s(v, a), hva⟩ = C' ⟨s(v, b), hvb⟩ → False := by
    intro v a b hva hvb hab hc
    have hpos : 0 < (monoStars C').card := Finset.card_pos.mpr
      ⟨(v, s(a, b)), mem_monoStars.mpr ⟨a, b, hva, hvb, hab, rfl, hc⟩⟩
    omega
  have hswap' : ∀ {u v : Fin 5} (huv : u ≠ v),
      C' ⟨s(v, u), huv.symm⟩ = C' ⟨s(u, v), huv⟩ :=
    fun huv ↦ congrArg C' (Subtype.ext Sym2.eq_swap)
  change C' k5e01 = C' k5e24 at hc01_24
  change C' k5e03 = C' k5e12 at hc03_12
  have hc02_34 : C' k5e02 = C' k5e34 := by
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' k5e02
    rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hno' 0 1 2 (by decide) (by decide) (by decide) hw_col)
    · exact absurd rfl hw_ne
    · exact False.elim (hno' 0 2 3 (by decide) (by decide) (by decide) hw_col.symm)
    · exact False.elim (hno' 0 2 4 (by decide) (by decide) (by decide) hw_col.symm)
    · exact False.elim
        (no_three_same_color h2' (by decide) hc03_12.symm hw_col (by decide) (by decide))
    · exfalso
      have hc04_23 : C' k5e04 = C' k5e23 := by
        obtain ⟨w', hw'_ne, hw'_col⟩ := exists_partner h2' k5e04
        rcases k5_edge_cases w' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hno' 0 1 4 (by decide) (by decide) (by decide) hw'_col)
        · exact False.elim (hno' 0 2 4 (by decide) (by decide) (by decide) hw'_col)
        · exact False.elim (hno' 0 3 4 (by decide) (by decide) (by decide) hw'_col)
        · exact absurd rfl hw'_ne
        · exact False.elim
            (no_three_same_color h2' (by decide) hc03_12.symm hw'_col (by decide) (by decide))
        · exact False.elim
            (no_three_same_color h2' (by decide) hw_col hw'_col (by decide) (by decide))
        · exact False.elim (hno' 4 0 1 (by decide) (by decide) (by decide)
            ((hswap' (by decide : (0 : Fin 5) ≠ 4)).trans
              (hw'_col.symm.trans (hswap' (by decide : (1 : Fin 5) ≠ 4)).symm)))
        · exact hw'_col.symm
        · exact False.elim
            (no_three_same_color h2' (by decide) hc01_24.symm hw'_col (by decide) (by decide))
        · exact False.elim (hno' 4 0 3 (by decide) (by decide) (by decide)
            ((hswap' (by decide : (0 : Fin 5) ≠ 4)).trans
              (hw'_col.symm.trans (hswap' (by decide : (3 : Fin 5) ≠ 4)).symm)))
      obtain ⟨w'', hw''_ne, hw''_col⟩ := exists_partner h2' k5e14
      rcases k5_edge_cases w'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_three_same_color h2' (by decide) hc01_24 hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hw_col.symm hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc03_12 hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc04_23 hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc03_12.symm hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hw_col hw''_col (by decide) (by decide)
      · exact hw''_ne rfl
      · exact no_three_same_color h2' (by decide) hc04_23.symm hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc01_24.symm hw''_col (by decide) (by decide)
      · exact hno' 4 1 3 (by decide) (by decide) (by decide)
          ((hswap' (by decide : (1 : Fin 5) ≠ 4)).trans
            (hw''_col.symm.trans (hswap' (by decide : (3 : Fin 5) ≠ 4)).symm))
    · exfalso
      obtain ⟨w', hw'_ne, hw'_col⟩ := exists_partner h2' k5e34
      rcases k5_edge_cases w' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_three_same_color h2' (by decide) hc01_24 hw'_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hw_col.symm hw'_col (by decide) (by decide)
      · exact hno' 3 0 4 (by decide) (by decide) (by decide)
          ((hswap' (by decide : (0 : Fin 5) ≠ 3)).trans hw'_col)
      · exact hno' 4 0 3 (by decide) (by decide) (by decide)
          ((hswap' (by decide : (0 : Fin 5) ≠ 4)).trans
            (hw'_col.trans (hswap' (by decide : (3 : Fin 5) ≠ 4)).symm))
      · exact no_three_same_color h2' (by decide) hc03_12.symm hw'_col (by decide) (by decide)
      · exact hno' 3 1 4 (by decide) (by decide) (by decide)
          ((hswap' (by decide : (1 : Fin 5) ≠ 3)).trans hw'_col)
      · exact no_three_same_color h2' (by decide) hw_col hw'_col (by decide) (by decide)
      · exact hno' 3 2 4 (by decide) (by decide) (by decide)
          ((hswap' (by decide : (2 : Fin 5) ≠ 3)).trans hw'_col)
      · exact no_three_same_color h2' (by decide) hc01_24.symm hw'_col (by decide) (by decide)
      · exact hw'_ne rfl
    · exact False.elim (hno' 2 0 3 (by decide) (by decide) (by decide)
        ((hswap' (by decide : (0 : Fin 5) ≠ 2)).trans hw_col.symm))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc01_24.symm hw_col (by decide) (by decide))
    · exact hw_col.symm
  have hc04_13 : C' k5e04 = C' k5e13 := by
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' k5e04
    rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hno' 0 1 4 (by decide) (by decide) (by decide) hw_col)
    · exact False.elim (hno' 0 2 4 (by decide) (by decide) (by decide) hw_col)
    · exact False.elim (hno' 0 3 4 (by decide) (by decide) (by decide) hw_col)
    · exact absurd rfl hw_ne
    · exact False.elim
        (no_three_same_color h2' (by decide) hc03_12.symm hw_col (by decide) (by decide))
    · exact hw_col.symm
    · exact False.elim (hno' 4 0 1 (by decide) (by decide) (by decide)
        ((hswap' (by decide : (0 : Fin 5) ≠ 4)).trans
          (hw_col.symm.trans (hswap' (by decide : (1 : Fin 5) ≠ 4)).symm)))
    · exfalso
      obtain ⟨w'', hw''_ne, hw''_col⟩ := exists_partner h2' k5e14
      rcases k5_edge_cases w'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_three_same_color h2' (by decide) hc01_24 hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc02_34 hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc03_12 hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hw_col.symm hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc03_12.symm hw''_col (by decide) (by decide)
      · exact hno' 1 3 4 (by decide) (by decide) (by decide) hw''_col
      · exact hw''_ne rfl
      · exact no_three_same_color h2' (by decide) hw_col hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc01_24.symm hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc02_34.symm hw''_col (by decide) (by decide)
    · exact False.elim
        (no_three_same_color h2' (by decide) hc01_24.symm hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc02_34.symm hw_col (by decide) (by decide))
  refine ⟨σ, color_iff_of_four_pairs h2'
    ![k5e01, k5e02, k5e03, k5e04, k5e14] ![k5e24, k5e34, k5e12, k5e13, k5e23]
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    hc01_24 hc02_34 hc03_12 hc04_13⟩

/-- Classification of `(2, 2, 2, 2, 2)` copies of $K_5$ under $\psi_\beta$ with `k = 1`
monochromatic copy of $K_{1,2}$ (second graph in Figure 3.2). -/
theorem classify_one_star (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (hk1 : (monoStars (inducedPsiLabeling β f hf)).card = 1) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₁ =
        inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₂ ↔
        fig32OneStar e₁ = fig32OneStar e₂ := by
  set C := inducedPsiLabeling β f hf
  obtain ⟨⟨c₀, rc₀⟩, hms_eq1⟩ := Finset.card_eq_one.mp hk1
  have hrc₀ : (c₀, rc₀) ∈ monoStars C := hms_eq1 ▸ Finset.mem_singleton_self _
  obtain ⟨b₀, e₀, hcb₀, hce₀, hbe₀, rfl, _⟩ := mem_monoStars.mp hrc₀
  have hrem2_card : ((Finset.univ : Finset (Fin 5)) \ {b₀, c₀, e₀}).card = 2 := by
    have hc3 : ({b₀, c₀, e₀} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcb₀.symm, hbe₀]), Finset.card_pair hce₀]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hc3]
  obtain ⟨a₀, d₀, _, had_eq⟩ := Finset.card_eq_two.mp hrem2_card
  have hsurj₁ : ∀ w : Fin 5, w = a₀ ∨ w = b₀ ∨ w = c₀ ∨ w = d₀ ∨ w = e₀ := by
    intro w
    by_cases hw3 : w ∈ ({b₀, c₀, e₀} : Finset (Fin 5))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
      rcases hw3 with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · have hw2 : w ∈ ({a₀, d₀} : Finset (Fin 5)) :=
        had_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  let σ₁ := permOfSurj5 a₀ b₀ c₀ d₀ e₀ hsurj₁
  let f₁ := f ∘ σ₁
  have hf₁ : Function.Injective f₁ := hf.comp σ₁.injective
  have h2_1 := colorType_22222_comp_perm β f hf σ₁ h2
  have hk1_1 : (monoStars (inducedPsiLabeling β f₁ hf₁)).card = 1 :=
    (card_monoStars_comp_perm β f hf σ₁).trans hk1
  have hms2_1 : (2, s(1, 4)) ∈ monoStars (inducedPsiLabeling β f₁ hf₁) := by
    refine (mem_monoStars_comp_perm β f hf σ₁).mpr ?_
    change (σ₁ 2, s(σ₁ 1, σ₁ 4)) ∈ monoStars C
    have s2 : σ₁ 2 = c₀ := by simp [σ₁]
    have s1 : σ₁ 1 = b₀ := by simp [σ₁]
    have s4 : σ₁ 4 = e₀ := by simp [σ₁]
    rw [s2, s1, s4]
    exact hrc₀
  have hex_step2 : ∃ σ₂ : Equiv.Perm (Fin 5),
      let C₂ := inducedPsiLabeling β (f₁ ∘ σ₂) (hf₁.comp σ₂.injective)
      (2, s(1, 4)) ∈ monoStars C₂ ∧ C₂ k5e02 = C₂ k5e34 := by
    set C₁ := inducedPsiLabeling β f₁ hf₁
    have h2_1' : ∀ e, (Finset.univ.filter (fun e' ↦ C₁ e' = C₁ e)).card = 2 := h2_1
    have hms_eq1' : monoStars C₁ = {(2, s(1, 4))} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hms2_1)
        (by simp [hk1_1])).symm
    have href1 : ∀ (v a b : Fin 5) (hva : v ≠ a) (hvb : v ≠ b),
        a ≠ b → ¬ (v = 2 ∧ s(a, b) = s(1, 4)) →
        C₁ ⟨s(v, a), hva⟩ = C₁ ⟨s(v, b), hvb⟩ → False := by
      intro v a b hva hvb hab hnot hc
      have hm : (v, s(a, b)) ∈ ({(2, s(1, 4))} : Finset _) :=
        hms_eq1' ▸ mem_monoStars.mpr ⟨a, b, hva, hvb, hab, rfl, hc⟩
      exact hnot (Prod.mk.inj (Finset.mem_singleton.mp hm))
    have hc12_24 : C₁ k5e12 = C₁ k5e24 :=
      (congrArg C₁ (Subtype.ext Sym2.eq_swap)).trans
        (col_eq_of_monoStar hms2_1 (by decide) (by decide))
    have hswap : ∀ {u v : Fin 5} (huv : u ≠ v),
        C₁ ⟨s(v, u), huv.symm⟩ = C₁ ⟨s(u, v), huv⟩ :=
      fun huv ↦ congrArg C₁ (Subtype.ext Sym2.eq_swap)
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2_1' k5e02
    rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim
        (href1 0 1 2 (by decide) (by decide) (by decide) (by decide) hw_col)
    · exact absurd rfl hw_ne
    · exact False.elim
        (href1 0 2 3 (by decide) (by decide) (by decide) (by decide) hw_col.symm)
    · exact False.elim
        (href1 0 2 4 (by decide) (by decide) (by decide) (by decide) hw_col.symm)
    · exact False.elim
        (no_three_same_color h2_1' (by decide) hc12_24 hw_col (by decide) (by decide))
    · refine ⟨Equiv.swap 1 4, ?_, ?_⟩
      · refine (mem_monoStars_comp_perm β f₁ hf₁ (Equiv.swap 1 4)).mpr ?_
        convert hms2_1 using 1
        decide
      · change inducedPsiLabeling β (f₁ ∘ Equiv.swap 1 4) _ ⟨s(0, 2), by decide⟩ =
          inducedPsiLabeling β (f₁ ∘ Equiv.swap 1 4) _ ⟨s(3, 4), by decide⟩
        rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk]
        have s0 : (f₁ ∘ Equiv.swap 1 4) 0 = f₁ 0 := rfl
        have s2 : (f₁ ∘ Equiv.swap 1 4) 2 = f₁ 2 := rfl
        have s3 : (f₁ ∘ Equiv.swap 1 4) 3 = f₁ 3 := rfl
        have s4 : (f₁ ∘ Equiv.swap 1 4) 4 = f₁ 1 := rfl
        rw [s0, s2, s3, s4, psiVal_symm β (f₁ 3) (f₁ 1)]
        dsimp only [C₁, k5e02, k5e13] at hw_col
        rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk] at hw_col
        exact hw_col.symm
    · exact False.elim (forbid_k5_pattern1 β (hf₁.ne (by decide : (1 : Fin 5) ≠ 4))
        ⟨(psiVal_symm β (f₁ 2) (f₁ 0)).trans
          (by simpa [C₁, k5e02, k5e14] using hw_col.symm),
         (psiVal_symm β (f₁ 2) (f₁ 1)).trans
          (by simpa [C₁, k5e12, k5e24] using hc12_24)⟩)
    · exact False.elim (href1 2 0 3 (by decide) (by decide) (by decide) (by decide)
        ((hswap (by decide : (0 : Fin 5) ≠ 2)).trans hw_col.symm))
    · exact False.elim
        (no_three_same_color h2_1' (by decide) hc12_24.symm hw_col (by decide) (by decide))
    · exact ⟨Equiv.refl (Fin 5), hms2_1, hw_col.symm⟩
  obtain ⟨σ₂, hms2', hc02_34⟩ := hex_step2
  let σ := σ₁ * σ₂
  let f' := f ∘ σ
  have hf' : Function.Injective f' := hf.comp σ.injective
  set C' := inducedPsiLabeling β f' hf'
  have h2' : ∀ e, (Finset.univ.filter (fun e' ↦ C' e' = C' e)).card = 2 :=
    colorType_22222_comp_perm β f hf σ h2
  have hk1' : (monoStars C').card = 1 := (card_monoStars_comp_perm β f hf σ).trans hk1
  change (2, s(1, 4)) ∈ monoStars C' at hms2'
  change C' k5e02 = C' k5e34 at hc02_34
  have hms_eq1' : monoStars C' = {(2, s(1, 4))} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hms2')
      (by simp [hk1'])).symm
  have href' : ∀ (v a b : Fin 5) (hva : v ≠ a) (hvb : v ≠ b),
      a ≠ b → ¬ (v = 2 ∧ s(a, b) = s(1, 4)) →
      C' ⟨s(v, a), hva⟩ = C' ⟨s(v, b), hvb⟩ → False := by
    intro v a b hva hvb hab hnot hc
    have hm : (v, s(a, b)) ∈ ({(2, s(1, 4))} : Finset _) :=
      hms_eq1' ▸ mem_monoStars.mpr ⟨a, b, hva, hvb, hab, rfl, hc⟩
    exact hnot (Prod.mk.inj (Finset.mem_singleton.mp hm))
  have hswap' : ∀ {u v : Fin 5} (huv : u ≠ v),
      C' ⟨s(v, u), huv.symm⟩ = C' ⟨s(u, v), huv⟩ :=
    fun huv ↦ congrArg C' (Subtype.ext Sym2.eq_swap)
  have hc12_24 : C' k5e12 = C' k5e24 :=
    (hswap' (by decide : (1 : Fin 5) ≠ 2)).symm.trans
      (col_eq_of_monoStar hms2' (by decide) (by decide))
  have hc01_23 : C' k5e01 = C' k5e23 := by
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' k5e23
    rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw_col
    · exact False.elim
        (no_three_same_color h2' (by decide) hc02_34 hw_col (by decide) (by decide))
    · exact False.elim (href' 3 0 2 (by decide) (by decide) (by decide) (by decide)
        ((hswap' (by decide : (0 : Fin 5) ≠ 3)).trans
          (hw_col.trans (hswap' (by decide : (2 : Fin 5) ≠ 3)).symm)))
    · exfalso
      obtain ⟨w'', hw''_ne, hw''_col⟩ := exists_partner h2' k5e01
      rcases k5_edge_cases w'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hw''_ne rfl
      · exact no_three_same_color h2' (by decide) hc02_34 hw''_col (by decide) (by decide)
      · exact href' 0 1 3 (by decide) (by decide) (by decide) (by decide) hw''_col.symm
      · exact no_three_same_color h2' (by decide) hw_col hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc12_24 hw''_col (by decide) (by decide)
      · exact href' 1 0 3 (by decide) (by decide) (by decide) (by decide)
          ((hswap' (by decide : (0 : Fin 5) ≠ 1)).trans hw''_col.symm)
      · exact href' 1 0 4 (by decide) (by decide) (by decide) (by decide)
          ((hswap' (by decide : (0 : Fin 5) ≠ 1)).trans hw''_col.symm)
      · exact no_three_same_color h2' (by decide) hw_col.symm hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc12_24.symm hw''_col (by decide) (by decide)
      · exact no_three_same_color h2' (by decide) hc02_34.symm hw''_col (by decide) (by decide)
    · exact False.elim
        (no_three_same_color h2' (by decide) hc12_24 hw_col (by decide) (by decide))
    · exact False.elim (href' 3 1 2 (by decide) (by decide) (by decide) (by decide)
        ((hswap' (by decide : (1 : Fin 5) ≠ 3)).trans
          (hw_col.trans (hswap' (by decide : (2 : Fin 5) ≠ 3)).symm)))
    · exact False.elim (forbid_k5_pattern1 β (hf'.ne (by decide : (1 : Fin 5) ≠ 4))
        ⟨by simpa [C', k5e23, k5e14] using hw_col.symm,
         (psiVal_symm β (f' 2) (f' 1)).trans (by simpa [C', k5e12, k5e24] using hc12_24)⟩)
    · exact absurd rfl hw_ne
    · exact False.elim
        (no_three_same_color h2' (by decide) hc12_24.symm hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc02_34.symm hw_col (by decide) (by decide))
  have hc04_13 : C' k5e04 = C' k5e13 := by
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' k5e04
    rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim
        (no_three_same_color h2' (by decide) hc01_23 hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc02_34 hw_col (by decide) (by decide))
    · exact False.elim
        (href' 0 3 4 (by decide) (by decide) (by decide) (by decide) hw_col)
    · exact absurd rfl hw_ne
    · exact False.elim
        (no_three_same_color h2' (by decide) hc12_24 hw_col (by decide) (by decide))
    · exact hw_col.symm
    · exact False.elim (href' 4 0 1 (by decide) (by decide) (by decide) (by decide)
        ((hswap' (by decide : (0 : Fin 5) ≠ 4)).trans
          (hw_col.symm.trans (hswap' (by decide : (1 : Fin 5) ≠ 4)).symm)))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc01_23.symm hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc12_24.symm hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc02_34.symm hw_col (by decide) (by decide))
  have hc03_14 : C' k5e03 = C' k5e14 := by
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' k5e03
    rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim
        (no_three_same_color h2' (by decide) hc01_23 hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc02_34 hw_col (by decide) (by decide))
    · exact absurd rfl hw_ne
    · exact False.elim
        (no_three_same_color h2' (by decide) hc04_13 hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc12_24 hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc04_13.symm hw_col (by decide) (by decide))
    · exact hw_col.symm
    · exact False.elim
        (no_three_same_color h2' (by decide) hc01_23.symm hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc12_24.symm hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc02_34.symm hw_col (by decide) (by decide))
  refine ⟨σ, color_iff_of_four_pairs h2'
    ![k5e01, k5e12, k5e04, k5e03, k5e02] ![k5e23, k5e24, k5e13, k5e14, k5e34]
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    hc01_23 hc12_24 hc04_13 hc03_14⟩

/-- Classification of `(2, 2, 2, 2, 2)` copies of $K_5$ under $\psi_\beta$ with `k = 3`
monochromatic copies of $K_{1,2}$ (third graph in Figure 3.2). -/
theorem classify_three_stars (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (hk3 : (monoStars (inducedPsiLabeling β f hf)).card = 3) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₁ =
        inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₂ ↔
        fig32ThreeStars e₁ = fig32ThreeStars e₂ := by
  obtain ⟨σ, hms0, hms2, hms4⟩ := three_stars_contains_fig33 β f hf h2 hk3
  set C' := inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective)
  have h2' : ∀ e, (Finset.univ.filter (fun e' ↦ C' e' = C' e)).card = 2 :=
    colorType_22222_comp_perm β f hf σ h2
  change (0, s(3, 4)) ∈ monoStars C' at hms0
  change (2, s(1, 4)) ∈ monoStars C' at hms2
  change (4, s(1, 3)) ∈ monoStars C' at hms4
  have hswap' : ∀ {u v : Fin 5} (huv : u ≠ v),
      C' ⟨s(v, u), huv.symm⟩ = C' ⟨s(u, v), huv⟩ :=
    fun huv ↦ congrArg C' (Subtype.ext Sym2.eq_swap)
  have hc03_04 : C' k5e03 = C' k5e04 := col_eq_of_monoStar hms0 (by decide) (by decide)
  have hc12_24 : C' k5e12 = C' k5e24 :=
    (hswap' (by decide : (1 : Fin 5) ≠ 2)).symm.trans
      (col_eq_of_monoStar hms2 (by decide) (by decide))
  have hc14_34 : C' k5e14 = C' k5e34 :=
    (hswap' (by decide : (1 : Fin 5) ≠ 4)).symm.trans
      ((col_eq_of_monoStar hms4 (by decide) (by decide)).trans
        (hswap' (by decide : (3 : Fin 5) ≠ 4)))
  have hno_1_core : ∀ r', (1, r') ∉ monoStars C' := by
    intro r' hr1'
    let S4 : Finset (Fin 5 × Sym2 (Fin 5)) := {(0, s(3, 4)), (2, s(1, 4)), (4, s(1, 3)), (1, r')}
    have hsub4 : S4 ⊆ monoStars C' := by
      intro z hz
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hms0
      · exact hms2
      · exact hms4
      · exact hr1'
    have hc4 : S4.card = 4 := by
      dsimp only [S4]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_pair (by simp)]
    have hle := Finset.card_le_card hsub4
    rw [hc4, card_monoStars_comp_perm β f hf σ, hk3] at hle
    omega
  have hc01_23 : C' k5e01 = C' k5e23 := by
    obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' k5e01
    rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw_ne
    · have hm0 : (0, s(1, 2)) ∈ monoStars C' :=
        mem_monoStars.mpr ⟨1, 2, by decide, by decide, by decide, rfl, hw_col.symm⟩
      exact False.elim ((by decide : (s(1, 2) : Sym2 (Fin 5)) ≠ s(3, 4))
        (core_unique_of_colorType_22222 β (f ∘ σ) (hf.comp σ.injective) h2' hm0 hms0))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc03_04 hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc03_04.symm hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc12_24 hw_col (by decide) (by decide))
    · exact False.elim (hno_1_core s(0, 3)
        (mem_monoStars.mpr ⟨0, 3, by decide, by decide, by decide, rfl,
          (hswap' (by decide : (0 : Fin 5) ≠ 1)).trans hw_col.symm⟩))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc14_34 hw_col (by decide) (by decide))
    · exact hw_col.symm
    · exact False.elim
        (no_three_same_color h2' (by decide) hc12_24.symm hw_col (by decide) (by decide))
    · exact False.elim
        (no_three_same_color h2' (by decide) hc14_34.symm hw_col (by decide) (by decide))
  refine ⟨σ, color_iff_of_four_pairs h2'
    ![k5e01, k5e12, k5e03, k5e14, k5e02] ![k5e23, k5e24, k5e04, k5e34, k5e13]
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    hc01_23 hc12_24 hc03_04 hc14_34⟩

end CanonicalColorings

end Papers.arxiv_2306_14682
