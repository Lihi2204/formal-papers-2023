module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Zixiang Xu, Yixuan Zhang, "A
   new variant of the Erd\H{o}s-Gy\'{a}rf\'{a}s problem on $K_{5}$", arXiv:2306.14682 (v1),
   https://arxiv.org/abs/2306.14682. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14682.CanonicalModels

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Proposition 3.2 (`Allpossible`): Exhaustive `(2, 2, 2, 2, 2)` $K_5$ Classification

This module completes Section 3.3 of Ge, Xu, and Zhang (`arXiv:2306.14682v1`) by classifying the
high-star cases $k = 4$ (`classify_four_stars`) and $k = 5$ (`classify_five_stars`) and proving
**Proposition 3.2 (`Allpossible`, `all_possible_colorType_22222`)**: under $\psi_\beta$, every copy
of $K_5$ of color type `(2, 2, 2, 2, 2)` induces, after a permutation of `Fin 5`, the exact same
five-pair edge partition as one of the five canonical Figure 3.2 colorings `fig32ZeroStars`,
`fig32OneStar`, `fig32ThreeStars`, `fig32FourStars`, or `fig32FiveStars`.

## Main declarations

- `Papers.«arxiv-2306.14682».card_monoStars_le_five`: a `(2, 2, 2, 2, 2)` copy of $K_5$ under
  $\psi_\beta$ has at most `5` monochromatic copies of $K_{1,2}$.
- `Papers.«arxiv-2306.14682».classify_four_stars`,
  `Papers.«arxiv-2306.14682».classify_five_stars`: classification of the $k = 4, 5$ cases of
  Proposition 3.2 (`Allpossible`).
- `Papers.«arxiv-2306.14682».all_possible_colorType_22222`: Proposition 3.2 (`Allpossible`).

## Source correspondence

- `main.tex` (`arXiv:2306.14682v1`, Section 3.3, Proposition 3.2
  `Allpossible` and Figure 3.2 `fig:possibleK5`).
-/

public section

namespace Papers.arxiv_2306_14682

open Finset SimpleGraph

section CliqueClassification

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

private lemma check_fin5_pred {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ c : Fin 5, P c := by
  intro c
  fin_cases c
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma injOn_fst_monoStars (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2) :
    Set.InjOn Prod.fst
      (monoStars (inducedPsiLabeling β f hf) : Set (Fin 5 × Sym2 (Fin 5))) := by
  rintro ⟨v₁, r₁⟩ h₁ ⟨v₂, r₂⟩ h₂ hv
  dsimp only at hv
  subst hv
  exact Prod.ext rfl (core_unique_of_colorType_22222 β f hf h2 h₁ h₂)

/-- In a `(2, 2, 2, 2, 2)` coloring of $K_5$ induced by $\psi_\beta$, each of the `5` vertices is
the core of at most one monochromatic $K_{1,2}$, so `k ≤ 5`. -/
theorem card_monoStars_le_five (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2) :
    (monoStars (inducedPsiLabeling β f hf)).card ≤ 5 := by
  set C := inducedPsiLabeling β f hf
  calc (monoStars C).card
      = ((monoStars C).image Prod.fst).card :=
        (Finset.card_image_of_injOn (injOn_fst_monoStars β f hf h2)).symm
    _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 5 := by simp

private lemma sum_rootStarCount {K : Type*} [DecidableEq K]
    (C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K) :
    ∑ z : Fin 5, rootStarCount C z = 2 * (monoStars C).card := by
  have h1 : ∀ z : Fin 5, rootStarCount C z =
      ∑ ms ∈ monoStars C, (if z ∈ ms.2 then 1 else 0) := fun z ↦ by
    rw [rootStarCount_def, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ ms ∈ monoStars C,
      (∑ z : Fin 5, (if z ∈ ms.2 then 1 else 0)) = 2 := by
    rintro ⟨w, r⟩ hms
    rw [← Finset.card_filter]
    obtain ⟨x, y, _, _, hxy, rfl, _⟩ := mem_monoStars.mp hms
    have hfilt : (Finset.univ : Finset (Fin 5)).filter (fun z ↦ z ∈ s(x, y)) = {x, y} := by
      ext z
      simp
    rw [hfilt, Finset.card_pair hxy]
  rw [Finset.sum_congr rfl h2]
  simp [mul_comm]

private lemma sum_fin5_eq (g : Fin 5 → ℕ) :
    ∑ z : Fin 5, g z = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

/-- Structural lemma for `k = 4` when vertex `4` is not a core: every `v ≠ 4` has a monochromatic
star `(v, s(u, 4))` with `u ≠ 4` and `u ≠ v`, and distinct cores cannot share a root `u ≠ 4`. -/
private lemma four_stars_out_partner (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (hk4 : (monoStars (inducedPsiLabeling β f hf)).card = 4)
    (hno4 : ∀ r : Sym2 (Fin 5), (4, r) ∉ monoStars (inducedPsiLabeling β f hf)) :
    (∀ v : Fin 5, v ≠ 4 → ∃ u : Fin 5, u ≠ 4 ∧ u ≠ v ∧
      (v, s(u, 4)) ∈ monoStars (inducedPsiLabeling β f hf)) ∧
    (∀ v₁ v₂ u : Fin 5, u ≠ 4 →
      (v₁, s(u, 4)) ∈ monoStars (inducedPsiLabeling β f hf) →
      (v₂, s(u, 4)) ∈ monoStars (inducedPsiLabeling β f hf) → v₁ = v₂) := by
  set C := inducedPsiLabeling β f hf
  have hS_sub : (monoStars C).image Prod.fst ⊆ (Finset.univ : Finset (Fin 5)).erase 4 := by
    intro v hv
    obtain ⟨⟨w, rw'⟩, hms, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨fun h ↦ hno4 rw' (h ▸ hms), Finset.mem_univ _⟩
  have hS_card : ((monoStars C).image Prod.fst).card = 4 := by
    rw [Finset.card_image_of_injOn (injOn_fst_monoStars β f hf h2), hk4]
  have hS_eq : (monoStars C).image Prod.fst = (Finset.univ : Finset (Fin 5)).erase 4 :=
    Finset.eq_of_subset_of_card_le hS_sub (by simp [hS_card])
  have hex_core : ∀ v : Fin 5, v ≠ 4 → ∃ rv, (v, rv) ∈ monoStars C := by
    intro v hv4
    have hv_mem : v ∈ (monoStars C).image Prod.fst :=
      hS_eq.symm ▸ Finset.mem_erase.mpr ⟨hv4, Finset.mem_univ v⟩
    obtain ⟨⟨w, rw'⟩, hms, hw⟩ := Finset.mem_image.mp hv_mem
    dsimp only at hw
    exact ⟨rw', hw ▸ hms⟩
  have hs_le1 : ∀ v : Fin 5, v ≠ 4 → rootStarCount C v ≤ 1 := by
    intro v hv4
    obtain ⟨rv, hrv⟩ := hex_core v hv4
    have hpart : 1 + rootStarCount C v + oppStarCount C v = (monoStars C).card :=
      one_add_rootStarCount_add_oppStarCount β f hf h2 hrv
    have ht_ne1 : oppStarCount C v ≠ 1 := oppStarCount_ne_one β f hf h2 hrv
    have hs_le2 : rootStarCount C v ≤ 2 := rootStarCount_le_two_of_core β f hf h2 hrv
    rw [hk4] at hpart
    omega
  have hs4_le4 : rootStarCount C 4 ≤ 4 := by
    rw [rootStarCount_def]
    exact (Finset.card_filter_le _ _).trans_eq hk4
  have hsum8 : rootStarCount C 0 + rootStarCount C 1 + rootStarCount C 2 +
      rootStarCount C 3 + rootStarCount C 4 = 8 := by
    have hs := sum_rootStarCount C
    rw [sum_fin5_eq, hk4] at hs
    exact hs
  have hs0 := hs_le1 0 (by decide)
  have hs1 := hs_le1 1 (by decide)
  have hs2 := hs_le1 2 (by decide)
  have hs3 := hs_le1 3 (by decide)
  have hs4_eq : rootStarCount C 4 = 4 := by omega
  have hs0_eq : rootStarCount C 0 = 1 := by omega
  have hs1_eq : rootStarCount C 1 = 1 := by omega
  have hs2_eq : rootStarCount C 2 = 1 := by omega
  have hs3_eq : rootStarCount C 3 = 1 := by omega
  have hs_eq1 : ∀ u : Fin 5, u ≠ 4 → rootStarCount C u = 1 := by
    intro u hu4
    fin_cases u
    · exact hs0_eq
    · exact hs1_eq
    · exact hs2_eq
    · exact hs3_eq
    · exact absurd rfl hu4
  have h4_mem_all : ∀ (v : Fin 5) (rv : Sym2 (Fin 5)), (v, rv) ∈ monoStars C → 4 ∈ rv := by
    intro v rv hms
    by_contra hnot4
    have hsub : (monoStars C).filter (fun vr ↦ 4 ∈ vr.2) ⊆ (monoStars C).erase (v, rv) := by
      rintro ⟨w', rw'⟩ hz
      obtain ⟨hz_ms, hz4⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hz_ms⟩
      have hrw : rw' = rv := (Prod.mk.inj heq).2
      exact hnot4 (hrw ▸ hz4)
    have hle := Finset.card_le_card hsub
    rw [← rootStarCount_def, hs4_eq, Finset.card_erase_of_mem hms, hk4] at hle
    omega
  refine ⟨?_, ?_⟩
  · intro v hv4
    obtain ⟨rv, hrv⟩ := hex_core v hv4
    have h4_in := h4_mem_all v rv hrv
    obtain ⟨x, y, hvx, hvy, hxy, rfl, _⟩ := mem_monoStars.mp hrv
    rcases Sym2.mem_iff.mp h4_in with rfl | rfl
    · refine ⟨y, hxy.symm, hvy.symm, ?_⟩
      rwa [Sym2.eq_swap] at hrv
    · exact ⟨x, hxy, hvx.symm, hrv⟩
  · intro v₁ v₂ u hu4 hm1 hm2
    by_contra hv_ne
    have hsub : ({(v₁, s(u, 4)), (v₂, s(u, 4))} : Finset _) ⊆
        (monoStars C).filter (fun vr ↦ u ∈ vr.2) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hm1, by simp⟩
      · exact Finset.mem_filter.mpr ⟨hm2, by simp⟩
    have hc2 : ({(v₁, s(u, 4)), (v₂, s(u, 4))} : Finset _).card = 2 :=
      Finset.card_pair (fun h ↦ hv_ne (Prod.mk.inj h).1)
    have hle := Finset.card_le_card hsub
    rw [hc2, ← rootStarCount_def, hs_eq1 u hu4] at hle
    omega

/-- Classification of `(2, 2, 2, 2, 2)` copies of $K_5$ under $\psi_\beta$ with `k = 4`
monochromatic copies of $K_{1,2}$ (fourth graph in Figure 3.2). -/
theorem classify_four_stars (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (hk4 : (monoStars (inducedPsiLabeling β f hf)).card = 4) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₁ =
        inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₂ ↔
        fig32FourStars e₁ = fig32FourStars e₂ := by
  set C := inducedPsiLabeling β f hf
  have hdiff_card : ((Finset.univ : Finset (Fin 5)) \ (monoStars C).image Prod.fst).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn (injOn_fst_monoStars β f hf h2), hk4]
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have he₀_not : ∀ r : Sym2 (Fin 5), (e₀, r) ∉ monoStars C := by
    intro r hr
    have hm : e₀ ∈ (Finset.univ : Finset (Fin 5)) \ (monoStars C).image Prod.fst :=
      he₀_eq ▸ Finset.mem_singleton_self e₀
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨(e₀, r), hr, rfl⟩)
  let σ₁ : Equiv.Perm (Fin 5) := Equiv.swap e₀ 4
  let f₁ := f ∘ σ₁
  have hf₁ : Function.Injective f₁ := hf.comp σ₁.injective
  have h2_1 := colorType_22222_comp_perm β f hf σ₁ h2
  have hk4_1 : (monoStars (inducedPsiLabeling β f₁ hf₁)).card = 4 :=
    (card_monoStars_comp_perm β f hf σ₁).trans hk4
  have hno4_1 : ∀ r : Sym2 (Fin 5), (4, r) ∉ monoStars (inducedPsiLabeling β f₁ hf₁) := by
    intro r hr
    have hm := (mem_monoStars_comp_perm β f hf σ₁).mp hr
    have hs4 : σ₁ 4 = e₀ := Equiv.swap_apply_right e₀ 4
    rw [hs4] at hm
    exact he₀_not _ hm
  obtain ⟨hout₁, _⟩ := four_stars_out_partner β f₁ hf₁ h2_1 hk4_1 hno4_1
  obtain ⟨x, hx4, hx0, hms0_x⟩ := hout₁ 0 (by decide)
  let σ₂ : Equiv.Perm (Fin 5) := Equiv.swap x 2
  have hσ₂_0 : σ₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hx0.symm (by decide)
  have hσ₂_4 : σ₂ 4 = 4 := Equiv.swap_apply_of_ne_of_ne hx4.symm (by decide)
  have hσ₂_2 : σ₂ 2 = x := Equiv.swap_apply_right x 2
  let σ₁₂ := σ₁ * σ₂
  let f₂ := f ∘ σ₁₂
  have hf₂ : Function.Injective f₂ := hf.comp σ₁₂.injective
  have h2_2 := colorType_22222_comp_perm β f hf σ₁₂ h2
  have hk4_2 : (monoStars (inducedPsiLabeling β f₂ hf₂)).card = 4 :=
    (card_monoStars_comp_perm β f hf σ₁₂).trans hk4
  have hno4_2 : ∀ r : Sym2 (Fin 5), (4, r) ∉ monoStars (inducedPsiLabeling β f₂ hf₂) := by
    intro r hr
    have hm : (σ₂ 4, r.map σ₂) ∈ monoStars (inducedPsiLabeling β f₁ hf₁) :=
      (mem_monoStars_comp_perm β f₁ hf₁ σ₂).mp hr
    rw [hσ₂_4] at hm
    exact hno4_1 _ hm
  have hms0_2 : (0, s(2, 4)) ∈ monoStars (inducedPsiLabeling β f₂ hf₂) := by
    refine (mem_monoStars_comp_perm β f₁ hf₁ σ₂).mpr ?_
    change (σ₂ 0, s(σ₂ 2, σ₂ 4)) ∈ monoStars (inducedPsiLabeling β f₁ hf₁)
    rw [hσ₂_0, hσ₂_2, hσ₂_4]
    exact hms0_x
  obtain ⟨hout₂, _⟩ := four_stars_out_partner β f₂ hf₂ h2_2 hk4_2 hno4_2
  obtain ⟨y, hy4, hy2, hms2_y⟩ := hout₂ 2 (by decide)
  have hy0 : y ≠ 0 := fun h ↦ by
    subst h
    exact not_mutual_roots h2_2 (by decide : (0 : Fin 5) ≠ 2) hms0_2 hms2_y (by simp) (by simp)
  let σ₃ : Equiv.Perm (Fin 5) := Equiv.swap y 1
  have hσ₃_0 : σ₃ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hy0.symm (by decide)
  have hσ₃_2 : σ₃ 2 = 2 := Equiv.swap_apply_of_ne_of_ne hy2.symm (by decide)
  have hσ₃_4 : σ₃ 4 = 4 := Equiv.swap_apply_of_ne_of_ne hy4.symm (by decide)
  have hσ₃_1 : σ₃ 1 = y := Equiv.swap_apply_right y 1
  let σ := σ₁₂ * σ₃
  let f₃ := f ∘ σ
  have hf₃ : Function.Injective f₃ := hf.comp σ.injective
  set C₃ := inducedPsiLabeling β f₃ hf₃
  have h2_3 : ∀ e, (Finset.univ.filter (fun e' ↦ C₃ e' = C₃ e)).card = 2 :=
    colorType_22222_comp_perm β f hf σ h2
  have hk4_3 : (monoStars C₃).card = 4 := (card_monoStars_comp_perm β f hf σ).trans hk4
  have hno4_3 : ∀ r : Sym2 (Fin 5), (4, r) ∉ monoStars C₃ := by
    intro r hr
    have hm : (σ₃ 4, r.map σ₃) ∈ monoStars (inducedPsiLabeling β f₂ hf₂) :=
      (mem_monoStars_comp_perm β f₂ hf₂ σ₃).mp hr
    rw [hσ₃_4] at hm
    exact hno4_2 _ hm
  have hms0_3 : (0, s(2, 4)) ∈ monoStars C₃ := by
    refine (mem_monoStars_comp_perm β f₂ hf₂ σ₃).mpr ?_
    change (σ₃ 0, s(σ₃ 2, σ₃ 4)) ∈ monoStars (inducedPsiLabeling β f₂ hf₂)
    rw [hσ₃_0, hσ₃_2, hσ₃_4]
    exact hms0_2
  have hms2_3 : (2, s(1, 4)) ∈ monoStars C₃ := by
    refine (mem_monoStars_comp_perm β f₂ hf₂ σ₃).mpr ?_
    change (σ₃ 2, s(σ₃ 1, σ₃ 4)) ∈ monoStars (inducedPsiLabeling β f₂ hf₂)
    rw [hσ₃_2, hσ₃_1, hσ₃_4]
    exact hms2_y
  obtain ⟨hout₃, hin₃⟩ := four_stars_out_partner β f₃ hf₃ h2_3 hk4_3 hno4_3
  obtain ⟨z, hz4, hz1, hms1_z⟩ := hout₃ 1 (by decide)
  obtain ⟨w, hw4, hw3, hms3_w⟩ := hout₃ 3 (by decide)
  have hz_eq3 : z = 3 := by
    fin_cases z
    · exfalso
      fin_cases w
      · exact (by decide : (1 : Fin 5) ≠ 3) (hin₃ 1 3 0 (by decide) hms1_z hms3_w)
      · exact (by decide : (2 : Fin 5) ≠ 3) (hin₃ 2 3 1 (by decide) hms2_3 hms3_w)
      · exact (by decide : (0 : Fin 5) ≠ 3) (hin₃ 0 3 2 (by decide) hms0_3 hms3_w)
      · exact hw3 rfl
      · exact hw4 rfl
    · exact absurd rfl hz1
    · exact absurd (hin₃ 0 1 2 (by decide) hms0_3 hms1_z) (by decide)
    · rfl
    · exact absurd rfl hz4
  subst hz_eq3
  have hw_eq0 : w = 0 := by
    fin_cases w
    · rfl
    · exact absurd (hin₃ 2 3 1 (by decide) hms2_3 hms3_w) (by decide)
    · exact absurd (hin₃ 0 3 2 (by decide) hms0_3 hms3_w) (by decide)
    · exact absurd rfl hw3
    · exact absurd rfl hw4
  subst hw_eq0
  have hswap : ∀ {u v : Fin 5} (huv : u ≠ v),
      C₃ ⟨s(v, u), huv.symm⟩ = C₃ ⟨s(u, v), huv⟩ :=
    fun huv ↦ congrArg C₃ (Subtype.ext Sym2.eq_swap)
  have hc02_04 : C₃ k5e02 = C₃ k5e04 := col_eq_of_monoStar hms0_3 (by decide) (by decide)
  have hc12_24 : C₃ k5e12 = C₃ k5e24 :=
    (hswap (by decide : (1 : Fin 5) ≠ 2)).symm.trans
      (col_eq_of_monoStar hms2_3 (by decide) (by decide))
  have hc13_14 : C₃ k5e13 = C₃ k5e14 := col_eq_of_monoStar hms1_z (by decide) (by decide)
  have hc03_34 : C₃ k5e03 = C₃ k5e34 :=
    (hswap (by decide : (0 : Fin 5) ≠ 3)).symm.trans
      (col_eq_of_monoStar hms3_w (by decide) (by decide))
  have hiff_swap := color_iff_of_four_pairs h2_3
    (M := fun e ↦ Equiv.swap (0 : Fin 5) 4 (fig32FourStars e))
    ![k5e02, k5e12, k5e03, k5e13, k5e01] ![k5e04, k5e24, k5e34, k5e14, k5e23]
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    hc02_04 hc12_24 hc03_34 hc13_14
  exact ⟨σ, fun e₁ e₂ ↦ (hiff_swap e₁ e₂).trans (Equiv.swap (0 : Fin 5) 4).injective.eq_iff⟩

/-- Tournament lemma for `k = 5`: every vertex `v : Fin 5` is a core `(v, r v) ∈ monoStars C`, and
for every pair of distinct vertices `u ≠ v`, either `v ∈ r u` or `u ∈ r v`. -/
private lemma five_stars_tournament (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (hk5 : (monoStars (inducedPsiLabeling β f hf)).card = 5) :
    ∃ r : Fin 5 → Sym2 (Fin 5),
      (∀ v : Fin 5, (v, r v) ∈ monoStars (inducedPsiLabeling β f hf)) ∧
      (∀ u v : Fin 5, u ≠ v → (v ∈ r u ∨ u ∈ r v)) := by
  set C := inducedPsiLabeling β f hf
  have hS_card : ((monoStars C).image Prod.fst).card = 5 := by
    rw [Finset.card_image_of_injOn (injOn_fst_monoStars β f hf h2), hk5]
  have hS_eq : (monoStars C).image Prod.fst = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hS_card])
  have hex_core : ∀ v : Fin 5, ∃ rv, (v, rv) ∈ monoStars C := by
    intro v
    have hv : v ∈ (monoStars C).image Prod.fst := hS_eq.symm ▸ Finset.mem_univ v
    obtain ⟨⟨w, rw'⟩, hms, hw⟩ := Finset.mem_image.mp hv
    dsimp only at hw
    exact ⟨rw', hw ▸ hms⟩
  let r : Fin 5 → Sym2 (Fin 5) := fun v ↦ Classical.choose (hex_core v)
  have hr : ∀ v : Fin 5, (v, r v) ∈ monoStars C := fun v ↦ Classical.choose_spec (hex_core v)
  refine ⟨r, hr, ?_⟩
  intro u v huv
  by_contra hneither
  push Not at hneither
  obtain ⟨hvu_not, huv_not⟩ := hneither
  let A : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p ↦ p.2 ∈ r p.1)
  have hA_card : A.card = 10 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrow : ∀ x : Fin 5, (∑ y : Fin 5, (if y ∈ r x then 1 else 0)) = 2 := by
      intro x
      rw [← Finset.card_filter]
      obtain ⟨a, b, _, _, hab, hrx, _⟩ := mem_monoStars.mp (hr x)
      have hfilt : (Finset.univ : Finset (Fin 5)).filter (fun y ↦ y ∈ r x) = {a, b} := by
        ext y
        simp [hrx]
      rw [hfilt, Finset.card_pair hab]
    simp [hrow]
  let swapEmb : (Fin 5 × Fin 5) ↪ (Fin 5 × Fin 5) := (Equiv.prodComm (Fin 5) (Fin 5)).toEmbedding
  have hdisj : Disjoint A (A.map swapEmb) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hab hba
    have h1 : b ∈ r a := (Finset.mem_filter.mp hab).2
    have hab_ne : a ≠ b := fun h ↦ core_notMem_roots (hr a) (h ▸ h1)
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_map.mp hba
    have ha_eq : a = d := (Prod.mk.inj heq).1.symm
    have hb_eq : b = c := (Prod.mk.inj heq).2.symm
    rw [ha_eq, hb_eq] at h1 hab_ne
    exact not_mutual_roots h2 hab_ne (hr d) (hr c) h1 (Finset.mem_filter.mp hcd).2
  let B : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hB_card : B.card = 20 := by decide
  have hsub : A ∪ A.map swapEmb ⊆ (B.erase (u, v)).erase (v, u) := by
    rintro ⟨a, b⟩ hmem
    rcases Finset.mem_union.mp hmem with ha | hb
    · have h1 : b ∈ r a := (Finset.mem_filter.mp ha).2
      have hab_ne : a ≠ b := fun h ↦ core_notMem_roots (hr a) (h ▸ h1)
      have hne_uv : (a, b) ≠ (u, v) := fun h ↦
        hvu_not ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ h1)
      have hne_vu : (a, b) ≠ (v, u) := fun h ↦
        huv_not ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ h1)
      exact Finset.mem_erase.mpr ⟨hne_vu,
        Finset.mem_erase.mpr ⟨hne_uv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_ne⟩⟩⟩
    · obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_map.mp hb
      have h1 : d ∈ r c := (Finset.mem_filter.mp hcd).2
      have hcd_ne : c ≠ d := fun h ↦ core_notMem_roots (hr c) (h ▸ h1)
      have ha_eq : d = a := (Prod.mk.inj heq).1
      have hb_eq : c = b := (Prod.mk.inj heq).2
      subst ha_eq hb_eq
      have hne_uv : (d, c) ≠ (u, v) := fun h ↦
        huv_not ((Prod.mk.inj h).2 ▸ (Prod.mk.inj h).1 ▸ h1)
      have hne_vu : (d, c) ≠ (v, u) := fun h ↦
        hvu_not ((Prod.mk.inj h).2 ▸ (Prod.mk.inj h).1 ▸ h1)
      exact Finset.mem_erase.mpr ⟨hne_vu,
        Finset.mem_erase.mpr ⟨hne_uv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd_ne.symm⟩⟩⟩
  have huv_in_B : (u, v) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hvu_in_Ber : (v, u) ∈ B.erase (u, v) := Finset.mem_erase.mpr
    ⟨fun h ↦ huv (Prod.mk.inj h).1.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hA_card,
    Finset.card_erase_of_mem hvu_in_Ber, Finset.card_erase_of_mem huv_in_B, hB_card] at hle
  omega

private lemma sym2_eq_of_mem_monoStars {K : Type*} [DecidableEq K]
    {C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K}
    {v a b : Fin 5} {r : Sym2 (Fin 5)} (hms : (v, r) ∈ monoStars C)
    (hab : a ≠ b) (ha : a ∈ r) (hb : b ∈ r) : r = s(a, b) := by
  obtain ⟨x, y, _, _, _, rfl, _⟩ := mem_monoStars.mp hms
  rcases Sym2.mem_iff.mp ha with rfl | rfl
  · rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
  · rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

/-- Classification of `(2, 2, 2, 2, 2)` copies of $K_5$ under $\psi_\beta$ with `k = 5`
monochromatic copies of $K_{1,2}$ (fifth graph in Figure 3.2). -/
theorem classify_five_stars (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (hk5 : (monoStars (inducedPsiLabeling β f hf)).card = 5) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₁ =
        inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₂ ↔
        fig32FiveStars e₁ = fig32FiveStars e₂ := by
  obtain ⟨r₀, hr₀, _⟩ := five_stars_tournament β f hf h2 hk5
  obtain ⟨b₀, c₀, h0b₀, h0c₀, hbc₀, hr0_eq, _⟩ := mem_monoStars.mp (hr₀ 0)
  have hrem2_card : ((Finset.univ : Finset (Fin 5)) \ {0, b₀, c₀}).card = 2 := by
    have hc3 : ({0, b₀, c₀} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0b₀, h0c₀]), Finset.card_pair hbc₀]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hc3]
  obtain ⟨d₀, e₀, _, hde_eq⟩ := Finset.card_eq_two.mp hrem2_card
  have hsurj₁ : ∀ w : Fin 5, w = 0 ∨ w = b₀ ∨ w = c₀ ∨ w = d₀ ∨ w = e₀ := by
    intro w
    by_cases hw3 : w ∈ ({0, b₀, c₀} : Finset (Fin 5))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
      rcases hw3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hw2 : w ∈ ({d₀, e₀} : Finset (Fin 5)) :=
        hde_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  let σ₁ := permOfSurj5 0 b₀ c₀ d₀ e₀ hsurj₁
  let f₁ := f ∘ σ₁
  have hf₁ : Function.Injective f₁ := hf.comp σ₁.injective
  have h2_1 := colorType_22222_comp_perm β f hf σ₁ h2
  have hk5_1 : (monoStars (inducedPsiLabeling β f₁ hf₁)).card = 5 :=
    (card_monoStars_comp_perm β f hf σ₁).trans hk5
  have hms0_1 : (0, s(1, 2)) ∈ monoStars (inducedPsiLabeling β f₁ hf₁) := by
    refine (mem_monoStars_comp_perm β f hf σ₁).mpr ?_
    change (σ₁ 0, s(σ₁ 1, σ₁ 2)) ∈ monoStars (inducedPsiLabeling β f hf)
    have s0 : σ₁ 0 = 0 := by simp [σ₁]
    have s1 : σ₁ 1 = b₀ := by simp [σ₁]
    have s2 : σ₁ 2 = c₀ := by simp [σ₁]
    rw [s0, s1, s2, ← hr0_eq]
    exact hr₀ 0
  obtain ⟨r₁, hr₁, htour₁⟩ := five_stars_tournament β f₁ hf₁ h2_1 hk5_1
  have hex_step2 : ∃ σ₂ : Equiv.Perm (Fin 5),
      let C₂ := inducedPsiLabeling β (f₁ ∘ σ₂) (hf₁.comp σ₂.injective)
      (0, s(1, 2)) ∈ monoStars C₂ ∧ ∃ r2, (2, r2) ∈ monoStars C₂ ∧ 1 ∈ r2 := by
    rcases htour₁ 1 2 (by decide) with h2_in_1 | h1_in_2
    · refine ⟨Equiv.swap 1 2, ?_, (r₁ 1).map (Equiv.swap 1 2), ?_, ?_⟩
      · refine (mem_monoStars_comp_perm β f₁ hf₁ (Equiv.swap 1 2)).mpr ?_
        convert hms0_1 using 1
        decide
      · refine (mem_monoStars_comp_perm β f₁ hf₁ (Equiv.swap 1 2)).mpr ?_
        have hmap : ((Equiv.swap (1 : Fin 5) 2) 2,
            ((r₁ 1).map (Equiv.swap 1 2)).map (Equiv.swap 1 2)) = (1, r₁ 1) :=
          Prod.ext (Equiv.swap_apply_right 1 2) (by
            rw [Sym2.map_map]
            simp)
        rw [hmap]
        exact hr₁ 1
      · exact Sym2.mem_map.mpr ⟨2, h2_in_1, by decide⟩
    · exact ⟨Equiv.refl (Fin 5), hms0_1, r₁ 2, hr₁ 2, h1_in_2⟩
  obtain ⟨σ₂, hms0_2, r2_w, hr2_w, h1_in_r2⟩ := hex_step2
  let σ₁₂ := σ₁ * σ₂
  let f₂ := f ∘ σ₁₂
  have hf₂ : Function.Injective f₂ := hf.comp σ₁₂.injective
  have h2_2 := colorType_22222_comp_perm β f hf σ₁₂ h2
  have hk5_2 : (monoStars (inducedPsiLabeling β f₂ hf₂)).card = 5 :=
    (card_monoStars_comp_perm β f hf σ₁₂).trans hk5
  change (0, s(1, 2)) ∈ monoStars (inducedPsiLabeling β f₂ hf₂) at hms0_2
  change (2, r2_w) ∈ monoStars (inducedPsiLabeling β f₂ hf₂) at hr2_w
  obtain ⟨r₂, hr₂, htour₂⟩ := five_stars_tournament β f₂ hf₂ h2_2 hk5_2
  have hex_step3 : ∃ σ₃ : Equiv.Perm (Fin 5),
      let C₃ := inducedPsiLabeling β (f₂ ∘ σ₃) (hf₂.comp σ₃.injective)
      (0, s(1, 2)) ∈ monoStars C₃ ∧
      (∃ r2', (2, r2') ∈ monoStars C₃ ∧ 1 ∈ r2') ∧
      (∃ r3', (3, r3') ∈ monoStars C₃ ∧ 4 ∈ r3') := by
    rcases htour₂ 3 4 (by decide) with h4_in_3 | h3_in_4
    · exact ⟨Equiv.refl (Fin 5), hms0_2, ⟨r2_w, hr2_w, h1_in_r2⟩, ⟨r₂ 3, hr₂ 3, h4_in_3⟩⟩
    · refine ⟨Equiv.swap 3 4, ?_, ⟨r2_w.map (Equiv.swap 3 4), ?_, ?_⟩,
        ⟨(r₂ 4).map (Equiv.swap 3 4), ?_, ?_⟩⟩
      · refine (mem_monoStars_comp_perm β f₂ hf₂ (Equiv.swap 3 4)).mpr ?_
        convert hms0_2 using 1
        decide
      · refine (mem_monoStars_comp_perm β f₂ hf₂ (Equiv.swap 3 4)).mpr ?_
        have hmap : ((Equiv.swap (3 : Fin 5) 4) 2,
            (r2_w.map (Equiv.swap 3 4)).map (Equiv.swap 3 4)) = (2, r2_w) :=
          Prod.ext (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)) (by
            rw [Sym2.map_map]
            simp)
        rw [hmap]
        exact hr2_w
      · exact Sym2.mem_map.mpr ⟨1, h1_in_r2, by decide⟩
      · refine (mem_monoStars_comp_perm β f₂ hf₂ (Equiv.swap 3 4)).mpr ?_
        have hmap : ((Equiv.swap (3 : Fin 5) 4) 3,
            ((r₂ 4).map (Equiv.swap 3 4)).map (Equiv.swap 3 4)) = (4, r₂ 4) :=
          Prod.ext (Equiv.swap_apply_left 3 4) (by
            rw [Sym2.map_map]
            simp)
        rw [hmap]
        exact hr₂ 4
      · exact Sym2.mem_map.mpr ⟨3, h3_in_4, by decide⟩
  obtain ⟨σ₃, hms0_3, ⟨r2', hr2', h1_in_r2'⟩, ⟨r3', hr3', h4_in_r3'⟩⟩ := hex_step3
  let σ := σ₁₂ * σ₃
  let f₃ := f ∘ σ
  have hf₃ : Function.Injective f₃ := hf.comp σ.injective
  set C₃ := inducedPsiLabeling β f₃ hf₃
  have h2_3 : ∀ e, (Finset.univ.filter (fun e' ↦ C₃ e' = C₃ e)).card = 2 :=
    colorType_22222_comp_perm β f hf σ h2
  have hk5_3 : (monoStars C₃).card = 5 := (card_monoStars_comp_perm β f hf σ).trans hk5
  change (0, s(1, 2)) ∈ monoStars C₃ at hms0_3
  change (2, r2') ∈ monoStars C₃ at hr2'
  change (3, r3') ∈ monoStars C₃ at hr3'
  obtain ⟨r₃, hr₃, htour₃⟩ := five_stars_tournament β f₃ hf₃ h2_3 hk5_3
  have hr3_0 : r₃ 0 = s(1, 2) := core_unique_of_colorType_22222 β f₃ hf₃ h2_3 (hr₃ 0) hms0_3
  have h1_in_2 : 1 ∈ r₃ 2 :=
    (core_unique_of_colorType_22222 β f₃ hf₃ h2_3 (hr₃ 2) hr2') ▸ h1_in_r2'
  have h4_in_3 : 4 ∈ r₃ 3 :=
    (core_unique_of_colorType_22222 β f₃ hf₃ h2_3 (hr₃ 3) hr3') ▸ h4_in_r3'
  have h0_in_3 : 0 ∈ r₃ 3 := by
    rcases htour₃ 0 3 (by decide) with h30 | h03
    · rw [hr3_0] at h30
      exact absurd h30 (by decide)
    · exact h03
  have hr3_3 : r₃ 3 = s(0, 4) :=
    sym2_eq_of_mem_monoStars (hr₃ 3) (by decide) h0_in_3 h4_in_3
  have h3_in_2 : 3 ∈ r₃ 2 := by
    rcases htour₃ 2 3 (by decide) with h32 | h23
    · exact h32
    · rw [hr3_3] at h23
      exact absurd h23 (by decide)
  have hr3_2 : r₃ 2 = s(1, 3) :=
    sym2_eq_of_mem_monoStars (hr₃ 2) (by decide) h1_in_2 h3_in_2
  have h0_in_4 : 0 ∈ r₃ 4 := by
    rcases htour₃ 0 4 (by decide) with h40 | h04
    · rw [hr3_0] at h40
      exact absurd h40 (by decide)
    · exact h04
  have h2_in_4 : 2 ∈ r₃ 4 := by
    rcases htour₃ 2 4 (by decide) with h42 | h24
    · rw [hr3_2] at h42
      exact absurd h42 (by decide)
    · exact h24
  have hr3_4 : r₃ 4 = s(0, 2) :=
    sym2_eq_of_mem_monoStars (hr₃ 4) (by decide) h0_in_4 h2_in_4
  have hms3_3 : (3, s(0, 4)) ∈ monoStars C₃ := hr3_3 ▸ hr₃ 3
  have hms2_3 : (2, s(1, 3)) ∈ monoStars C₃ := hr3_2 ▸ hr₃ 2
  have hms4_3 : (4, s(0, 2)) ∈ monoStars C₃ := hr3_4 ▸ hr₃ 4
  have hswap : ∀ {u v : Fin 5} (huv : u ≠ v),
      C₃ ⟨s(v, u), huv.symm⟩ = C₃ ⟨s(u, v), huv⟩ :=
    fun huv ↦ congrArg C₃ (Subtype.ext Sym2.eq_swap)
  have hc01_02 : C₃ k5e01 = C₃ k5e02 := col_eq_of_monoStar hms0_3 (by decide) (by decide)
  have hc03_34 : C₃ k5e03 = C₃ k5e34 :=
    (hswap (by decide : (0 : Fin 5) ≠ 3)).symm.trans
      (col_eq_of_monoStar hms3_3 (by decide) (by decide))
  have hc04_24 : C₃ k5e04 = C₃ k5e24 :=
    (hswap (by decide : (0 : Fin 5) ≠ 4)).symm.trans
      ((col_eq_of_monoStar hms4_3 (by decide) (by decide)).trans
        (hswap (by decide : (2 : Fin 5) ≠ 4)))
  have hc12_23 : C₃ k5e12 = C₃ k5e23 :=
    (hswap (by decide : (1 : Fin 5) ≠ 2)).symm.trans
      (col_eq_of_monoStar hms2_3 (by decide) (by decide))
  refine ⟨σ, color_iff_of_four_pairs h2_3
    ![k5e01, k5e03, k5e04, k5e12, k5e13] ![k5e02, k5e34, k5e24, k5e23, k5e14]
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    (check_fin5_pred (by decide) (by decide) (by decide) (by decide) (by decide))
    hc01_02 hc03_34 hc04_24 hc12_23⟩

/-- **Proposition 3.2 (`Allpossible`)**: under $\psi_\beta$, every copy of $K_5$ of color type
`(2, 2, 2, 2, 2)` induces, after a vertex permutation `σ : Equiv.Perm (Fin 5)`, the exact same
five-pair edge partition as one of the five canonical Figure 3.2 colorings `fig32ZeroStars`,
`fig32OneStar`, `fig32ThreeStars`, `fig32FourStars`, or `fig32FiveStars`. -/
theorem all_possible_colorType_22222 (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2) :
    ∃ (M : (⊤ : SimpleGraph (Fin 5)).edgeSet → Fin 5) (σ : Equiv.Perm (Fin 5)),
      (M = fig32ZeroStars ∨ M = fig32OneStar ∨ M = fig32ThreeStars ∨
        M = fig32FourStars ∨ M = fig32FiveStars) ∧
      ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
        inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₁ =
          inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e₂ ↔
          M e₁ = M e₂ := by
  have hle5 := card_monoStars_le_five β f hf h2
  have hne2 := card_monoStars_ne_two β f hf h2
  have hcases : (monoStars (inducedPsiLabeling β f hf)).card = 0 ∨
      (monoStars (inducedPsiLabeling β f hf)).card = 1 ∨
      (monoStars (inducedPsiLabeling β f hf)).card = 3 ∨
      (monoStars (inducedPsiLabeling β f hf)).card = 4 ∨
      (monoStars (inducedPsiLabeling β f hf)).card = 5 := by omega
  rcases hcases with hk0 | hk1 | hk3 | hk4 | hk5
  · obtain ⟨σ, hσ⟩ := classify_zero_stars β f hf h2 hk0
    exact ⟨fig32ZeroStars, σ, Or.inl rfl, hσ⟩
  · obtain ⟨σ, hσ⟩ := classify_one_star β f hf h2 hk1
    exact ⟨fig32OneStar, σ, Or.inr (Or.inl rfl), hσ⟩
  · obtain ⟨σ, hσ⟩ := classify_three_stars β f hf h2 hk3
    exact ⟨fig32ThreeStars, σ, Or.inr (Or.inr (Or.inl rfl)), hσ⟩
  · obtain ⟨σ, hσ⟩ := classify_four_stars β f hf h2 hk4
    exact ⟨fig32FourStars, σ, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hσ⟩
  · obtain ⟨σ, hσ⟩ := classify_five_stars β f hf h2 hk5
    exact ⟨fig32FiveStars, σ, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hσ⟩

end CliqueClassification

end Papers.arxiv_2306_14682
