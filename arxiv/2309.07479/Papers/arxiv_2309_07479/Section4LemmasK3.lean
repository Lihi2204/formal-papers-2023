module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younjin Kim, Jihye Kwon, Hyang-Sook Lee,
   "On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures", arXiv:2309.07479,
   https://arxiv.org/abs/2309.07479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_07479/README.md.
-/

public import Papers.arxiv_2309_07479.AccessStructures
public import Papers.arxiv_2309_07479.SecretSharing
public import Papers.arxiv_2309_07479.EntropySubmodularity
public import Papers.arxiv_2309_07479.ThresholdK3

/-!
# Section 4 Key Lemmas at $k = 3$ (`lemma_4_3_k_eq_three` and `lemma_4_4_k_eq_three`)

Formalizes the unconditional $k = 3$ cases of Lemmas 4.3 and 4.4 of Younjin Kim, Jihye Kwon, and
Hyang-Sook Lee (`arXiv:2309.07479v1`) via
discrete Shannon entropy submodularity (`EntropySubmodularity.lean`) and 4-subset parity
(`four_set_mem_of_three_mem` in `ThresholdK3.lean`). General `3 ≤ k` statements live in
`Section4Lemma43.lean` and `Section4Lemma44.lean`.
-/

public section

open Finset

namespace Papers.arxiv_2309_07479

open InformationTheory
open SecretSharing (AccessStructure)

section KEqThreeHelpers

variable {P : Type*} [Fintype P] [DecidableEq P]

private def tuple5 {Q : Type*} (a : Fin 4 → Q) (b₁ b₂ : Q) (i₁ i₂ : Fin 4) : Fin 5 → Q
  | 0 => a 0
  | 1 => a i₁
  | 2 => a i₂
  | 3 => b₁
  | 4 => b₂

private lemma tuple5_injective {Q : Type*} {a : Fin 4 → Q} (ha : Function.Injective a)
    {b₁ b₂ : Q} (hb₁ : ∀ i : Fin 4, a i ≠ b₁) (hb₂ : ∀ i : Fin 4, a i ≠ b₂)
    (hb₁₂ : b₁ ≠ b₂) {i₁ i₂ : Fin 4} (h10 : i₁ ≠ 0) (h20 : i₂ ≠ 0) (h12 : i₁ ≠ i₂) :
    Function.Injective (tuple5 a b₁ b₂ i₁ i₂) := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp only [tuple5] at hxy
  all_goals first
    | rfl
    | exact absurd (ha hxy) h10
    | exact absurd (ha hxy) h10.symm
    | exact absurd (ha hxy) h20
    | exact absurd (ha hxy) h20.symm
    | exact absurd (ha hxy) h12
    | exact absurd (ha hxy) h12.symm
    | exact absurd hxy (hb₁ _)
    | exact absurd hxy.symm (hb₁ _)
    | exact absurd hxy (hb₂ _)
    | exact absurd hxy.symm (hb₂ _)
    | exact absurd hxy hb₁₂
    | exact absurd hxy.symm hb₁₂

private def tuple5Explicit {Q : Type*} (x₀ x₁ x₂ x₃ x₄ : Q) : Fin 5 → Q
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | 4 => x₄

private lemma tuple5Explicit_injective {Q : Type*} {x₀ x₁ x₂ x₃ x₄ : Q}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    Function.Injective (tuple5Explicit x₀ x₁ x₂ x₃ x₄) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp only [tuple5Explicit] at hab
  all_goals first
    | rfl | exact absurd hab h01 | exact absurd hab.symm h01
    | exact absurd hab h02 | exact absurd hab.symm h02
    | exact absurd hab h03 | exact absurd hab.symm h03
    | exact absurd hab h04 | exact absurd hab.symm h04
    | exact absurd hab h12 | exact absurd hab.symm h12
    | exact absurd hab h13 | exact absurd hab.symm h13
    | exact absurd hab h14 | exact absurd hab.symm h14
    | exact absurd hab h23 | exact absurd hab.symm h23
    | exact absurd hab h24 | exact absurd hab.symm h24
    | exact absurd hab h34 | exact absurd hab.symm h34

private def tuple6 {Q : Type*} (a : Fin 4 → Q) (b₁ b₂ : Q) : Fin 6 → Q
  | 0 => a 0
  | 1 => a 1
  | 2 => a 2
  | 3 => a 3
  | 4 => b₁
  | 5 => b₂

private lemma tuple6_injective {Q : Type*} {a : Fin 4 → Q} (ha : Function.Injective a)
    {b₁ b₂ : Q} (hb₁ : ∀ i : Fin 4, a i ≠ b₁) (hb₂ : ∀ i : Fin 4, a i ≠ b₂)
    (hb₁₂ : b₁ ≠ b₂) :
    Function.Injective (tuple6 a b₁ b₂) := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp only [tuple6] at hxy
  all_goals first
    | rfl
    | exact absurd (ha hxy) (by decide)
    | exact absurd hxy (hb₁ _)
    | exact absurd hxy.symm (hb₁ _)
    | exact absurd hxy (hb₂ _)
    | exact absurd hxy.symm (hb₂ _)
    | exact absurd hxy hb₁₂
    | exact absurd hxy.symm hb₁₂

private lemma notMem_quad_of_notMem_triples {Γ : AccessStructure P} (hHom : IsKHomogeneous 3 Γ)
    {a₁ a₂ b₁ b₂ : P} (h12 : a₁ ≠ a₂) (hb₁ : a₁ ≠ b₁ ∧ a₂ ≠ b₁)
    (hb₂ : a₁ ≠ b₂ ∧ a₂ ≠ b₂) (hb₁₂ : b₁ ≠ b₂)
    (hn2 : ({a₂, b₁, b₂} : Finset P) ∉ Γ)
    (hn1 : ({a₁, b₁, b₂} : Finset P) ∉ Γ)
    (hn12b₂ : ({a₁, a₂, b₂} : Finset P) ∉ Γ)
    (hn12b₁ : ({a₁, a₂, b₁} : Finset P) ∉ Γ) :
    ({a₁, a₂, b₁, b₂} : Finset P) ∉ Γ := by
  intro hq
  obtain ⟨E, hES, hEk, hEq⟩ := (hHom.mem_iff_exists_card_eq _).mp hq
  let Q : Finset P := {a₁, a₂, b₁, b₂}
  have hQ4 : Q.card = 4 := by
    rw [card_insert_of_notMem (by simp [h12, hb₁.1, hb₂.1]),
      card_insert_of_notMem (by simp [hb₁.2, hb₂.2]), card_pair hb₁₂]
  have hsdiff1 : (Q \ E).card = 1 := by rw [card_sdiff_of_subset hES, hQ4, hEk]
  obtain ⟨x, hx⟩ := card_eq_one.mp hsdiff1
  have hxQ : x ∈ Q := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
  have hEQ : E = Q.erase x := by
    have h_sdiff : Q \ (Q \ E) = E := Finset.sdiff_sdiff_eq_self hES
    rw [hx, sdiff_singleton_eq_erase] at h_sdiff
    exact h_sdiff.symm
  simp only [Q, mem_insert, mem_singleton] at hxQ
  rcases hxQ with hx_a1 | hx_a2 | hx_b1 | hx_b2
  · rw [hx_a1] at hEQ
    have hsub : E ⊆ {a₂, b₁, b₂} := by
      intro z hz
      rw [hEQ, mem_erase] at hz
      rcases hz with ⟨hne, hzQ⟩
      simp only [Q, mem_insert, mem_singleton] at hzQ ⊢
      rcases hzQ with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    exact hn2 (Γ.mono hsub hEq)
  · rw [hx_a2] at hEQ
    have hsub : E ⊆ {a₁, b₁, b₂} := by
      intro z hz
      rw [hEQ, mem_erase] at hz
      rcases hz with ⟨hne, hzQ⟩
      simp only [Q, mem_insert, mem_singleton] at hzQ ⊢
      rcases hzQ with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    exact hn1 (Γ.mono hsub hEq)
  · rw [hx_b1] at hEQ
    have hsub : E ⊆ {a₁, a₂, b₂} := by
      intro z hz
      rw [hEQ, mem_erase] at hz
      rcases hz with ⟨hne, hzQ⟩
      simp only [Q, mem_insert, mem_singleton] at hzQ ⊢
      rcases hzQ with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr rfl)
    exact hn12b₂ (Γ.mono hsub hEq)
  · rw [hx_b2] at hEQ
    have hsub : E ⊆ {a₁, a₂, b₁} := by
      intro z hz
      rw [hEQ, mem_erase] at hz
      rcases hz with ⟨hne, hzQ⟩
      simp only [Q, mem_insert, mem_singleton] at hzQ ⊢
      rcases hzQ with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne
    exact hn12b₁ (Γ.mono hsub hEq)

end KEqThreeHelpers

section KEqThree

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **Lemma 4.3** at `k = 3` (`main.tex:408-424`):
if `Γ` is `3`-homogeneous with `2 / 3 < optimalInfoRate Γ`, `a : Fin 4 → P` is injective,
`b₁ ≠ b₂` are disjoint from `range a`, `wCount (univ.image a) Γ = 4`, and `{a 0, b₁, b₂} ∈ Γ`,
then there exist distinct `i j : Fin 4` such that `{a i, a j, b₁} ∈ Γ ∨ {a i, a j, b₂} ∈ Γ`. -/
theorem lemma_4_3_k_eq_three {Γ : AccessStructure P} (hHom : IsKHomogeneous 3 Γ)
    (hrate : (2 : ℝ) / 3 < optimalInfoRate Γ)
    {a : Fin 4 → P} (ha : Function.Injective a) {b₁ b₂ : P}
    (hb₁ : ∀ i : Fin 4, a i ≠ b₁) (hb₂ : ∀ i : Fin 4, a i ≠ b₂) (hb₁₂ : b₁ ≠ b₂)
    (hw : wCount (univ.image a) Γ = 4)
    (h0b : ({a 0, b₁, b₂} : Finset P) ∈ Γ) :
    ∃ i j : Fin 4, i ≠ j ∧
      (({a i, a j, b₁} : Finset P) ∈ Γ ∨ ({a i, a j, b₂} : Finset P) ∈ Γ) := by
  by_contra hno
  push Not at hno
  have himg4 : (univ.image a).card = 4 := by rw [card_image_of_injective _ ha, card_fin]
  have hall_a : ∀ E ⊆ univ.image a, E.card = 3 → E ∈ Γ :=
    (hHom.wCount_eq_succ_iff himg4).mp hw
  have htriple : ∀ {i j l : Fin 4}, i ≠ j → i ≠ l → j ≠ l →
      ({a i, a j, a l} : Finset P) ∈ Γ := by
    intro i j l hij hil hjl
    refine hall_a _ ?_ ?_
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
    · rw [card_insert_of_notMem (by simp [ha.ne_iff, hij, hil]), card_pair (ha.ne_iff.mpr hjl)]
  obtain ⟨M₀, _, hM₀_min⟩ := Γ.exists_isMinimalAuthorized_subset h0b
  have hM₀ : M₀ ∈ Γ.minimalAuthorized := (Γ.mem_minimalAuthorized M₀).mpr hM₀_min
  have hM₀_card : M₀.card = 3 := hHom M₀ hM₀
  obtain ⟨p₀, hp₀M₀⟩ := Finset.card_pos.mp (by omega : 0 < M₀.card)
  have : Nonempty P := ⟨p₀⟩
  have hrate_le : optimalInfoRate Γ ≤ (2 : ℝ) / 3 := by
    refine optimalInfoRate_le (by norm_num) fun scheme ↦ ?_
    let den : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun q : P ↦ Real.log (Fintype.card (scheme.Share q)))
    have hden_pos : 0 < den := lt_of_lt_of_le scheme.log_card_secret_pos
      ((scheme.log_card_secret_le_log_card_share hM₀ hp₀M₀).trans
        (Finset.le_sup' (fun q : P ↦ Real.log (Fintype.card (scheme.Share q))) (mem_univ p₀)))
    have hrate_eq : scheme.infoRate =
        shannonEntropyRVReal scheme.secretRV scheme.prob / den :=
      scheme.infoRate_eq_entropy_div
    have hmul : 3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤ 2 * den := by
      by_cases h1 : ({a 1, b₁, b₂} : Finset P) ∈ Γ
      · have hbnd := caseA_mul_secret_le scheme hHom
          (tuple5_injective ha hb₁ hb₂ hb₁₂ (by decide : (1 : Fin 4) ≠ 0)
            (by decide : (2 : Fin 4) ≠ 0) (by decide))
          (htriple (by decide) (by decide) (by decide)) h0b h1
          (hno 0 1 (by decide)).2 (hno 0 2 (by decide)).2
        change 3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
          shannonEntropyRVReal (scheme.subsetShares {a 1}) scheme.prob +
            shannonEntropyRVReal (scheme.subsetShares {b₁}) scheme.prob at hbnd
        have hs1 := shannonEntropy_subsetShares_singleton_le scheme (a 1)
        have hs3 := shannonEntropy_subsetShares_singleton_le scheme b₁
        linarith
      · by_cases h2 : ({a 2, b₁, b₂} : Finset P) ∈ Γ
        · have hbnd := caseA_mul_secret_le scheme hHom
            (tuple5_injective ha hb₁ hb₂ hb₁₂ (by decide : (2 : Fin 4) ≠ 0)
              (by decide : (1 : Fin 4) ≠ 0) (by decide))
            (htriple (by decide) (by decide) (by decide)) h0b h2
            (hno 0 2 (by decide)).2 (hno 0 1 (by decide)).2
          change 3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
            shannonEntropyRVReal (scheme.subsetShares {a 2}) scheme.prob +
              shannonEntropyRVReal (scheme.subsetShares {b₁}) scheme.prob at hbnd
          have hs1 := shannonEntropy_subsetShares_singleton_le scheme (a 2)
          have hs3 := shannonEntropy_subsetShares_singleton_le scheme b₁
          linarith
        · by_cases h3 : ({a 3, b₁, b₂} : Finset P) ∈ Γ
          · have hbnd := caseA_mul_secret_le scheme hHom
              (tuple5_injective ha hb₁ hb₂ hb₁₂ (by decide : (3 : Fin 4) ≠ 0)
                (by decide : (1 : Fin 4) ≠ 0) (by decide))
              (htriple (by decide) (by decide) (by decide)) h0b h3
              (hno 0 3 (by decide)).2 (hno 0 1 (by decide)).2
            change 3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
              shannonEntropyRVReal (scheme.subsetShares {a 3}) scheme.prob +
                shannonEntropyRVReal (scheme.subsetShares {b₁}) scheme.prob at hbnd
            have hs1 := shannonEntropy_subsetShares_singleton_le scheme (a 3)
            have hs3 := shannonEntropy_subsetShares_singleton_le scheme b₁
            linarith
          · have hq12 : ({a 1, a 2, b₁, b₂} : Finset P) ∉ Γ :=
              notMem_quad_of_notMem_triples hHom (ha.ne_iff.mpr (by decide)) ⟨hb₁ 1, hb₁ 2⟩
                ⟨hb₂ 1, hb₂ 2⟩ hb₁₂ h2 h1 (hno 1 2 (by decide)).2 (hno 1 2 (by decide)).1
            have hq13 : ({a 1, a 3, b₁, b₂} : Finset P) ∉ Γ :=
              notMem_quad_of_notMem_triples hHom (ha.ne_iff.mpr (by decide)) ⟨hb₁ 1, hb₁ 3⟩
                ⟨hb₂ 1, hb₂ 3⟩ hb₁₂ h3 h1 (hno 1 3 (by decide)).2 (hno 1 3 (by decide)).1
            have hbnd := caseB_mul_secret_le scheme (tuple6_injective ha hb₁ hb₂ hb₁₂)
              (htriple (by decide) (by decide) (by decide))
              (htriple (by decide) (by decide) (by decide))
              (htriple (by decide) (by decide) (by decide))
              h0b (hno 0 1 (by decide)).1 hq12 hq13
            change 6 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
              2 * shannonEntropyRVReal (scheme.subsetShares {a 0}) scheme.prob +
                shannonEntropyRVReal (scheme.subsetShares {a 2}) scheme.prob +
                shannonEntropyRVReal (scheme.subsetShares {a 3}) scheme.prob at hbnd
            have hs0 := shannonEntropy_subsetShares_singleton_le scheme (a 0)
            have hs2 := shannonEntropy_subsetShares_singleton_le scheme (a 2)
            have hs3 := shannonEntropy_subsetShares_singleton_le scheme (a 3)
            linarith
    rw [hrate_eq, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  linarith

private lemma triple_of_four_clique_and_two
    {Γ : AccessStructure P} (hHom : IsKHomogeneous 3 Γ) (h3 : 3 ∉ omegaSet 4 Γ)
    {x₀ x₁ x₂ y : P} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (h0y : x₀ ≠ y) (h1y : x₁ ≠ y) (h2y : x₂ ≠ y)
    (hq012 : ({x₀, x₁, x₂} : Finset P) ∈ Γ)
    (hq01y : ({x₀, x₁, y} : Finset P) ∈ Γ)
    (hq02y : ({x₀, x₂, y} : Finset P) ∈ Γ) :
    ({x₁, x₂, y} : Finset P) ∈ Γ := by
  let T : Finset P := {x₀, x₁, x₂, y}
  have hc012 : ({x₀, x₁, x₂} : Finset P).card = 3 := by
    rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
  have hc01y : ({x₀, x₁, y} : Finset P).card = 3 := by
    rw [card_insert_of_notMem (by simp [h01, h0y]), card_pair h1y]
  have hc02y : ({x₀, x₂, y} : Finset P).card = 3 := by
    rw [card_insert_of_notMem (by simp [h02, h0y]), card_pair h2y]
  have hc12y : ({x₁, x₂, y} : Finset P).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h1y]), card_pair h2y]
  have hT4 : T.card = 4 := by
    rw [card_insert_of_notMem (by simp [h01, h02, h0y]), hc12y]
  have hne_012_01y : ({x₀, x₁, x₂} : Finset P) ≠ {x₀, x₁, y} := fun hEq ↦ by
    have hmem : y ∈ ({x₀, x₁, x₂} : Finset P) :=
      hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self y))
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact h0y h.symm
    · exact h1y h.symm
    · exact h2y h.symm
  have hne_012_02y : ({x₀, x₁, x₂} : Finset P) ≠ {x₀, x₂, y} := fun hEq ↦ by
    have hmem : y ∈ ({x₀, x₁, x₂} : Finset P) :=
      hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self y))
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact h0y h.symm
    · exact h1y h.symm
    · exact h2y h.symm
  have hne_01y_02y : ({x₀, x₁, y} : Finset P) ≠ {x₀, x₂, y} := fun hEq ↦ by
    have hmem : x₁ ∈ ({x₀, x₂, y} : Finset P) := hEq ▸ mem_insert_of_mem (mem_insert_self x₁ _)
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact h01 h.symm
    · exact h12 h
    · exact h1y h
  exact four_set_mem_of_three_mem hHom h3 hT4
    (mem_powersetCard.mpr ⟨by intro z hz; simp [T] at hz ⊢; tauto, hc012⟩)
    (mem_powersetCard.mpr ⟨by intro z hz; simp [T] at hz ⊢; tauto, hc01y⟩)
    (mem_powersetCard.mpr ⟨by intro z hz; simp [T] at hz ⊢; tauto, hc02y⟩)
    hne_012_01y hne_012_02y hne_01y_02y hq012 hq01y hq02y
    {x₁, x₂, y} (by intro z hz; simp [T] at hz ⊢; tauto) hc12y

/-- **Lemma 4.4** at `k = 3` (`main.tex:465-598`):
if `Γ` is `3`-homogeneous with `3 ∉ omegaSet 4 Γ` and `2 / 3 < optimalInfoRate Γ`, `a : Fin 4 → P`
is injective, `b` is disjoint from `range a`, `wCount (univ.image a) Γ = 4`, `{a 0, a 1, b} ∈ Γ`,
and `{a 2, a 3, b} ∈ Γ`, then `induce Γ (insert b (univ.image a))` is `(3, 5)`-threshold. -/
theorem lemma_4_4_k_eq_three {Γ : AccessStructure P} (hHom : IsKHomogeneous 3 Γ)
    (h3 : 3 ∉ omegaSet 4 Γ) (hrate : (2 : ℝ) / 3 < optimalInfoRate Γ)
    {a : Fin 4 → P} (ha : Function.Injective a) {b : P} (hb : ∀ i : Fin 4, a i ≠ b)
    (hw : wCount (univ.image a) Γ = 4)
    (h01b : ({a 0, a 1, b} : Finset P) ∈ Γ)
    (h23b : ({a 2, a 3, b} : Finset P) ∈ Γ) :
    induce Γ (insert b (univ.image a)) = AccessStructure.threshold _ 3 := by
  have himg4 : (univ.image a).card = 4 := by rw [card_image_of_injective _ ha, card_fin]
  have hall_a : ∀ E ⊆ univ.image a, E.card = 3 → E ∈ Γ :=
    (hHom.wCount_eq_succ_iff himg4).mp hw
  have htriple : ∀ {i j l : Fin 4}, i ≠ j → i ≠ l → j ≠ l →
      ({a i, a j, a l} : Finset P) ∈ Γ := by
    intro i j l hij hil hjl
    refine hall_a _ ?_ ?_
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
    · rw [card_insert_of_notMem (by simp [ha.ne_iff, hij, hil]), card_pair (ha.ne_iff.mpr hjl)]
  have ha_ne : ∀ {i j : Fin 4}, i ≠ j → a i ≠ a j := fun hij ↦ ha.ne_iff.mpr hij
  have h02_12 : ({a 0, a 2, b} : Finset P) ∈ Γ ↔ ({a 1, a 2, b} : Finset P) ∈ Γ := by
    constructor
    · intro h02b
      exact triple_of_four_clique_and_two hHom h3 (ha_ne (by decide)) (ha_ne (by decide))
        (ha_ne (by decide)) (hb 0) (hb 1) (hb 2)
        (htriple (by decide) (by decide) (by decide)) h01b h02b
    · intro h12b
      exact triple_of_four_clique_and_two hHom h3 (ha_ne (by decide)) (ha_ne (by decide))
        (ha_ne (by decide)) (hb 1) (hb 0) (hb 2)
        (htriple (by decide) (by decide) (by decide))
        (by rwa [insert_comm (a 1) (a 0)]) h12b
  have h03_13 : ({a 0, a 3, b} : Finset P) ∈ Γ ↔ ({a 1, a 3, b} : Finset P) ∈ Γ := by
    constructor
    · intro h03b
      exact triple_of_four_clique_and_two hHom h3 (ha_ne (by decide)) (ha_ne (by decide))
        (ha_ne (by decide)) (hb 0) (hb 1) (hb 3)
        (htriple (by decide) (by decide) (by decide)) h01b h03b
    · intro h13b
      exact triple_of_four_clique_and_two hHom h3 (ha_ne (by decide)) (ha_ne (by decide))
        (ha_ne (by decide)) (hb 1) (hb 0) (hb 3)
        (htriple (by decide) (by decide) (by decide))
        (by rwa [insert_comm (a 1) (a 0)]) h13b
  have h12_13 : ({a 1, a 2, b} : Finset P) ∈ Γ ↔ ({a 1, a 3, b} : Finset P) ∈ Γ := by
    constructor
    · intro h12b
      have hres := triple_of_four_clique_and_two hHom h3 (ha_ne (by decide)) (ha_ne (by decide))
        (ha_ne (by decide)) (hb 2) (hb 3) (hb 1)
        (htriple (by decide) (by decide) (by decide)) h23b
        (by rwa [insert_comm (a 2) (a 1)])
      rwa [insert_comm (a 3) (a 1)] at hres
    · intro h13b
      have hres := triple_of_four_clique_and_two hHom h3 (ha_ne (by decide)) (ha_ne (by decide))
        (ha_ne (by decide)) (hb 3) (hb 2) (hb 1)
        (htriple (by decide) (by decide) (by decide))
        (by rwa [insert_comm (a 3) (a 2)])
        (by rwa [insert_comm (a 3) (a 1)])
      rwa [insert_comm (a 2) (a 1)] at hres
  have h02b : ({a 0, a 2, b} : Finset P) ∈ Γ := by
    by_contra hn02
    have hn03 : ({a 0, a 3, b} : Finset P) ∉ Γ := fun h ↦
      hn02 (h02_12.mpr (h12_13.mpr (h03_13.mp h)))
    obtain ⟨M₀, _, hM₀_min⟩ := Γ.exists_isMinimalAuthorized_subset h01b
    have hM₀ : M₀ ∈ Γ.minimalAuthorized := (Γ.mem_minimalAuthorized M₀).mpr hM₀_min
    have hM₀_card : M₀.card = 3 := hHom M₀ hM₀
    obtain ⟨p₀, hp₀M₀⟩ := Finset.card_pos.mp (by omega : 0 < M₀.card)
    have : Nonempty P := ⟨p₀⟩
    let p := tuple5Explicit (a 1) (a 0) (a 2) (a 3) b
    have hp : Function.Injective p := tuple5Explicit_injective
      (ha_ne (by decide)) (ha_ne (by decide)) (ha_ne (by decide)) (hb 1)
      (ha_ne (by decide)) (ha_ne (by decide)) (hb 0)
      (ha_ne (by decide)) (hb 2) (hb 3)
    have hrate_le : optimalInfoRate Γ ≤ (2 : ℝ) / 3 := by
      refine optimalInfoRate_le (by norm_num) fun scheme ↦ ?_
      let den : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
        (fun q : P ↦ Real.log (Fintype.card (scheme.Share q)))
      have hden_pos : 0 < den := lt_of_lt_of_le scheme.log_card_secret_pos
        ((scheme.log_card_secret_le_log_card_share hM₀ hp₀M₀).trans
          (Finset.le_sup' (fun q : P ↦ Real.log (Fintype.card (scheme.Share q))) (mem_univ p₀)))
      have hbnd := obstructionH_mul_secret_le scheme hHom hp
        (htriple (by decide) (by decide) (by decide))
        (by dsimp [p, tuple5Explicit]; rwa [insert_comm (a 1) (a 0)])
        (htriple (by decide) (by decide) (by decide)) hn02 hn03
      change 3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
        shannonEntropyRVReal (scheme.subsetShares {a 1}) scheme.prob +
          shannonEntropyRVReal (scheme.subsetShares {a 3}) scheme.prob at hbnd
      have hs1 := shannonEntropy_subsetShares_singleton_le scheme (a 1)
      have hs3 := shannonEntropy_subsetShares_singleton_le scheme (a 3)
      rw [scheme.infoRate_eq_entropy_div, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  have h12b : ({a 1, a 2, b} : Finset P) ∈ Γ := h02_12.mp h02b
  have h13b : ({a 1, a 3, b} : Finset P) ∈ Γ := h12_13.mp h12b
  have h03b : ({a 0, a 3, b} : Finset P) ∈ Γ := h03_13.mpr h13b
  have hpair_b : ∀ i j : Fin 4, i ≠ j → ({a i, a j, b} : Finset P) ∈ Γ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · exact h01b
    · exact h02b
    · exact h03b
    · rw [insert_comm]; exact h01b
    · exact h12b
    · exact h13b
    · rw [insert_comm]; exact h02b
    · rw [insert_comm]; exact h12b
    · exact h23b
    · rw [insert_comm]; exact h03b
    · rw [insert_comm]; exact h13b
    · rw [insert_comm]; exact h23b
  rw [induce_eq_threshold_iff hHom]
  intro E hES hE3
  by_cases hbE : b ∈ E
  · have hEr2 : (E.erase b).card = 2 := by rw [card_erase_of_mem hbE, hE3]
    obtain ⟨x, y, hxy, hEr⟩ := card_eq_two.mp hEr2
    have hxb : x ≠ b := (mem_erase.mp (hEr ▸ mem_insert_self x _)).1
    have hyb : y ≠ b := (mem_erase.mp (hEr ▸ mem_insert_of_mem (mem_singleton_self y))).1
    have hx_img : x ∈ univ.image a :=
      (mem_insert.mp (hES (mem_of_mem_erase (hEr ▸ mem_insert_self x _)))).resolve_left hxb
    have hy_img : y ∈ univ.image a := (mem_insert.mp
      (hES (mem_of_mem_erase (hEr ▸ mem_insert_of_mem (mem_singleton_self y))))).resolve_left hyb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx_img
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy_img
    have hij : i ≠ j := fun h ↦ hxy (congrArg a h)
    have hE_eq : E = {a i, a j, b} := by
      have h1' : insert b (E.erase b) = E := insert_erase hbE
      rw [← h1', hEr, insert_comm b (a i), pair_comm b (a j)]
    rw [hE_eq]
    exact hpair_b i j hij
  · refine hall_a E (fun x hx ↦ (mem_insert.mp (hES hx)).resolve_left fun hxb ↦ hbE (hxb ▸ hx))
      hE3

end KEqThree

section NonVacuityK3

private lemma fin_threshold_forall_isEssential {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∀ p : Fin n, (AccessStructure.threshold (Fin n) k).IsEssential p := by
  intro p
  rw [isEssential_iff_exists_minimalAuthorized]
  have hcard_er : k - 1 ≤ ((Finset.univ : Finset (Fin n)).erase p).card := by
    rw [card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hcard_er
  have hpS : p ∉ S := fun hp ↦ (mem_erase.mp (hSsub hp)).1 rfl
  refine ⟨insert p S, ?_, mem_insert_self p S⟩
  rw [minimalAuthorized_threshold, mem_powersetCard]
  exact ⟨subset_univ _, by rw [card_insert_of_notMem hpS, hScard]; omega⟩

private lemma fin_threshold_omegaSet {k n : ℕ} (hk1n : k + 1 ≤ n) :
    omegaSet (k + 1) (AccessStructure.threshold (Fin n) k) = {k + 1} := by
  have hHom := threshold_isKHomogeneous (P := Fin n) k
  ext r
  rw [mem_omegaSet_iff, mem_singleton]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact (hHom.wCount_eq_succ_iff hQ).mpr fun E _ hEk ↦
      AccessStructure.mem_threshold.mpr (by omega)
  · rintro rfl
    obtain ⟨Q, _, hQ⟩ := exists_subset_card_eq (by simpa using hk1n :
      k + 1 ≤ (Finset.univ : Finset (Fin n)).card)
    refine ⟨Q, hQ, (hHom.wCount_eq_succ_iff hQ).mpr fun E _ hEk ↦
      AccessStructure.mem_threshold.mpr (by omega)⟩

-- Non-vacuity check for `lemma_4_3_k_eq_three` on `Fin 6`.
example :
    ∃ i j : Fin 4, i ≠ j ∧
      (({(⟨i.val, by omega⟩ : Fin 6), (⟨j.val, by omega⟩ : Fin 6), (4 : Fin 6)} :
          Finset (Fin 6)) ∈ AccessStructure.threshold (Fin 6) 3 ∨
        ({(⟨i.val, by omega⟩ : Fin 6), (⟨j.val, by omega⟩ : Fin 6), (5 : Fin 6)} :
          Finset (Fin 6)) ∈ AccessStructure.threshold (Fin 6) 3) := by
  let Γ := AccessStructure.threshold (Fin 6) 3
  have hHom : IsKHomogeneous 3 Γ := threshold_isKHomogeneous 3
  have hConn : ∀ p : Fin 6, Γ.IsEssential p :=
    fin_threshold_forall_isEssential (by decide) (by decide)
  have hId : IsIdeal Γ := threshold_isIdeal (by decide) (Fin 6) (by decide)
  have hrate : (2 : ℝ) / 3 < optimalInfoRate Γ := by
    rw [hId.optimalInfoRate_eq_one hConn]
    norm_num
  let a : Fin 4 → Fin 6 := fun i ↦ ⟨i.val, by omega⟩
  have ha : Function.Injective a := fun i j hij ↦ by simpa [a, Fin.ext_iff] using hij
  have hw : wCount (univ.image a) Γ = 4 := by
    refine (hHom.wCount_eq_succ_iff (by rw [card_image_of_injective _ ha, card_fin])).mpr ?_
    intro E _ hE3
    exact AccessStructure.mem_threshold.mpr (by omega)
  have h0b : ({a 0, (4 : Fin 6), (5 : Fin 6)} : Finset (Fin 6)) ∈ Γ :=
    AccessStructure.mem_threshold.mpr (by decide)
  exact lemma_4_3_k_eq_three hHom hrate ha (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide) hw h0b

-- Non-vacuity check for `lemma_4_4_k_eq_three` on `Fin 5`.
example :
    let Γ := AccessStructure.threshold (Fin 5) 3
    induce Γ (insert (4 : Fin 5)
      (univ.image fun i : Fin 4 ↦ (⟨i.val, by omega⟩ : Fin 5))) =
        AccessStructure.threshold _ 3 := by
  let Γ := AccessStructure.threshold (Fin 5) 3
  have hHom : IsKHomogeneous 3 Γ := threshold_isKHomogeneous 3
  have hConn : ∀ p : Fin 5, Γ.IsEssential p :=
    fin_threshold_forall_isEssential (by decide) (by decide)
  have h3 : 3 ∉ omegaSet 4 Γ := by rw [fin_threshold_omegaSet (by decide)]; decide
  have hId : IsIdeal Γ := threshold_isIdeal (by decide) (Fin 5) (by decide)
  have hrate : (2 : ℝ) / 3 < optimalInfoRate Γ := by
    rw [hId.optimalInfoRate_eq_one hConn]
    norm_num
  let a : Fin 4 → Fin 5 := fun i ↦ ⟨i.val, by omega⟩
  have ha : Function.Injective a := fun i j hij ↦ by simpa [a, Fin.ext_iff] using hij
  have hw : wCount (univ.image a) Γ = 4 := by
    refine (hHom.wCount_eq_succ_iff (by rw [card_image_of_injective _ ha, card_fin])).mpr ?_
    intro E _ hE3
    exact AccessStructure.mem_threshold.mpr (by omega)
  exact lemma_4_4_k_eq_three hHom h3 hrate ha (fun i ↦ by fin_cases i <;> decide) hw
    (AccessStructure.mem_threshold.mpr (by decide))
    (AccessStructure.mem_threshold.mpr (by decide))

end NonVacuityK3

end Papers.arxiv_2309_07479
