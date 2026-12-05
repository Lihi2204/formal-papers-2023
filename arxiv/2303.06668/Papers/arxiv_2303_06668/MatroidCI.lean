module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06668.CIStructure
public import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Matroids as Conditional Independence Structures

This module formalizes Section 2 of Chen (`arXiv:2303.06668`):
1. Recursive rank recovery (`\eqref{recursion}`, lines 80–86), independent-set recovery
   (`\eqref{indsetsmatroidfromci}`, line 89), Matúš's characterization (lines 96–97), and
   `Theorem \label{matroidci}` (lines 97–155) for loopless finite matroids and `(MCI) + (SG)`
   CI-structures (with the non-injectivity witness when loops are permitted).
2. Algebraic identities for CI-structure deletion, contraction, and duality (line 202).

Circuit and normal-fan characterizations (`Lemma \label{cdcircle}`,
`Proposition \label{dependenceequiv}`) live in `DependenceEquiv.lean`; excluded minors (lines
210–215) live in `ForbiddenMinors.lean`.

## Main declarations

- `recRankFinsetInt`, `recRankFinsetInt_insert_insert`, `recRankFinsetInt_insert_sub_mem`,
  `recRank`, `isMatroidRankOn_recRank`, `matroidOfCI`, `exists_loopless_matroid_matroidCI_eq_iff`,
  `matroidCIBijection`, `exists_ne_matroid_matroidCI_eq`:
  `\eqref{recursion}` and `Theorem \label{matroidci}`.
- `matroid_indep_iff_ciStatements_subset`, `CIStructure.indepSets`, `matus_matroidCI_iff`:
  `\eqref{indsetsmatroidfromci}` and Matúš's characterization.
- `CIStructure.delete_delete`, `CIStructure.contract_contract`, `CIStructure.delete_contract_comm`,
  `CIStructure.dual_delete`, `CIStructure.dual_contract`, `CIStructure.dual_dual`:
  CI-structure operation identities.

## Source correspondence

In `matroidci.tex`:
- Section 2 (lines 80–155): `recRankFinsetInt` through `matus_matroidCI_iff`.
- Section 2 (line 202): `CIStructure.delete_delete` through `CIStructure.dual_dual`.

## Formalization notes

Line 104 omits "loopless" in the second sentence of Theorem 1 (stated in
line 98); `exists_ne_matroid_matroidCI_eq` witnesses two distinct matroids with the same `[[M]]`.
See `README.md#formalization-notes`.
-/

public section

open Set Matroid

namespace Papers.arxiv_2303_06668

/-! ### 1. Recursive Rank Recovery `\eqref{recursion}` and Theorem `\label{matroidci}` -/

section RecursiveRank

attribute [local instance] Classical.propDecidable

variable {α : Type*}

/-- Recursive integer-valued rank recovery on `Finset α` from a CI-structure `𝒢`
(paper `\eqref{recursion}`, lines 80–86): `r(∅) = 0`, `r({i}) = 1`, and for `|S| ≥ 2` with chosen
`i ∈ S` and `j ∈ S \ {i}`, `r(ijK) = r(iK) + r(jK) - r(K) - (if i ⊥⊥ j | K then 0 else 1)`. -/
noncomputable def recRankFinsetInt (𝒢 : CIStructure α) : Finset α → ℤ :=
  WellFounded.fix (measure Finset.card).wf fun S ih ↦
    if h0 : S = ∅ then 0 else
      let i := (Finset.nonempty_iff_ne_empty.mpr h0).choose
      if h1 : S.erase i = ∅ then 1 else
        let j := (Finset.nonempty_iff_ne_empty.mpr h1).choose
        let K := (S.erase i).erase j
        have hiS := (Finset.nonempty_iff_ne_empty.mpr h0).choose_spec
        have hjSi := (Finset.nonempty_iff_ne_empty.mpr h1).choose_spec
        have hK_lt : K.card < S.card :=
          (Finset.card_erase_lt_of_mem hjSi).trans (Finset.card_erase_lt_of_mem hiS)
        have h1' : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hiS
        have h2' : K.card + 1 = (S.erase i).card := Finset.card_erase_add_one hjSi
        have hiK_lt : (insert i K).card < S.card := by
          rw [Finset.card_insert_of_notMem (by simp [K])]; omega
        have hjK_lt : (insert j K).card < S.card := by
          rw [Finset.card_insert_of_notMem (by simp [K])]; omega
        ih (insert i K) hiK_lt + ih (insert j K) hjK_lt - ih K hK_lt -
          if 𝒢.Indep i j (K : Set α) then 0 else 1

@[simp]
lemma recRankFinsetInt_empty (𝒢 : CIStructure α) : recRankFinsetInt 𝒢 ∅ = 0 := by
  rw [recRankFinsetInt, WellFounded.fix_eq]; simp

@[simp]
lemma recRankFinsetInt_singleton (𝒢 : CIStructure α) (i : α) :
    recRankFinsetInt 𝒢 {i} = 1 := by
  rw [recRankFinsetInt, WellFounded.fix_eq]
  have h0 : ({i} : Finset α) ≠ ∅ := Finset.singleton_ne_empty i
  have hi : (Finset.nonempty_iff_ne_empty.mpr h0).choose = i :=
    Finset.mem_singleton.mp (Finset.nonempty_iff_ne_empty.mpr h0).choose_spec
  simp [hi]

/-- One-step recursion expression `r(iK) + r(jK) - r(K) - (if i ⊥⊥ j | K then 0 else 1)`. -/
noncomputable def recStepExpr (𝒢 : CIStructure α) (i j : α) (K : Finset α) : ℤ :=
  recRankFinsetInt 𝒢 (insert i K) + recRankFinsetInt 𝒢 (insert j K) -
    recRankFinsetInt 𝒢 K - if 𝒢.Indep i j (K : Set α) then 0 else 1

lemma recStepExpr_def (𝒢 : CIStructure α) (i j : α) (K : Finset α) :
    recStepExpr 𝒢 i j K =
      recRankFinsetInt 𝒢 (insert i K) + recRankFinsetInt 𝒢 (insert j K) -
        recRankFinsetInt 𝒢 K - if 𝒢.Indep i j (K : Set α) then 0 else 1 := by rfl

lemma recStepExpr_comm (𝒢 : CIStructure α) (i j : α) (K : Finset α) :
    recStepExpr 𝒢 i j K = recStepExpr 𝒢 j i K := by
  simp only [recStepExpr, 𝒢.indep_comm i j (K : Set α)]; ring

private lemma recRankFinsetInt_step_eq (𝒢 : CIStructure α) {S : Finset α} (hS0 : S ≠ ∅)
    (hS1 : S.erase (Finset.nonempty_iff_ne_empty.mpr hS0).choose ≠ ∅) :
    let i := (Finset.nonempty_iff_ne_empty.mpr hS0).choose
    let j := (Finset.nonempty_iff_ne_empty.mpr hS1).choose
    recRankFinsetInt 𝒢 S = recStepExpr 𝒢 i j ((S.erase i).erase j) := by
  intro i j; rw [recRankFinsetInt, WellFounded.fix_eq]; simp only [hS0, ↓reduceDIte, hS1]; rfl

private lemma eq_of_insert_insert_eq {a b : α} {A B : Finset α} (hab : a ≠ b) (haA : a ∉ A)
    (hbA : b ∉ A) (haB : a ∉ B) (hbB : b ∉ B) (h : insert a (insert b A) = insert a (insert b B)) :
    A = B := by
  have h1 : insert b A = insert b B := by
    rw [← Finset.erase_insert (by simp [hab, haA] : a ∉ insert b A), h,
      Finset.erase_insert (by simp [hab, haB])]
  rw [← Finset.erase_insert hbA, h1, Finset.erase_insert hbB]

private lemma recStepExpr_swap_first {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI) {n : ℕ}
    (ih : ∀ m < n, ∀ (K : Finset α), K.card = m → ∀ ⦃i j : α⦄, i ≠ j → i ∈ 𝒢.ground →
      j ∈ 𝒢.ground → (K : Set α) ⊆ 𝒢.ground → i ∉ K → j ∉ K →
      recRankFinsetInt 𝒢 (insert i (insert j K)) = recStepExpr 𝒢 i j K)
    {L : Finset α} (hLcard : L.card + 1 = n) {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (haE : a ∈ 𝒢.ground) (hbE : b ∈ 𝒢.ground) (hcE : c ∈ 𝒢.ground)
    (hLE : (L : Set α) ⊆ 𝒢.ground) (haL : a ∉ L) (hbL : b ∉ L) (hcL : c ∉ L) :
    recStepExpr 𝒢 a b (insert c L) = recStepExpr 𝒢 a c (insert b L) := by
  have hL_lt : L.card < n := by omega
  have r_acL := ih _ hL_lt L rfl hac haE hcE hLE haL hcL
  have r_abL := ih _ hL_lt L rfl hab haE hbE hLE haL hbL
  have r_bcL := ih _ hL_lt L rfl hbc hbE hcE hLE hbL hcL
  have r_cbL : recRankFinsetInt 𝒢 (insert c (insert b L)) = recStepExpr 𝒢 b c L := by
    rw [Finset.insert_comm c b L, r_bcL]
  simp only [recStepExpr] at r_acL r_abL r_bcL r_cbL ⊢
  rw [r_acL, r_abL, r_bcL, r_cbL]
  have hMCI := 𝒢.satisfiesMCI_iff_or.mp hCI.2
  have h_ab : 𝒢.Indep a b (L : Set α) ∨ 𝒢.Indep a c (insert b (L : Set α)) := by
    simpa using hMCI hab hac hbc haE hbE hcE hLE (empty_subset _) disjoint_bot_right
      haL hbL hcL (notMem_empty _) (notMem_empty _) (notMem_empty _)
  have h_ac : 𝒢.Indep a c (L : Set α) ∨ 𝒢.Indep a b (insert c (L : Set α)) := by
    simpa using hMCI hac hab hbc.symm haE hcE hbE hLE (empty_subset _) disjoint_bot_right
      haL hcL hbL (notMem_empty _) (notMem_empty _) (notMem_empty _)
  by_cases h1 : 𝒢.Indep a b (insert c (L : Set α)) <;>
    by_cases h2 : 𝒢.Indep a c (insert b (L : Set α)) <;>
    simp only [Finset.coe_insert, h1, h2, ↓reduceIte]
  · by_cases h3 : 𝒢.Indep a b (L : Set α)
    · simp only [h3, (hCI.1 hab hac hbc haE hbE hcE hLE haL hbL hcL h3 h2).1, ↓reduceIte]; linarith
    · have h4 : ¬ 𝒢.Indep a c (L : Set α) :=
        fun h4 ↦ h3 (hCI.1 hac hab hbc.symm haE hcE hbE hLE haL hcL hbL h4 h1).1
      simp only [h3, h4, ↓reduceIte]; linarith
  · have h4 : ¬ 𝒢.Indep a c (L : Set α) :=
      fun h4 ↦ h2 (hCI.1 hac hab hbc.symm haE hcE hbE hLE haL hcL hbL h4 h1).2
    simp only [h_ab.resolve_right h2, h4, ↓reduceIte]; linarith
  · have h3 : ¬ 𝒢.Indep a b (L : Set α) :=
      fun h3 ↦ h1 (hCI.1 hab hac hbc haE hbE hcE hLE haL hbL hcL h3 h2).2
    simp only [h_ac.resolve_right h1, h3, ↓reduceIte]; linarith
  · simp only [h_ab.resolve_right h2, h_ac.resolve_right h1, ↓reduceIte]; linarith

/-- Well-definedness of `\eqref{recursion}` (paper lines 123–143): for any CI-structure `𝒢`
satisfying `(SG)` and `(MCI)`, `recRankFinsetInt 𝒢 (insert i (insert j K)) = recStepExpr 𝒢 i j K`
for every choice of distinct `i, j ∈ E \ K` and `K ⊆ E`. -/
theorem recRankFinsetInt_insert_insert {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI) :
    ∀ (n : ℕ) (K : Finset α), K.card = n →
      ∀ ⦃i j : α⦄, i ≠ j → i ∈ 𝒢.ground → j ∈ 𝒢.ground →
        (K : Set α) ⊆ 𝒢.ground → i ∉ K → j ∉ K →
        recRankFinsetInt 𝒢 (insert i (insert j K)) = recStepExpr 𝒢 i j K := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K hKcard i j hij hiE hjE hKE hiK hjK
    let S := insert i (insert j K); have hS0 : S ≠ ∅ := Finset.insert_ne_empty _ _
    let i₀ := (Finset.nonempty_iff_ne_empty.mpr hS0).choose
    have hi₀S := (Finset.nonempty_iff_ne_empty.mpr hS0).choose_spec
    have hScard : S.card = K.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hiK]), Finset.card_insert_of_notMem hjK]
    have hS1 : S.erase i₀ ≠ ∅ := fun hemp ↦ by
      have h1 := Finset.card_erase_add_one hi₀S
      rw [hemp, Finset.card_empty] at h1; omega
    let j₀ := (Finset.nonempty_iff_ne_empty.mpr hS1).choose
    have hj₀Si₀ := (Finset.nonempty_iff_ne_empty.mpr hS1).choose_spec
    have hSE : (S : Set α) ⊆ 𝒢.ground :=
      Finset.coe_insert i _ ▸ insert_subset hiE (Finset.coe_insert j _ ▸ insert_subset hjE hKE)
    have hfix : ∀ ⦃a b c : α⦄ ⦃A B : Finset α⦄, a ≠ b → a ≠ c → a ∈ 𝒢.ground → b ∈ 𝒢.ground →
        c ∈ 𝒢.ground → insert a (insert b A) = S → insert a (insert c B) = S →
        a ∉ A → b ∉ A → a ∉ B → c ∉ B → recStepExpr 𝒢 a b A = recStepExpr 𝒢 a c B := by
      intro a b c A B hab hac haE hbE hcE hA hB haA hbA haB hcB
      by_cases hbc : b = c
      · subst hbc; rw [eq_of_insert_insert_eq hab haA hbA haB hcB (hA.trans hB.symm)]
      · have hcA : c ∈ A := by
          have := hA ▸ hB ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self c B)
          simpa [Finset.mem_insert, hac.symm, Ne.symm hbc] using this
        let L := A.erase c; have hL_ins : insert c L = A := Finset.insert_erase hcA
        have hAB : insert b L = B := eq_of_insert_insert_eq hac (by simp [hab, haA, L])
          (by simp [Ne.symm hbc, L]) haB hcB (by rw [Finset.insert_comm c b L, hL_ins, hA, hB])
        have hLcard : L.card + 1 = n := by
          have h1 := Finset.card_insert_of_notMem (a := c) (s := L) (by simp [L])
          have h2 := Finset.card_insert_of_notMem (a := a) (s := insert b A) (by simp [hab, haA])
          have h3 := Finset.card_insert_of_notMem (a := b) (s := A) hbA
          rw [hL_ins] at h1; rw [hA] at h2; omega
        have hLE : (L : Set α) ⊆ 𝒢.ground := fun x hx ↦
          hSE (hA ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx)))
        rw [← hL_ins, ← hAB]
        exact recStepExpr_swap_first hCI ih hLcard hab hac hbc haE hbE hcE hLE (by simp [L, haA])
          (by simp [L, hbA]) (by simp [L])
    have main : ∀ (a b : α) (A : Finset α), a ≠ b → a ∈ S → b ∈ S → a ∉ A → b ∉ A →
        insert a (insert b A) = S → recStepExpr 𝒢 a b A = recStepExpr 𝒢 i j K := by
      intro a b A hab haS hbS haA hbA hA
      have haE := hSE haS; have hbE := hSE hbS
      by_cases hai : a = i
      · subst hai; exact hfix hab hij haE hbE hjE hA rfl haA hbA hiK hjK
      · by_cases haj : a = j
        · subst haj; rw [recStepExpr_comm 𝒢 i a K]
          exact hfix hab hij.symm haE hbE hiE hA (Finset.insert_comm a i K) haA hbA hjK hiK
        · by_cases hbi : b = i
          · subst hbi; rw [recStepExpr_comm 𝒢 a b A]
            exact hfix hab.symm hij hbE haE hjE (Finset.insert_comm b a A ▸ hA) rfl hbA haA hiK hjK
          · by_cases hbj : b = j
            · subst hbj; rw [recStepExpr_comm 𝒢 a b A, recStepExpr_comm 𝒢 i b K]
              exact hfix hab.symm hij.symm hbE haE hiE (Finset.insert_comm b a A ▸ hA)
                (Finset.insert_comm b i K) hbA haA hjK hiK
            · have haK : a ∈ K := by
                have ha' : a ∈ insert i (insert j K) := haS
                simpa [Finset.mem_insert, hai, haj] using ha'
              let L := insert j (K.erase a)
              have hL_eq : insert a (insert i L) = S := by
                dsimp only [L, S]
                rw [Finset.insert_comm a i, Finset.insert_comm a j, Finset.insert_erase haK]
              have haL : a ∉ L := by simp [L, haj]
              have hiL : i ∉ L := by simp [L, hij, hiK]
              exact (hfix hab hai haE hbE hiE hA hL_eq haA hbA haL hiL).trans
                ((recStepExpr_comm 𝒢 a i L).trans (hfix (Ne.symm hai) hij hiE haE hjE
                  (Finset.insert_comm i a L ▸ hL_eq) rfl hiL haL hiK hjK))
    rw [recRankFinsetInt_step_eq 𝒢 hS0 hS1]
    exact main i₀ j₀ ((S.erase i₀).erase j₀) (Finset.ne_of_mem_erase hj₀Si₀).symm hi₀S
      (Finset.mem_of_mem_erase hj₀Si₀) (by simp) (by simp)
      (by rw [Finset.insert_erase hj₀Si₀, Finset.insert_erase hi₀S])

/-- Unindexed form of `recRankFinsetInt_insert_insert`. -/
lemma recRankFinsetInt_insert_insert_eq {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI)
    {K : Finset α} {i j : α} (hij : i ≠ j) (hiE : i ∈ 𝒢.ground) (hjE : j ∈ 𝒢.ground)
    (hKE : (K : Set α) ⊆ 𝒢.ground) (hiK : i ∉ K) (hjK : j ∉ K) :
    recRankFinsetInt 𝒢 (insert i (insert j K)) = recStepExpr 𝒢 i j K :=
  recRankFinsetInt_insert_insert hCI K.card K rfl hij hiE hjE hKE hiK hjK

private lemma recRankFinsetInt_insert_sub_trichotomy {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI)
    (S : Finset α) (hSE : (S : Set α) ⊆ 𝒢.ground) {x : α} (hxE : x ∈ 𝒢.ground) (hxS : x ∉ S) :
    (recRankFinsetInt 𝒢 (insert x S) - recRankFinsetInt 𝒢 S = 1) ∨
      (recRankFinsetInt 𝒢 (insert x S) - recRankFinsetInt 𝒢 S = 0 ∧
        ∃ z ∈ S, ∃ K ⊆ S.erase z, 𝒢.Dep x z (K : Set α)) := by
  induction S using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert y U hyU ih =>
    have hyE := hSE (Finset.mem_insert_self y U)
    have hUE : (U : Set α) ⊆ 𝒢.ground := fun a ha ↦ hSE (Finset.mem_insert_of_mem ha)
    have hxy : x ≠ y := fun h ↦ hxS (h ▸ Finset.mem_insert_self y U)
    have hxU : x ∉ U := fun h ↦ hxS (Finset.mem_insert_of_mem h)
    have hstep := recRankFinsetInt_insert_insert_eq hCI hxy hxE hyE hUE hxU hyU
    simp only [recStepExpr] at hstep
    rcases ih hUE hxU with h1 | ⟨h0, z, hzU, K, hKU, hdep⟩
    · by_cases hind : 𝒢.Indep x y (U : Set α)
      · exact Or.inl (by simp only [hind, ↓reduceIte] at hstep; linarith)
      · exact Or.inr ⟨by simp only [hind, ↓reduceIte] at hstep; linarith, y,
          Finset.mem_insert_self y U, U, by rw [Finset.erase_insert hyU],
          mem_ciStatements_mkStmt_iff.mpr ⟨hxy, hxE, hyE, hUE, hxU, hyU⟩, hind⟩
    · have hKU' := hKU.trans (Finset.erase_subset z U)
      have hU_eq : insert z ((K : Set α) ∪ ((U : Set α) \ insert z (K : Set α))) =
          (U : Set α) := by
        rw [← insert_union]
        exact union_sdiff_cancel (insert_subset hzU (Finset.coe_subset.mpr hKU'))
      have hind : 𝒢.Indep x y (U : Set α) :=
        hU_eq ▸ hCI.2 (fun h ↦ hxU (h ▸ hzU)) hxy (fun h ↦ hyU (h ▸ hzU)) hxE (hUE hzU) hyE
          ((Finset.coe_subset.mpr hKU').trans hUE) (sdiff_subset.trans hUE)
          (disjoint_left.mpr fun _ haK haL ↦ haL.2 (Or.inr haK)) (fun h ↦ hxU (hKU' h))
          (fun h ↦ (Finset.mem_erase.mp (hKU h)).1 rfl) (fun h ↦ hyU (hKU' h))
          (fun h ↦ hxU h.1) (fun h ↦ h.2 (Or.inl rfl)) (fun h ↦ hyU h.1) hdep
      refine Or.inr ⟨by simp only [hind, ↓reduceIte] at hstep; linarith,
        z, Finset.mem_insert_of_mem hzU, K, fun a ha ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (hKU ha)).1, Finset.mem_insert_of_mem (hKU' ha)⟩, hdep⟩

/-- Single-element increment bound (paper lines 144–154): for `𝒢` satisfying `(SG)` and `(MCI)`,
`S ⊆ E`, and `x ∈ E \ S`, `recRankFinsetInt 𝒢 (insert x S) - recRankFinsetInt 𝒢 S ∈ {0, 1}`. -/
theorem recRankFinsetInt_insert_sub_mem {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI)
    {S : Finset α} (hSE : (S : Set α) ⊆ 𝒢.ground) {x : α} (hxE : x ∈ 𝒢.ground) (hxS : x ∉ S) :
    recRankFinsetInt 𝒢 (insert x S) - recRankFinsetInt 𝒢 S ∈ ({0, 1} : Set ℤ) :=
  (recRankFinsetInt_insert_sub_trichotomy hCI S hSE hxE hxS).elim Or.inr fun ⟨h0, _⟩ ↦ Or.inl h0

/-- Explicit enumeration formula (paper lines 146–154): along any duplicate-free enumeration
`f : Fin m ↪ α` of `S = Finset.univ.image f ⊆ E` with `x ∈ E \ range f`, at most one prefix step is
dependent and `r(insert x S) - r(S) = 1 - a`, where `a` counts the dependent prefix steps. -/
theorem recRankFinsetInt_insert_sub_eq_one_sub_depCount {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI)
    {m : ℕ} (f : Fin m ↪ α) (hfE : Set.range f ⊆ 𝒢.ground) {x : α} (hxE : x ∈ 𝒢.ground)
    (hxf : x ∉ Set.range f) :
    let depIdx := Finset.univ.filter fun k : Fin m ↦
      ¬ 𝒢.Indep x (f k) (f '' {r : Fin m | r < k})
    depIdx.card ≤ 1 ∧
      recRankFinsetInt 𝒢 (insert x (Finset.univ.image f)) -
        recRankFinsetInt 𝒢 (Finset.univ.image f) = 1 - (depIdx.card : ℤ) := by
  intro depIdx
  refine ⟨Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hab; wlog hlt : a < b generalizing a b
    · exact this b hb a ha (Ne.symm hab) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab))
    have hdep : 𝒢.Dep x (f a) (f '' {r : Fin m | r < a}) := ⟨mem_ciStatements_mkStmt_iff.mpr
      ⟨fun h ↦ hxf ⟨a, h.symm⟩, hxE, hfE ⟨a, rfl⟩, (image_subset_range _ _).trans hfE,
        fun ⟨r, _, hr⟩ ↦ hxf ⟨r, hr⟩, fun ⟨r, hra, hr⟩ ↦ hra.ne (f.injective hr)⟩,
      (Finset.mem_filter.mp ha).2⟩
    have hKL : Disjoint (f '' {r : Fin m | r < a}) (f '' {r : Fin m | a < r ∧ r < b}) :=
      disjoint_left.mpr fun _ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ ↦ by
        have := f.injective (h₁.trans h₂.symm); subst this; exact not_lt_of_gt hr₂.1 hr₁
    have heq : insert (f a) ((f '' {r : Fin m | r < a}) ∪ (f '' {r : Fin m | a < r ∧ r < b})) =
        f '' {r : Fin m | r < b} := by
      ext z; simp only [mem_insert_iff, mem_union, mem_image, mem_ofPred_eq]
      refine ⟨fun h ↦ h.elim (fun h ↦ ⟨a, hlt, h.symm⟩) fun h ↦ h.elim
          (fun ⟨r, hra, hr⟩ ↦ ⟨r, hra.trans hlt, hr⟩) fun ⟨r, ⟨_, hrb⟩, hr⟩ ↦ ⟨r, hrb, hr⟩,
        fun ⟨r, hrb, hrz⟩ ↦ ?_⟩
      subst hrz; rcases lt_trichotomy r a with hra | rfl | har
      · exact Or.inr (Or.inl ⟨r, hra, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, ⟨har, hrb⟩, rfl⟩)
    exact (Finset.mem_filter.mp hb).2 (heq ▸ hCI.2 (fun h ↦ hxf ⟨a, h.symm⟩)
      (fun h ↦ hxf ⟨b, h.symm⟩) (fun h ↦ hab (f.injective h)) hxE (hfE ⟨a, rfl⟩) (hfE ⟨b, rfl⟩)
      ((image_subset_range _ _).trans hfE) ((image_subset_range _ _).trans hfE) hKL
      (fun ⟨r, _, hr⟩ ↦ hxf ⟨r, hr⟩) (fun ⟨r, hra, hr⟩ ↦ hra.ne (f.injective hr))
      (fun ⟨r, hra, hr⟩ ↦ (hra.trans hlt).ne (f.injective hr)) (fun ⟨r, _, hr⟩ ↦ hxf ⟨r, hr⟩)
      (fun ⟨r, hr, hreq⟩ ↦ hr.1.ne' (f.injective hreq))
      (fun ⟨r, hr, hreq⟩ ↦ hr.2.ne (f.injective hreq)) hdep), ?_⟩
  let P (n : ℕ) := Finset.univ.filter fun r : Fin m ↦ r.val < n
  let D (n : ℕ) := Finset.univ.filter fun k : Fin m ↦
    k.val < n ∧ ¬ 𝒢.Indep x (f k) (f '' {r : Fin m | r < k})
  have hstep : ∀ n ≤ m, recRankFinsetInt 𝒢 (insert x ((P n).image f)) -
      recRankFinsetInt 𝒢 ((P n).image f) = 1 - ((D n).card : ℤ) := fun n ↦ by
    induction n with
    | zero => intro _; simp [P, D]
    | succ n ih =>
      intro hn; let k : Fin m := ⟨n, hn⟩
      have hP : P (n + 1) = insert k (P n) := by ext r; simp [P, k, Fin.ext_iff]; omega
      have hfk : f k ∉ (P n).image f := by
        simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨r, hrn, hrk⟩; exact (f.injective hrk ▸ hrn).false
      have hx_not : x ∉ (P n).image f := by
        simp only [Finset.mem_image]; rintro ⟨r, _, hr⟩; exact hxf ⟨r, hr⟩
      have hcoe : (((P n).image f : Finset α) : Set α) = f '' {r : Fin m | r < k} := by
        ext z; simp [P, k, Fin.lt_def]
      have hrec := recRankFinsetInt_insert_insert_eq hCI (fun h ↦ hxf ⟨k, h.symm⟩) hxE
        (hfE ⟨k, rfl⟩) (by rw [Finset.coe_image]; exact (image_subset_range _ _).trans hfE)
        hx_not hfk
      simp only [recStepExpr, hcoe] at hrec
      have h_ih := ih (Nat.le_of_succ_le hn); rw [hP, Finset.image_insert]
      by_cases hind : 𝒢.Indep x (f k) (f '' {r : Fin m | r < k})
      · have hd : D (n + 1) = D n := by
          ext r; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hr, hni⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hr).resolve_right fun h ↦
            hni ((Fin.ext h : r = k) ▸ hind), hni⟩, fun ⟨hr, hni⟩ ↦ ⟨by omega, hni⟩⟩
        simp only [hind, ↓reduceIte] at hrec; rw [hd]; linarith
      · have hd : D (n + 1) = insert k (D n) := by
          ext r; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, k]
          exact ⟨fun ⟨hr, hni⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr).elim
              (fun h ↦ Or.inr ⟨h, hni⟩) Or.inl,
            fun h ↦ h.elim (fun heq ↦ ⟨by omega, (Fin.ext heq : r = k) ▸ hind⟩)
              fun ⟨hr, hni⟩ ↦ ⟨by omega, hni⟩⟩
        simp only [hind, ↓reduceIte] at hrec
        rw [hd, Finset.card_insert_of_notMem (by simp [D, k]), Nat.cast_add, Nat.cast_one]
        linarith
  simpa only [show P m = Finset.univ by ext r; simp [P],
    show D m = depIdx by ext k; simp [D, depIdx]] using hstep m le_rfl

/-- Nonnegativity and subcardinality bounds `0 ≤ r(S) ≤ |S|` on `Finset α` for `S ⊆ E`. -/
lemma recRankFinsetInt_bounds {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI)
    {S : Finset α} (hSE : (S : Set α) ⊆ 𝒢.ground) :
    0 ≤ recRankFinsetInt 𝒢 S ∧ recRankFinsetInt 𝒢 S ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x U hxU ih =>
    obtain ⟨h0, hle⟩ := ih (fun a ha ↦ hSE (Finset.mem_insert_of_mem ha))
    have hmem := recRankFinsetInt_insert_sub_mem hCI (fun a ha ↦ hSE (Finset.mem_insert_of_mem ha))
      (hSE (Finset.mem_insert_self x U)) hxU
    rw [Finset.card_insert_of_notMem hxU, Nat.cast_add, Nat.cast_one]
    rcases hmem with (h : _ = 0) | (h : _ = 1) <;> constructor <;> linarith

/-- Monotonicity of `recRankFinsetInt` on subsets of `𝒢.ground`. -/
lemma recRankFinsetInt_mono {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI)
    {A B : Finset α} (hAB : A ⊆ B) (hBE : (B : Set α) ⊆ 𝒢.ground) :
    recRankFinsetInt 𝒢 A ≤ recRankFinsetInt 𝒢 B := by
  have h_disj : ∀ D : Finset α, Disjoint A D → ((A ∪ D : Finset α) : Set α) ⊆ 𝒢.ground →
      recRankFinsetInt 𝒢 A ≤ recRankFinsetInt 𝒢 (A ∪ D) := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | insert x U hxU ih =>
      intro hAD hAUE; rw [Finset.union_insert] at hAUE ⊢
      have hUE : ((A ∪ U : Finset α) : Set α) ⊆ 𝒢.ground :=
        fun a ha ↦ hAUE (Finset.mem_insert_of_mem ha)
      have hle := ih (Finset.disjoint_insert_right.mp hAD).2 hUE
      rcases recRankFinsetInt_insert_sub_mem hCI hUE (hAUE (Finset.mem_insert_self x _))
          (by simp [(Finset.disjoint_insert_right.mp hAD).1, hxU]) with
        (h : _ = 0) | (h : _ = 1) <;> linarith
  exact Finset.union_sdiff_of_subset hAB ▸
    h_disj (B \ A) Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hAB])

private lemma recRankFinsetInt_insert_sub_anti {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI)
    {A B : Finset α} (hAB : A ⊆ B) (hBE : (B : Set α) ⊆ 𝒢.ground)
    {x : α} (hxE : x ∈ 𝒢.ground) (hxB : x ∉ B) :
    recRankFinsetInt 𝒢 (insert x B) - recRankFinsetInt 𝒢 B ≤
      recRankFinsetInt 𝒢 (insert x A) - recRankFinsetInt 𝒢 A := by
  have h_disj : ∀ D : Finset α, Disjoint A D → ((A ∪ D : Finset α) : Set α) ⊆ 𝒢.ground →
      x ∉ A ∪ D → recRankFinsetInt 𝒢 (insert x (A ∪ D)) - recRankFinsetInt 𝒢 (A ∪ D) ≤
        recRankFinsetInt 𝒢 (insert x A) - recRankFinsetInt 𝒢 A := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => intro _ _ _; simp
    | insert y U hyU ih =>
      intro hAD hAUE hxAU'; rw [Finset.union_insert] at hAUE hxAU' ⊢
      have hyAU : y ∉ A ∪ U := by simp [(Finset.disjoint_insert_right.mp hAD).1, hyU]
      have hxy : x ≠ y := fun h ↦ hxAU' (h ▸ Finset.mem_insert_self y (A ∪ U))
      have hxAU : x ∉ A ∪ U := fun h ↦ hxAU' (Finset.mem_insert_of_mem h)
      have hUE : ((A ∪ U : Finset α) : Set α) ⊆ 𝒢.ground :=
        fun a ha ↦ hAUE (Finset.mem_insert_of_mem ha)
      have hstep := recRankFinsetInt_insert_insert_eq hCI hxy hxE
        (hAUE (Finset.mem_insert_self y (A ∪ U))) hUE hxAU hyAU
      simp only [recStepExpr] at hstep
      have hle := ih (Finset.disjoint_insert_right.mp hAD).2 hUE hxAU
      by_cases hind : 𝒢.Indep x y ((A ∪ U : Finset α) : Set α) <;>
        simp only [hind, ↓reduceIte] at hstep <;> linarith
  exact Finset.union_sdiff_of_subset hAB ▸
    h_disj (B \ A) Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hAB])
      (by rwa [Finset.union_sdiff_of_subset hAB])

/-- Submodularity of `recRankFinsetInt` on subsets of `𝒢.ground`. -/
theorem recRankFinsetInt_submod {𝒢 : CIStructure α} (hCI : 𝒢.IsMatroidCI)
    {X Y : Finset α} (hXE : (X : Set α) ⊆ 𝒢.ground) (hYE : (Y : Set α) ⊆ 𝒢.ground) :
    recRankFinsetInt 𝒢 (X ∩ Y) + recRankFinsetInt 𝒢 (X ∪ Y) ≤
      recRankFinsetInt 𝒢 X + recRankFinsetInt 𝒢 Y := by
  have h_disj : ∀ D : Finset α, Disjoint Y D → ((D : Set α) ⊆ 𝒢.ground) →
      recRankFinsetInt 𝒢 (Y ∪ D) - recRankFinsetInt 𝒢 Y ≤
        recRankFinsetInt 𝒢 ((X ∩ Y) ∪ D) - recRankFinsetInt 𝒢 (X ∩ Y) := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | insert x U hxU ih =>
      intro hYD hDE; rw [Finset.union_insert, Finset.union_insert]
      have hUE : (U : Set α) ⊆ 𝒢.ground := fun a ha ↦ hDE (Finset.mem_insert_of_mem ha)
      have hsub := recRankFinsetInt_insert_sub_anti hCI
        (Finset.union_subset_union_left (s₁ := X ∩ Y) (s₂ := Y) Finset.inter_subset_right)
        (by rw [Finset.coe_union]; exact union_subset hYE hUE)
        (hDE (Finset.mem_insert_self x U)) (by simp [(Finset.disjoint_insert_right.mp hYD).1, hxU])
      linarith [ih (Finset.disjoint_insert_right.mp hYD).2 hUE]
  have h := h_disj (X \ Y) Finset.disjoint_sdiff
    ((Finset.coe_subset.mpr Finset.sdiff_subset).trans hXE)
  rw [show Y ∪ (X \ Y) = X ∪ Y by rw [Finset.union_sdiff_self_eq_union, Finset.union_comm],
    show (X ∩ Y) ∪ (X \ Y) = X by ext a; by_cases ha : a ∈ Y <;> simp] at h
  linarith

private lemma recRankFinsetInt_matroidCI (M : Matroid α) [M.Finite] [M.Loopless] :
    ∀ (n : ℕ) (S : Finset α), S.card = n → (S : Set α) ⊆ M.E →
      recRankFinsetInt (matroidCI M) S = (M.rk (S : Set α) : ℤ) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hScard hSE
    by_cases h0 : S = ∅
    · subst h0; simp
    · obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases h1 : S.erase i = ∅
      · have hS_eq : S = {i} := by rw [← Finset.insert_erase hiS, h1]; rfl
        subst hS_eq
        simp [(M.isNonloop_of_loopless (hSE (Finset.mem_singleton_self i))).indep.rk_eq_ncard]
      · obtain ⟨j, hjSi⟩ := Finset.nonempty_iff_ne_empty.mpr h1
        let K := (S.erase i).erase j; have hij := (Finset.ne_of_mem_erase hjSi).symm
        have hS_eq : S = insert i (insert j K) := by
          simp only [K]; rw [Finset.insert_erase hjSi, Finset.insert_erase hiS]
        have hiE := hSE hiS; have hjE := hSE (Finset.mem_of_mem_erase hjSi)
        have hKE : (K : Set α) ⊆ M.E :=
          (Finset.coe_subset.mpr ((Finset.erase_subset _ _).trans
            (Finset.erase_subset _ _))).trans hSE
        have hiK : i ∉ K := by simp [K]
        have hjK : j ∉ K := by simp [K]
        have hScard_eq : S.card = K.card + 2 := by
          rw [hS_eq, Finset.card_insert_of_notMem (by simp [hij, hiK]),
            Finset.card_insert_of_notMem hjK]
        have hstep := recRankFinsetInt_insert_insert_eq (matroidCI_isMatroidCI M)
          hij hiE hjE hKE hiK hjK
        rw [← hS_eq, recStepExpr_def] at hstep
        rw [hstep, ih (insert i K).card (by rw [Finset.card_insert_of_notMem hiK]; omega)
            (insert i K) rfl (by rw [Finset.coe_insert]; exact insert_subset hiE hKE),
          ih (insert j K).card (by rw [Finset.card_insert_of_notMem hjK]; omega)
            (insert j K) rfl (by rw [Finset.coe_insert]; exact insert_subset hjE hKE),
          ih K.card (by omega) K rfl hKE]
        by_cases hind : (matroidCI M).Indep i j (K : Set α)
        · have hrk := (matroidCI_indep_iff M i j (K : Set α)).mp hind |>.2
          simp only [hind, ↓reduceIte, Finset.coe_insert, hS_eq]; omega
        · obtain ⟨_, hi_rk, hj_rk, hij_rk⟩ := (matroidCI_dep_iff_rk M i j (K : Set α)).mp
            ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, hKE, hiK, hjK⟩, hind⟩
          simp only [hind, ↓reduceIte, Finset.coe_insert, hS_eq]; omega

end RecursiveRank

/-! ### 2. Matroid Construction `matroidOfCI` and Cryptomorphic Bijection -/

section Cryptomorphism

attribute [local instance] Classical.propDecidable

variable {α : Type*}

/-- Natural-number rank function on `Set α` recovered from a CI-structure `𝒢` on a finite ground
set `𝒢.ground`. -/
noncomputable def recRank (𝒢 : CIStructure α) (hFin : 𝒢.ground.Finite) (X : Set α) : ℕ :=
  (recRankFinsetInt 𝒢 (hFin.inter_of_left X).toFinset).toNat

lemma recRank_def (𝒢 : CIStructure α) (hFin : 𝒢.ground.Finite) (X : Set α) :
    recRank 𝒢 hFin X = (recRankFinsetInt 𝒢 (hFin.inter_of_left X).toFinset).toNat := by rfl

@[simp]
lemma recRank_empty (𝒢 : CIStructure α) (hFin : 𝒢.ground.Finite) :
    recRank 𝒢 hFin ∅ = 0 := by simp [recRank_def]

@[simp]
lemma recRank_inter_ground (𝒢 : CIStructure α) (hFin : 𝒢.ground.Finite) (X : Set α) :
    recRank 𝒢 hFin (X ∩ 𝒢.ground) = recRank 𝒢 hFin X := by
  simp only [recRank_def]; congr 2; ext a; simp [and_comm]

/-- Integer coercion of `recRank` on any `X : Set α` when `𝒢` satisfies `(SG)` and `(MCI)`. -/
lemma recRank_coe_int {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite) (hCI : 𝒢.IsMatroidCI)
    (X : Set α) :
    (recRank 𝒢 hFin X : ℤ) = recRankFinsetInt 𝒢 (hFin.inter_of_left X).toFinset :=
  Int.toNat_of_nonneg (recRankFinsetInt_bounds hCI (by simp)).1

@[simp]
lemma recRank_singleton (𝒢 : CIStructure α) (hFin : 𝒢.ground.Finite) {e : α}
    (he : e ∈ 𝒢.ground) : recRank 𝒢 hFin {e} = 1 := by
  rw [recRank_def]
  have hfin_eq : (hFin.inter_of_left {e}).toFinset = {e} := by
    ext a; simp only [Finite.mem_toFinset, mem_inter_iff, mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ he, h⟩⟩
  rw [hfin_eq, recRankFinsetInt_singleton]; rfl

private lemma toFinset_inter_insert {E X : Set α} (hFin : E.Finite) {x : α} (hxE : x ∈ E) :
    (hFin.inter_of_left (insert x X)).toFinset = insert x (hFin.inter_of_left X).toFinset := by
  ext a; simp only [Finite.mem_toFinset, Finset.mem_insert, mem_inter_iff, mem_insert_iff]
  exact ⟨fun ⟨haE, h⟩ ↦ h.elim Or.inl fun haX ↦ Or.inr ⟨haE, haX⟩,
    fun h ↦ h.elim (fun h ↦ ⟨h ▸ hxE, Or.inl h⟩) fun ⟨haE, haX⟩ ↦ ⟨haE, Or.inr haX⟩⟩

/-- Set-level recursive formula `\eqref{recursion}` for `recRank` on `K ⊆ 𝒢.ground`. -/
theorem recRank_insert_insert {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite) (hCI : 𝒢.IsMatroidCI)
    {K : Set α} {i j : α} (hij : i ≠ j) (hiE : i ∈ 𝒢.ground) (hjE : j ∈ 𝒢.ground)
    (hKE : K ⊆ 𝒢.ground) (hiK : i ∉ K) (hjK : j ∉ K) :
    (recRank 𝒢 hFin (insert i (insert j K)) : ℤ) =
      recRank 𝒢 hFin (insert i K) + recRank 𝒢 hFin (insert j K) - recRank 𝒢 hFin K -
        if 𝒢.Indep i j K then 0 else 1 := by
  simp_rw [recRank_coe_int hFin hCI]
  rw [toFinset_inter_insert hFin hiE, toFinset_inter_insert hFin hiE,
    toFinset_inter_insert hFin hjE]
  let K' := (hFin.inter_of_left K).toFinset
  have hK'coe : (K' : Set α) = K := by rw [Finite.coe_toFinset, inter_eq_self_of_subset_right hKE]
  have hstep := recRankFinsetInt_insert_insert_eq hCI hij hiE hjE (hK'coe ▸ hKE)
    (fun h ↦ hiK (hK'coe ▸ (h : i ∈ (K' : Set α))))
    (fun h ↦ hjK (hK'coe ▸ (h : j ∈ (K' : Set α))))
  rw [recStepExpr_def, hK'coe] at hstep; exact hstep

/-- `recRank 𝒢 hFin` satisfies the finite matroid rank axioms `Matroid.IsMatroidRankOn 𝒢.ground`
whenever `𝒢` satisfies `(SG)` and `(MCI)`. -/
theorem isMatroidRankOn_recRank {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite)
    (hCI : 𝒢.IsMatroidCI) : Matroid.IsMatroidRankOn 𝒢.ground (recRank 𝒢 hFin) := by
  refine ⟨recRank_empty 𝒢 hFin, fun X hXE e heE ↦ ?_, fun X hXE Y hYE ↦ ?_⟩
  · by_cases heX : e ∈ X
    · rw [insert_eq_of_mem heX]; exact ⟨le_rfl, Nat.le_succ _⟩
    · let S := (hFin.inter_of_left X).toFinset
      have hScoe : (S : Set α) = X := by rw [Finite.coe_toFinset, inter_eq_self_of_subset_right hXE]
      have h1 : (recRank 𝒢 hFin X : ℤ) = recRankFinsetInt 𝒢 S := recRank_coe_int hFin hCI X
      have h2 : (recRank 𝒢 hFin (insert e X) : ℤ) = recRankFinsetInt 𝒢 (insert e S) := by
        rw [recRank_coe_int hFin hCI, toFinset_inter_insert hFin heE]
      have hmem := recRankFinsetInt_insert_sub_mem hCI (hScoe ▸ hXE) heE
        (fun h ↦ heX (hScoe ▸ (h : e ∈ (S : Set α))))
      rcases hmem with (h : _ = 0) | (h : _ = 1) <;> constructor <;> omega
  · let SX := (hFin.inter_of_left X).toFinset; let SY := (hFin.inter_of_left Y).toFinset
    have hSX : (SX : Set α) = X := by rw [Finite.coe_toFinset, inter_eq_self_of_subset_right hXE]
    have hSY : (SY : Set α) = Y := by rw [Finite.coe_toFinset, inter_eq_self_of_subset_right hYE]
    have h_inter : (hFin.inter_of_left (X ∩ Y)).toFinset = SX ∩ SY := by
      ext a; simp only [Finite.mem_toFinset, Finset.mem_inter, SX, SY, mem_inter_iff]; tauto
    have h_union : (hFin.inter_of_left (X ∪ Y)).toFinset = SX ∪ SY := by
      ext a; simp only [Finite.mem_toFinset, Finset.mem_union, SX, SY, mem_inter_iff, mem_union]
      tauto
    have hsub := recRankFinsetInt_submod hCI (hSX ▸ hXE) (hSY ▸ hYE)
    have h1 : (recRank 𝒢 hFin (X ∩ Y) : ℤ) = recRankFinsetInt 𝒢 (SX ∩ SY) := by
      rw [recRank_coe_int hFin hCI, h_inter]
    have h2 : (recRank 𝒢 hFin (X ∪ Y) : ℤ) = recRankFinsetInt 𝒢 (SX ∪ SY) := by
      rw [recRank_coe_int hFin hCI, h_union]
    have h3 : (recRank 𝒢 hFin X : ℤ) = recRankFinsetInt 𝒢 SX := recRank_coe_int hFin hCI X
    have h4 : (recRank 𝒢 hFin Y : ℤ) = recRankFinsetInt 𝒢 SY := recRank_coe_int hFin hCI Y
    zify; linarith

/-- The loopless finite matroid reconstructed from a CI-structure `𝒢` satisfying `(SG)` and `(MCI)`
via `Matroid.ofSubmodularRank`. -/
noncomputable def matroidOfCI {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite)
    (hCI : 𝒢.IsMatroidCI) : Matroid α :=
  Matroid.ofSubmodularRank hFin (recRank 𝒢 hFin) (isMatroidRankOn_recRank hFin hCI)

lemma matroidOfCI_def {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite) (hCI : 𝒢.IsMatroidCI) :
    matroidOfCI hFin hCI =
      Matroid.ofSubmodularRank hFin (recRank 𝒢 hFin) (isMatroidRankOn_recRank hFin hCI) := by rfl

@[simp]
lemma matroidOfCI_ground {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite) (hCI : 𝒢.IsMatroidCI) :
    (matroidOfCI hFin hCI).E = 𝒢.ground := by rw [matroidOfCI_def, ofSubmodularRank_ground]

instance instFiniteMatroidOfCI {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite)
    (hCI : 𝒢.IsMatroidCI) : (matroidOfCI hFin hCI).Finite :=
  ⟨by rw [matroidOfCI_ground]; exact hFin⟩

@[simp]
lemma matroidOfCI_rk_eq {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite) (hCI : 𝒢.IsMatroidCI)
    {X : Set α} (hXE : X ⊆ 𝒢.ground) :
    (matroidOfCI hFin hCI).rk X = recRank 𝒢 hFin X := by
  rw [matroidOfCI_def, ofSubmodularRank_rk_eq hXE]

@[simp]
lemma matroidOfCI_indep_iff {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite) (hCI : 𝒢.IsMatroidCI)
    {I : Set α} :
    (matroidOfCI hFin hCI).Indep I ↔ I ⊆ 𝒢.ground ∧ recRank 𝒢 hFin I = I.ncard := by
  rw [matroidOfCI_def, ofSubmodularRank_indep_iff]

instance instLooplessMatroidOfCI {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite)
    (hCI : 𝒢.IsMatroidCI) : (matroidOfCI hFin hCI).Loopless := by
  rw [loopless_iff_forall_isNonloop, matroidOfCI_ground]; intro e heE
  rw [← indep_singleton, matroidOfCI_indep_iff]
  exact ⟨singleton_subset_iff.mpr heE, by rw [recRank_singleton 𝒢 hFin heE, ncard_singleton]⟩

/-- Right inverse of the cryptomorphism: `[[matroidOfCI hFin hCI]] = 𝒢`. -/
@[simp]
theorem matroidCI_matroidOfCI {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite)
    (hCI : 𝒢.IsMatroidCI) : matroidCI (matroidOfCI hFin hCI) = 𝒢 := by
  refine CIStructure.ext_indep (by simp) fun i j K ↦ ?_
  rw [matroidCI_indep_iff, matroidOfCI_ground]
  refine ⟨fun ⟨hs, hrk⟩ ↦ ?_, fun hind ↦ ?_⟩
  · obtain ⟨hij, hiE, hjE, hKE, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hs
    simp_rw [matroidOfCI_rk_eq hFin hCI (insert_subset hiE hKE),
      matroidOfCI_rk_eq hFin hCI (insert_subset hjE hKE),
      matroidOfCI_rk_eq hFin hCI (insert_subset hiE (insert_subset hjE hKE)),
      matroidOfCI_rk_eq hFin hCI hKE] at hrk
    have hrec := recRank_insert_insert hFin hCI hij hiE hjE hKE hiK hjK
    by_contra hni; rw [ite_eq_right_iff.mpr fun h ↦ (hni h).elim] at hrec; omega
  · have hs := hind.mem_ciStatements
    obtain ⟨hij, hiE, hjE, hKE, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hs
    refine ⟨hs, ?_⟩
    simp_rw [matroidOfCI_rk_eq hFin hCI (insert_subset hiE hKE),
      matroidOfCI_rk_eq hFin hCI (insert_subset hjE hKE),
      matroidOfCI_rk_eq hFin hCI (insert_subset hiE (insert_subset hjE hKE)),
      matroidOfCI_rk_eq hFin hCI hKE]
    have hrec := recRank_insert_insert hFin hCI hij hiE hjE hKE hiK hjK
    rw [ite_eq_left_iff.mpr fun h ↦ (h hind).elim] at hrec; omega

/-- Left inverse of the cryptomorphism: on any finite loopless matroid `M`,
`matroidOfCI M.ground_finite (matroidCI_isMatroidCI M) = M`. -/
@[simp]
theorem matroidOfCI_matroidCI (M : Matroid α) [M.Finite] [M.Loopless] :
    matroidOfCI M.ground_finite (matroidCI_isMatroidCI M) = M := by
  let hMFin : (matroidCI M).ground.Finite := M.ground_finite
  change matroidOfCI hMFin (matroidCI_isMatroidCI M) = M
  have hrk_eq : ∀ X ⊆ M.E, recRank (matroidCI M) hMFin X = M.rk X := fun X hXE ↦ by
    let S := (hMFin.inter_of_left X).toFinset
    have hScoe : (S : Set α) = X := by
      rw [Finite.coe_toFinset, matroidCI_ground, inter_eq_self_of_subset_right hXE]
    have h1 := recRank_coe_int hMFin (matroidCI_isMatroidCI M) X
    have h2 := recRankFinsetInt_matroidCI M S.card S rfl (hScoe ▸ hXE)
    rw [hScoe] at h2; exact Int.ofNat.inj (h1.trans h2)
  refine ext_indep (by simp) fun I hIE ↦ ?_
  have hIE' : I ⊆ M.E := by simpa using hIE
  rw [matroidOfCI_indep_iff, matroidCI_ground, and_iff_right hIE', hrk_eq I hIE']
  refine ⟨fun heq ↦ ?_, Indep.rk_eq_ncard⟩
  obtain ⟨J, hJ⟩ := M.exists_isBasis I
  exact (eq_of_subset_of_ncard_le hJ.subset (by rw [← hJ.rk_eq_ncard, heq])
    (M.set_finite I hIE')) ▸ hJ.indep

/-- **Theorem `\label{matroidci}`** (existence part, paper lines 97–103): a CI-structure `𝒢` on a
finite ground set is defined by a loopless finite matroid if and only if `𝒢` satisfies `(SG)` and
`(MCI)`. -/
theorem exists_loopless_matroid_matroidCI_eq_iff {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite) :
    (∃ M : Matroid α, M.Finite ∧ M.Loopless ∧ matroidCI M = 𝒢) ↔ 𝒢.IsMatroidCI :=
  ⟨fun ⟨_, _, _, hEq⟩ ↦ hEq ▸ matroidCI_isMatroidCI _,
    fun hCI ↦ ⟨matroidOfCI hFin hCI, inferInstance, inferInstance, matroidCI_matroidOfCI hFin hCI⟩⟩

/-- Uniqueness part of **Theorem `\label{matroidci}`** (paper line 104): every CI-structure `𝒢` on
a finite ground set satisfying `(SG)` and `(MCI)` is the CI-structure of a unique loopless matroid.
-/
theorem existsUnique_loopless_matroid_matroidCI_eq {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite)
    (hCI : 𝒢.IsMatroidCI) : ∃! M : Matroid α, M.Loopless ∧ matroidCI M = 𝒢 := by
  refine ⟨matroidOfCI hFin hCI, ⟨inferInstance, matroidCI_matroidOfCI hFin hCI⟩, ?_⟩
  rintro M ⟨hML, rfl⟩; have : M.Finite := ⟨hFin⟩; exact (matroidOfCI_matroidCI M).symm

/-- Explicit 1-to-1 correspondence (**Theorem `\label{matroidci}`**, paper lines 97–105) between
loopless matroids on a finite ground set `E` and CI-structures on `E` satisfying `(SG)` and `(MCI)`.
-/
noncomputable def matroidCIBijection (E : Set α) (hE : E.Finite) :
    {M : Matroid α // M.E = E ∧ M.Loopless} ≃
      {𝒢 : CIStructure α // 𝒢.ground = E ∧ 𝒢.IsMatroidCI} where
  toFun M := ⟨matroidCI M.1, M.2.1,
    by have : M.1.Finite := ⟨M.2.1.symm ▸ hE⟩; exact matroidCI_isMatroidCI M.1⟩
  invFun 𝒢 := ⟨matroidOfCI (𝒢.2.1.symm ▸ hE) 𝒢.2.2,
    ⟨by rw [matroidOfCI_ground, 𝒢.2.1], inferInstance⟩⟩
  left_inv M := by
    ext1; have : M.1.Finite := ⟨M.2.1.symm ▸ hE⟩; have : M.1.Loopless := M.2.2
    exact matroidOfCI_matroidCI M.1
  right_inv 𝒢 := by ext1; exact matroidCI_matroidOfCI (𝒢.2.1.symm ▸ hE) 𝒢.2.2

@[simp]
lemma matroidCIBijection_apply_coe (E : Set α) (hE : E.Finite)
    (M : {M : Matroid α // M.E = E ∧ M.Loopless}) :
    ((matroidCIBijection E hE M) : CIStructure α) = matroidCI M.1 := by rfl

@[simp]
lemma matroidCIBijection_symm_apply_coe (E : Set α) (hE : E.Finite)
    (𝒢 : {𝒢 : CIStructure α // 𝒢.ground = E ∧ 𝒢.IsMatroidCI}) :
    ((matroidCIBijection E hE).symm 𝒢 : Matroid α) =
      matroidOfCI (𝒢.2.1.symm ▸ hE) 𝒢.2.2 := by rfl

/-- Non-injectivity of `matroidCI` without looplessness (erratum note on paper line 104):
`U_{0,1}` (single loop) and `U_{1,1}` (single coloop) are distinct matroids on `Fin 1` with the
same CI-structure. -/
theorem exists_ne_matroid_matroidCI_eq :
    Matroid.unif 0 1 ≠ Matroid.unif 1 1 ∧
      matroidCI (Matroid.unif 0 1) = matroidCI (Matroid.unif 1 1) := by
  refine ⟨fun hEq ↦ ?_, CIStructure.ext_indep (by simp [unif_ground]) fun i j K ↦ ?_⟩
  · have h0 : (Matroid.unif 0 1).rk Set.univ = 0 := by simp [unif_rk_eq]
    have h1 : (Matroid.unif 1 1).rk Set.univ = 1 := by simp [unif_rk_eq]
    rw [hEq] at h0; omega
  · obtain rfl := Subsingleton.elim i j; simp [matroidCI_indep_iff]

private lemma insert_sdiff_pair_eq {C : Set α} {i j : α} (hij : i ≠ j) (hjC : j ∈ C) :
    insert j (C \ {i, j}) = C \ {i} := by
  ext x; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h ▸ hjC, h ▸ hij.symm⟩) fun ⟨hxC, hx⟩ ↦ ⟨hxC, (mt Or.inl) hx⟩,
    fun ⟨hxC, hxi⟩ ↦ (eq_or_ne x j).elim Or.inl fun hxj ↦ Or.inr ⟨hxC, by simp [hxi, hxj]⟩⟩

/-- Independent-set recovery formula `\eqref{indsetsmatroidfromci}` (paper lines 88–92): for any
finite loopless matroid `M` and `S ⊆ M.E`, `M.Indep S ↔ ciStatements S ⊆ (matroidCI M).carrier`. -/
theorem matroid_indep_iff_ciStatements_subset (M : Matroid α) [M.Finite] [M.Loopless]
    {S : Set α} (hSE : S ⊆ M.E) :
    M.Indep S ↔ ciStatements S ⊆ (matroidCI M).carrier := by
  refine ⟨fun hI s hs ↦ ?_, fun hci ↦ ?_⟩
  · obtain ⟨i, j, hij, ⟨hiS, hiK⟩, ⟨hjS, hjK⟩, hKS, hpair⟩ := hs
    have hmk : s = CIStatement.mkStmt i j s.cond := by
      cases s; rw [CIStatement.mkStmt_def]; simp only [CIStatement.mk.injEq] at hpair ⊢
      exact ⟨hpair, trivial⟩
    rw [hmk, ← CIStructure.indep_def, matroidCI_indep_iff]
    refine ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hSE hiS, hSE hjS, hKS.trans hSE, hiK, hjK⟩, ?_⟩
    have hKfin := M.set_finite s.cond (hKS.trans hSE)
    rw [(hI.subset (insert_subset hiS hKS)).rk_eq_ncard,
      (hI.subset (insert_subset hjS hKS)).rk_eq_ncard,
      (hI.subset (insert_subset hiS (insert_subset hjS hKS))).rk_eq_ncard,
      (hI.subset hKS).rk_eq_ncard, ncard_insert_of_notMem hiK hKfin,
      ncard_insert_of_notMem hjK hKfin,
      ncard_insert_of_notMem (by simp [hij, hiK]) (hKfin.insert j),
      ncard_insert_of_notMem hjK hKfin]
    omega
  · by_contra hnotI
    obtain ⟨C, hCS, hC⟩ := ((not_indep_iff hSE).mp hnotI).exists_isCircuit_subset
    have hCE := hCS.trans hSE; obtain ⟨i, hiC⟩ := hC.nonempty
    have hCi_ne : (C \ {i}).Nonempty := by_contra fun hemp ↦
      hC.not_indep ((Subset.antisymm (fun x hx ↦ by_contra fun hxi ↦
        notMem_empty x (not_nonempty_iff_eq_empty.mp hemp ▸ ⟨hx, hxi⟩))
        (singleton_subset_iff.mpr hiC)) ▸ (M.isNonloop_of_loopless (hCE hiC)).indep)
    obtain ⟨j, hjC, hj_not⟩ := hCi_ne; have hij : i ≠ j := fun h ↦ hj_not (h ▸ mem_singleton i)
    let K : Set α := C \ {i, j}
    have hiK : i ∉ K := fun h ↦ h.2 (Or.inl rfl); have hjK : j ∉ K := fun h ↦ h.2 (Or.inr rfl)
    have hjK_eq := insert_sdiff_pair_eq hij hjC
    have hiK_eq : insert i K = C \ {j} := by
      simpa [K, pair_comm] using insert_sdiff_pair_eq hij.symm hiC
    have hrk := (matroidCI_indep_iff M i j K).mp (hci (mem_ciStatements_mkStmt_iff.mpr
      ⟨hij, hCS hiC, hCS hjC, sdiff_subset.trans hCS, hiK, hjK⟩)) |>.2
    have h_ind_jK : M.Indep (insert j K) := hjK_eq ▸ hC.sdiff_singleton_indep hiC
    have h_ind_iK : M.Indep (insert i K) := hiK_eq ▸ hC.sdiff_singleton_indep hjC
    have hKfin := M.set_finite K (sdiff_subset.trans hCE)
    have h_rk_K : M.rk K = K.ncard := (h_ind_iK.subset (subset_insert i K)).rk_eq_ncard
    have h_rk_iK : M.rk (insert i K) = K.ncard + 1 := by
      rw [h_ind_iK.rk_eq_ncard, ncard_insert_of_notMem hiK hKfin]
    have h_rk_jK : M.rk (insert j K) = K.ncard + 1 := by
      rw [h_ind_jK.rk_eq_ncard, ncard_insert_of_notMem hjK hKfin]
    have h_rk_C : M.rk (insert i (insert j K)) = K.ncard + 1 := by
      rw [hjK_eq, (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hCE hiC)).mp
        (hC.mem_closure_sdiff_singleton_of_mem hiC), ← hjK_eq, h_rk_jK]
    omega

/-- Candidate independent sets `{S ⊆ E : 𝒜_S ⊆ 𝒢}` determined by `\eqref{indsetsmatroidfromci}`. -/
def CIStructure.indepSets (𝒢 : CIStructure α) : Set (Set α) :=
  {S | S ⊆ 𝒢.ground ∧ ciStatements S ⊆ 𝒢.carrier}

lemma CIStructure.indepSets_def (𝒢 : CIStructure α) :
    𝒢.indepSets = {S | S ⊆ 𝒢.ground ∧ ciStatements S ⊆ 𝒢.carrier} := by rfl

@[simp]
lemma CIStructure.mem_indepSets_iff {𝒢 : CIStructure α} {S : Set α} :
    S ∈ 𝒢.indepSets ↔ S ⊆ 𝒢.ground ∧ ciStatements S ⊆ 𝒢.carrier := Iff.rfl

/-- Matúš's characterization (paper lines 96–97): a CI-structure `𝒢` on a finite ground set is
defined by a matroid if and only if the family `𝒢.indepSets` obtained from
`\eqref{indsetsmatroidfromci}` is the family of independent sets of a matroid whose CI-structure is
`𝒢`. -/
theorem matus_matroidCI_iff {𝒢 : CIStructure α} (hFin : 𝒢.ground.Finite) :
    (∃ M : Matroid α, M.Finite ∧ matroidCI M = 𝒢) ↔
      ∃ M : Matroid α, M.E = 𝒢.ground ∧ (∀ S, M.Indep S ↔ S ∈ 𝒢.indepSets) ∧ matroidCI M = 𝒢 := by
  refine ⟨fun ⟨M₀, _, hEq⟩ ↦ ?_, fun ⟨M, hME, _, hEq⟩ ↦ ⟨M, ⟨hME ▸ hFin⟩, hEq⟩⟩
  have hCI : 𝒢.IsMatroidCI := hEq ▸ matroidCI_isMatroidCI M₀
  let M := matroidOfCI hFin hCI; have hMG : matroidCI M = 𝒢 := matroidCI_matroidOfCI hFin hCI
  refine ⟨M, matroidOfCI_ground hFin hCI, fun S ↦ ?_, hMG⟩
  rw [CIStructure.mem_indepSets_iff]
  refine ⟨fun hI ↦ ?_, fun ⟨hSE, hci⟩ ↦ ?_⟩
  · have hSE : S ⊆ 𝒢.ground := matroidOfCI_ground hFin hCI ▸ hI.subset_ground
    rw [← hMG]
    exact ⟨hSE, (matroid_indep_iff_ciStatements_subset M (by simpa [M] using hSE)).mp hI⟩
  · rw [← hMG] at hci
    exact (matroid_indep_iff_ciStatements_subset M (by simpa [M] using hSE)).mpr hci

end Cryptomorphism

/-! ### 3. CI-Structure Operation Identities -/

section OperationIdentities

variable {α : Type*}

/-- Iterated deletion of CI-structures: `(𝒢 \ A) \ B = 𝒢 \ (A ∪ B)` (paper line 202). -/
@[simp]
theorem CIStructure.delete_delete (𝒢 : CIStructure α) (A B : Set α) :
    (𝒢.delete A).delete B = 𝒢.delete (A ∪ B) := by
  refine CIStructure.ext_indep sdiff_sdiff_left fun i j K ↦ ?_
  simp only [CIStructure.delete_indep_iff, CIStructure.delete_ground, sdiff_sdiff_left]
  exact ⟨fun ⟨⟨h, _⟩, hs⟩ ↦ ⟨h, hs⟩,
    fun ⟨h, hs⟩ ↦ ⟨⟨h, ciStatements_mono (sdiff_subset_sdiff_right subset_union_left) hs⟩, hs⟩⟩

/-- Iterated contraction of CI-structures: `(𝒢 / A) / B = 𝒢 / (A ∪ B)` (paper line 202). -/
@[simp]
theorem CIStructure.contract_contract (𝒢 : CIStructure α) (A B : Set α) :
    (𝒢.contract A).contract B = 𝒢.contract (A ∪ B) := by
  refine CIStructure.ext_indep sdiff_sdiff_left fun i j K ↦ ?_
  simp only [CIStructure.contract_indep_iff, CIStructure.contract_ground, sdiff_sdiff_left]
  rw [show K ∪ (B ∩ (𝒢.ground \ A)) ∪ (A ∩ 𝒢.ground) = K ∪ ((A ∪ B) ∩ 𝒢.ground) by
    ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto]
  refine ⟨fun ⟨hs, _, hind⟩ ↦ ⟨hs, hind⟩, fun ⟨hs, hind⟩ ↦ ⟨hs, ?_, hind⟩⟩
  obtain ⟨hij, hi, hj, hK, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hs
  exact mem_ciStatements_mkStmt_iff.mpr ⟨hij, ⟨hi.1, fun h ↦ hi.2 (Or.inl h)⟩,
    ⟨hj.1, fun h ↦ hj.2 (Or.inl h)⟩,
    union_subset (hK.trans (sdiff_subset_sdiff_right subset_union_left)) inter_subset_right,
    fun h ↦ h.elim hiK fun hB ↦ hi.2 (Or.inr hB.1),
    fun h ↦ h.elim hjK fun hB ↦ hj.2 (Or.inr hB.1)⟩

/-- Commutativity of deletion and contraction on disjoint subsets:
`(𝒢 \ A) / B = (𝒢 / B) \ A` when `Disjoint A B` (paper line 202). -/
theorem CIStructure.delete_contract_comm (𝒢 : CIStructure α) {A B : Set α}
    (hAB : Disjoint A B) : (𝒢.delete A).contract B = (𝒢.contract B).delete A := by
  refine CIStructure.ext_indep (sdiff_right_comm 𝒢.ground A B) fun i j K ↦ ?_
  simp only [CIStructure.contract_indep_iff, CIStructure.delete_indep_iff,
    CIStructure.delete_ground, CIStructure.contract_ground]
  rw [show B ∩ (𝒢.ground \ A) = B ∩ 𝒢.ground by
    ext x; simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, disjoint_right.mp hAB h.1⟩⟩]
  have hsrc := sdiff_right_comm 𝒢.ground A B
  refine ⟨fun ⟨hs, hind, _⟩ ↦ ⟨⟨ciStatements_mono (hsrc ▸ sdiff_subset) hs, hind⟩, hsrc ▸ hs⟩,
    fun ⟨⟨_, hind⟩, hs⟩ ↦ ⟨hsrc ▸ hs, hind, ?_⟩⟩
  obtain ⟨hij, hi, hj, hK, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hs
  exact mem_ciStatements_mkStmt_iff.mpr ⟨hij, ⟨hi.1.1, hi.2⟩, ⟨hj.1.1, hj.2⟩,
    union_subset (hK.trans fun _ hx ↦ ⟨hx.1.1, hx.2⟩)
      (fun _ hx ↦ ⟨hx.2, disjoint_right.mp hAB hx.1⟩),
    fun h ↦ h.elim hiK fun hB ↦ hi.1.2 hB.1, fun h ↦ h.elim hjK fun hB ↦ hj.1.2 hB.1⟩

/-- Duality exchanges deletion and contraction: `(𝒢 \ A)* = 𝒢* / A` (paper line 202). -/
theorem CIStructure.dual_delete (𝒢 : CIStructure α) (A : Set α) :
    (𝒢.delete A).dual = 𝒢.dual.contract A := by
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  simp only [CIStructure.dual_indep_iff, CIStructure.contract_indep_iff,
    CIStructure.delete_indep_iff, CIStructure.delete_ground, CIStructure.dual_ground]
  have hset : (𝒢.ground \ A) \ insert i (insert j K) =
      𝒢.ground \ insert i (insert j (K ∪ (A ∩ 𝒢.ground))) := by
    ext x; simp only [mem_sdiff, mem_insert_iff, mem_union, mem_inter_iff]; tauto
  refine ⟨fun ⟨hs, hind, _⟩ ↦ ?_, fun ⟨hs, _, hind⟩ ↦ ?_⟩
  · obtain ⟨hij, hi, hj, hK, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hs
    exact ⟨hs, mem_ciStatements_mkStmt_iff.mpr ⟨hij, hi.1, hj.1,
      union_subset (hK.trans sdiff_subset) inter_subset_right,
      by simp [hiK, hi.2], by simp [hjK, hj.2]⟩, hset ▸ hind⟩
  · obtain ⟨hij, hi, hj, _, _, _⟩ := mem_ciStatements_mkStmt_iff.mp hs
    exact ⟨hs, hset.symm ▸ hind,
      mem_ciStatements_mkStmt_iff.mpr ⟨hij, hi, hj, sdiff_subset, by simp, by simp⟩⟩

/-- Duality exchanges contraction and deletion: `(𝒢 / A)* = 𝒢* \ A` (paper line 202). -/
theorem CIStructure.dual_contract (𝒢 : CIStructure α) (A : Set α) :
    (𝒢.contract A).dual = 𝒢.dual.delete A := by
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  simp only [CIStructure.dual_indep_iff, CIStructure.contract_indep_iff,
    CIStructure.delete_indep_iff, CIStructure.contract_ground, CIStructure.dual_ground]
  have hset : ∀ {i j : α} {K : Set α}, i ∉ A → j ∉ A → K ⊆ 𝒢.ground \ A →
      ((𝒢.ground \ A) \ insert i (insert j K)) ∪ (A ∩ 𝒢.ground) =
        𝒢.ground \ insert i (insert j K) := fun hiA hjA hKA ↦ by
    ext x; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_inter_iff]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1.1, h1.2⟩) fun ⟨hxA, hxE⟩ ↦ ⟨hxE, ?_⟩,
      fun ⟨hxE, hx⟩ ↦ (em (x ∈ A)).elim (fun hxA ↦ Or.inr ⟨hxA, hxE⟩)
        fun hxA ↦ Or.inl ⟨⟨hxE, hxA⟩, hx⟩⟩
    rintro (rfl | rfl | hxK) <;> [exact hiA hxA; exact hjA hxA; exact (hKA hxK).2 hxA]
  refine ⟨fun ⟨hs, _, hind⟩ ↦ ?_, fun ⟨⟨_, hind⟩, hs⟩ ↦ ?_⟩
  · obtain ⟨_, hi, hj, hK, _, _⟩ := mem_ciStatements_mkStmt_iff.mp hs
    exact ⟨⟨ciStatements_mono sdiff_subset hs, hset hi.2 hj.2 hK ▸ hind⟩, hs⟩
  · obtain ⟨hij, hi, hj, hK, _, _⟩ := mem_ciStatements_mkStmt_iff.mp hs
    exact ⟨hs, mem_ciStatements_mkStmt_iff.mpr ⟨hij, hi, hj, sdiff_subset, by simp, by simp⟩,
      (hset hi.2 hj.2 hK).symm ▸ hind⟩

/-- Duality of CI-structures is an involution: `𝒢** = 𝒢` (paper line 202). -/
@[simp]
theorem CIStructure.dual_dual (𝒢 : CIStructure α) : 𝒢.dual.dual = 𝒢 := by
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  simp only [CIStructure.dual_indep_iff, CIStructure.dual_ground]
  have hset : ∀ {E : Set α} {i j : α} {K : Set α},
      K ⊆ E → i ∉ K → j ∉ K → E \ insert i (insert j (E \ insert i (insert j K))) = K :=
    fun hKE hiK hjK ↦ by
      ext x; simp only [mem_sdiff, mem_insert_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ by_contra fun hxK ↦ hx (Or.inr (Or.inr ⟨hxE, fun h ↦
          h.elim (fun h ↦ hx (Or.inl h)) fun h ↦ h.elim (fun h ↦ hx (Or.inr (Or.inl h))) hxK⟩)),
        fun hxK ↦ ⟨hKE hxK, ?_⟩⟩
      rintro (rfl | rfl | ⟨_, hx⟩) <;>
        [exact hiK hxK; exact hjK hxK; exact hx (Or.inr (Or.inr hxK))]
  refine ⟨fun ⟨hs, _, hind⟩ ↦ ?_, fun hind ↦ ?_⟩
  · obtain ⟨_, _, _, hKE, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hs
    exact (hset hKE hiK hjK) ▸ hind
  · obtain ⟨hij, hiE, hjE, hKE, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hind.mem_ciStatements
    exact ⟨hind.mem_ciStatements,
      mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, sdiff_subset, by simp, by simp⟩,
      (hset hKE hiK hjK).symm ▸ hind⟩

end OperationIdentities

end Papers.arxiv_2303_06668
