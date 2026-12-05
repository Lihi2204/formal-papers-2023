module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, Gretchen L. Matthews,
   Alberto Ravagnani, Julia Shapiro, "Multishot Adversarial Network Decoding", arXiv:2307.08839
   (v1), https://arxiv.org/abs/2307.08839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08839.NetworkProperties

import Mathlib.Data.Fintype.Pi

/-!
# One-Shot Capacities of the Diamond, Mirrored Diamond, `C_t`, and `D_t` Networks

This module formalizes the one-shot unambiguous code sizes and capacities recalled in Section 2 of
*Multishot Adversarial Network Decoding* (`arXiv:2307.08839v1`):

* **Diamond Network `D = ([1, 2], [1, 1])`** (`[BEEMER202236, Theorem 13]`):
  `maxCodeCard_diamondNet` and `oneShotCapacity_diamondNet` prove
  `M₁(D, A_D; A) = |A| - 1` and `C₁(D, A_D) = log_{|A|}(|A| - 1)` for `|A| ≥ 2`.
* **Family `D_t = ([2t, 2t], [1, 1])`** (`[beemer2023network, Section V.C]`):
  `maxCodeCard_familyD` and `oneShotCapacity_familyD` prove `M₁(D_t, A_{D_t}; A) = |A|` and
  `C₁(D_t, A_{D_t}) = 1` for `t ≥ 1`.
* **Mirrored Diamond Network `S = ([2, 2], [1, 1])`** (`[BEEMER202236, Proposition 14]`):
  `maxCodeCard_mirroredNet` and `oneShotCapacity_mirroredNet` deduce `M₁(S, A_S; A) = |A|` and
  `C₁(S, A_S) = 1` as the `t = 1` specialization of `D_t`.
* **Family `C_t = ([t, t + 1], [t, t])`** (`[beemer2023network, Section V.C]`):
  `maxCodeCard_familyC` and `oneShotCapacity_familyC` prove `M₁(C_t, A_{C_t}; A) = |A|` and
  `C₁(C_t, A_{C_t}) = 1` for `t ≥ 2` via a 3-regime intermediate encoder at `V_1` and a threshold
  decoder at `T`.
-/

public section

open InformationTheory

namespace Papers.arxiv_2307_08839

section DiamondBaselines

/-- **Diamond Network one-shot maximum code size** (`[BEEMER202236, Theorem 13]`):
for any finite alphabet `A` with `|A| ≥ 2`, `M₁(D, A_D; A) = |A| - 1`. -/
theorem maxCodeCard_diamondNet (A : Type*) [Fintype A] [Nonempty A] (hA : 2 ≤ Fintype.card A) :
    diamondNet.maxCodeCard diamondAdv A (twoLevelGraph_isAcyclic _ _) = Fintype.card A - 1 := by
  classical
  have hcard_sub : ∀ a₀ : A, Fintype.card {a : A // a ≠ a₀} = Fintype.card A - 1 := by
    intro a₀
    have hfilt : (Finset.univ.filter fun a : A ↦ a ≠ a₀) = Finset.univ.erase a₀ := by ext a; simp
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ a₀),
      Finset.card_univ]
  apply le_antisymm
  · rw [AdversarialNetwork.maxCodeCard_le_iff]
    intro F C _ hC
    rw [isUnambiguousCode_twoLevel_iff, AdversarialChannel.isUnambiguous_iff] at hC
    obtain ⟨a₀, col, hcol⟩ := exists_diamondColoring A hA (diamondMap₂ F)
    let g : (diamondNet.graph.outEdges diamondNet.source → A) → {a : A // a ≠ a₀} :=
      fun x ↦ col (diamondInEquiv A x).2
    have hinj : Set.InjOn g (C : Set _) := by
      intro x hx y hy heq
      by_contra hxy
      obtain ⟨h1, h2⟩ := diamond_disjoint_rows_cols A F (hC (x := x) hx (y := y) hy hxy)
      exact hcol (diamondInEquiv A x).2 (diamondInEquiv A y).2 h1 h2 heq
    have hcard_le : C.card ≤ Fintype.card {a : A // a ≠ a₀} := by
      rw [← Finset.card_univ (α := {a : A // a ≠ a₀})]
      exact Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hinj
    rwa [hcard_sub a₀] at hcard_le
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let f : ∀ k : Fin 2, (Fin (twoBranch 1 2 k) → A) → (Fin (twoBranch 1 1 k) → A) := fun
      | ⟨0, _⟩ => fun u _ ↦ u 0
      | ⟨1, _⟩ => fun u _ ↦ if u 0 = u 1 then u 0 else a₀
    let F : diamondNet.NetworkCode A := mkTwoLevelCode (twoBranch 1 2) (twoBranch 1 1) f
    let cw : A → (diamondNet.graph.outEdges diamondNet.source → A) :=
      fun a ↦ (diamondInEquiv A).symm (a, a, a)
    let C : Finset (diamondNet.graph.outEdges diamondNet.source → A) :=
      (Finset.univ.filter fun a : A ↦ a ≠ a₀).image cw
    have hcw_inj : Function.Injective cw := fun a b hab ↦ by
      have h1 := congrArg (diamondInEquiv A) hab
      simp only [cw, Equiv.apply_symm_apply, Prod.mk.injEq] at h1
      exact h1.1
    have hne : C.Nonempty := by
      obtain ⟨a₁, ha₁⟩ := exists_ne a₀
      exact ⟨cw a₁, Finset.mem_image.mpr ⟨a₁, by simp [ha₁], rfl⟩⟩
    have hcard : C.card = Fintype.card A - 1 := by
      rw [Finset.card_image_of_injective _ hcw_inj, ← hcard_sub a₀, Fintype.card_subtype]
    have hC : diamondNet.IsUnambiguousCode diamondAdv A (twoLevelGraph_isAcyclic _ _) F
        (C : Set _) := by
      rw [isUnambiguousCode_twoLevel_iff, AdversarialChannel.isUnambiguous_iff]
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hab : a ≠ b := fun h ↦ hxy (congrArg cw h)
      rw [Set.disjoint_left]
      intro z hzx hzy
      rw [mem_diamondTransferChannel_iff] at hzx hzy
      simp only [F, cw, Equiv.apply_symm_apply, diamondMap₁_mkTwoLevelCode,
        diamondMap₂_mkTwoLevelCode] at hzx hzy
      have hbranch : ∀ (c : A),
          (∃ a₁' : A, (diamondOutEquiv A z).1 = f 0 (fun _ ↦ a₁') 0 ∧
            (diamondOutEquiv A z).2 = f 1 (fun m ↦ if m.1 = 0 then c else c) 0) ∨
          (∃ a₂' : A, (diamondOutEquiv A z).1 = f 0 (fun _ ↦ c) 0 ∧
            (diamondOutEquiv A z).2 = f 1 (fun m ↦ if m.1 = 0 then a₂' else c) 0) ∨
          (∃ a₃' : A, (diamondOutEquiv A z).1 = f 0 (fun _ ↦ c) 0 ∧
            (diamondOutEquiv A z).2 = f 1 (fun m ↦ if m.1 = 0 then c else a₃') 0) →
          ((diamondOutEquiv A z).1 = c ∧ (diamondOutEquiv A z).2 = a₀) ∨
            (diamondOutEquiv A z).2 = c := by
        intro c hc
        rcases hc with ⟨_, _, hb₂⟩ | ⟨a₂', hb₁, hb₂⟩ | ⟨a₃', hb₁, hb₂⟩
        · right; simpa [f] using hb₂
        · dsimp [f] at hb₁ hb₂
          split_ifs at hb₂ with h
          · exact Or.inr (hb₂.trans h)
          · exact Or.inl ⟨hb₁, hb₂⟩
        · dsimp [f] at hb₁ hb₂
          split_ifs at hb₂ with h
          · exact Or.inr hb₂
          · exact Or.inl ⟨hb₁, hb₂⟩
      rcases hbranch a hzx with ⟨hza1, hza2⟩ | hza2 <;>
        rcases hbranch b hzy with ⟨hzb1, hzb2⟩ | hzb2
      · exact hab (hza1.symm.trans hzb1)
      · exact hb (hzb2.symm.trans hza2)
      · exact ha (hza2.symm.trans hzb2)
      · exact hab (hza2.symm.trans hzb2)
    simpa [hcard] using
      diamondNet.card_le_maxCodeCard diamondAdv A (twoLevelGraph_isAcyclic _ _) F hne hC

/-- **Diamond Network one-shot capacity** (`[BEEMER202236, Theorem 13]`):
for any finite alphabet `A` with `|A| ≥ 2`, `C₁(D, A_D) = log_{|A|}(|A| - 1)`. -/
theorem oneShotCapacity_diamondNet (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    diamondNet.oneShotCapacity diamondAdv A (twoLevelGraph_isAcyclic _ _) =
      Real.logb (Fintype.card A) ((Fintype.card A : ℝ) - 1) := by
  rw [AdversarialNetwork.oneShotCapacity_def, maxCodeCard_diamondNet A hA,
    Nat.cast_sub (by omega), Nat.cast_one]

end DiamondBaselines

section FamilyDBaselines

private def symCount {n : ℕ} {A : Type*} [DecidableEq A] (u : Fin n → A) (a : A) : ℕ :=
  (Finset.univ.filter fun m : Fin n ↦ u m = a).card

private lemma symCount_add_ne_card {n : ℕ} {A : Type*} [DecidableEq A] (u : Fin n → A) (a : A) :
    symCount u a + (Finset.univ.filter fun m : Fin n ↦ u m ≠ a).card = n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun m : Fin n ↦ u m = a)
  simpa [symCount, Finset.card_univ, Fintype.card_fin] using h

private lemma symCount_add_le_of_ne {n : ℕ} {A : Type*} [DecidableEq A]
    (u : Fin n → A) {a b : A} (hab : a ≠ b) :
    symCount u a + symCount u b ≤ n := by
  have hdisj : Disjoint (Finset.univ.filter fun m : Fin n ↦ u m = a)
      (Finset.univ.filter fun m : Fin n ↦ u m = b) := by
    rw [Finset.disjoint_filter]
    exact fun _ _ hma hmb ↦ hab (hma.symm.trans hmb)
  calc symCount u a + symCount u b
      = ((Finset.univ.filter fun m : Fin n ↦ u m = a) ∪
          (Finset.univ.filter fun m : Fin n ↦ u m = b)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := Finset.card_fin n

private lemma symCount_le_ne_card_of_ne {n : ℕ} {A : Type*} [DecidableEq A]
    (u : Fin n → A) {a c : A} (hca : c ≠ a) :
    symCount u c ≤ (Finset.univ.filter fun m : Fin n ↦ u m ≠ a).card := by
  refine Finset.card_le_card fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  exact hm ▸ hca

private lemma twoBranch_maxCodeCard_ge_of_decoder {a b c d t : ℕ} (ha : 0 < a)
    {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (f : ∀ k : Fin 2, (Fin (twoBranch a b k) → A) → (Fin (twoBranch c d k) → A))
    (dec : (Fin c → A) → (Fin d → A) → A)
    (hdec : ∀ (msg : A) (u₀ : Fin a → A) (u₁ : Fin b → A),
      (Finset.univ.filter fun m : Fin a ↦ u₀ m ≠ msg).card +
        (Finset.univ.filter fun m : Fin b ↦ u₁ m ≠ msg).card ≤ t →
      dec (f 0 u₀) (f 1 u₁) = msg) :
    Fintype.card A ≤
      (twoLevelNetwork (twoBranch a b) (twoBranch c d)).maxCodeCard
        (firstLevelAdv (twoBranch a b) (twoBranch c d) t) A (twoLevelGraph_isAcyclic _ _) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let F := mkTwoLevelCode (twoBranch a b) (twoBranch c d) f
  let cw : A → ((twoLevelNetwork (twoBranch a b) (twoBranch c d)).graph.outEdges
      (twoLevelNetwork (twoBranch a b) (twoBranch c d)).source → A) :=
    fun msg ↦ (twoLevelInEquiv (twoBranch a b) (twoBranch c d) A).symm fun _ _ ↦ msg
  let C := Finset.univ.image cw
  have hcw_inj : Function.Injective cw := fun x y hxy ↦ by
    have h1 := congrArg (fun g ↦ twoLevelInEquiv _ _ A g 0 (⟨0, ha⟩ : Fin a)) hxy
    simpa [cw] using h1
  have hne : C.Nonempty := ⟨cw a₀, Finset.mem_image.mpr ⟨a₀, Finset.mem_univ a₀, rfl⟩⟩
  have hcard : C.card = Fintype.card A := by
    rw [Finset.card_image_of_injective _ hcw_inj, Finset.card_univ]
  have hC : (twoLevelNetwork (twoBranch a b) (twoBranch c d)).IsUnambiguousCode
      (firstLevelAdv (twoBranch a b) (twoBranch c d) t) A
      (twoLevelGraph_isAcyclic _ _) F (C : Set _) := by
    rw [isUnambiguousCode_twoLevel_iff, AdversarialChannel.isUnambiguous_iff]
    intro x hx y hy hxy
    obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hmne : m₁ ≠ m₂ := fun h ↦ hxy (congrArg cw h)
    rw [Set.disjoint_left]
    intro z hzx hzy
    rw [mem_twoLevelTransferChannel_iff] at hzx hzy
    have hrec : ∀ msg : A,
        (∃ u' : TwoLevelIn (twoBranch a b) A,
          {p : (k : Fin 2) × Fin (twoBranch a b k) |
            u' p.1 p.2 ≠ twoLevelInEquiv _ _ A (cw msg) p.1 p.2}.ncard ≤ t ∧
          ∀ k : Fin 2, twoLevelOutEquiv _ _ A z k = extractTwoLevelMap _ _ F k (u' k)) →
        dec (twoLevelOutEquiv _ _ A z 0) (twoLevelOutEquiv _ _ A z 1) = msg := by
      rintro msg ⟨u', herr, hout⟩
      simp only [cw, Equiv.apply_symm_apply] at herr
      let E₀ : Finset (Fin a) := Finset.univ.filter fun m : Fin a ↦ u' 0 m ≠ msg
      let E₁ : Finset (Fin b) := Finset.univ.filter fun m : Fin b ↦ u' 1 m ≠ msg
      let emb₀ : Fin a → (k : Fin 2) × Fin (twoBranch a b k) := fun m ↦ ⟨0, m⟩
      let emb₁ : Fin b → (k : Fin 2) × Fin (twoBranch a b k) := fun m ↦ ⟨1, m⟩
      have hdisj : Disjoint (E₀.image emb₀) (E₁.image emb₁) := by
        rw [Finset.disjoint_left]
        rintro _ h0 h1
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h0
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1
        cases h
      have hsub : ((E₀.image emb₀ ∪ E₁.image emb₁ : Finset _) :
          Set ((k : Fin 2) × Fin (twoBranch a b k))) ⊆ {p | u' p.1 p.2 ≠ msg} := by
        intro p hp
        rw [Finset.mem_coe, Finset.mem_union] at hp
        rcases hp with h0 | h1
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h0; exact (Finset.mem_filter.mp hm).2
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hm).2
      have hnc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans herr
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)] at hnc
      have hout0 : twoLevelOutEquiv _ _ A z 0 = f 0 (u' 0) := by simpa [F] using hout 0
      have hout1 : twoLevelOutEquiv _ _ A z 1 = f 1 (u' 1) := by simpa [F] using hout 1
      rw [hout0, hout1]
      exact hdec msg (u' 0) (u' 1) hnc
    exact hmne ((hrec m₁ hzx).symm.trans (hrec m₂ hzy))
  simpa [hcard] using
    (twoLevelNetwork (twoBranch a b) (twoBranch c d)).card_le_maxCodeCard
      (firstLevelAdv (twoBranch a b) (twoBranch c d) t) A (twoLevelGraph_isAcyclic _ _) F hne hC

private noncomputable def majoritySymbol {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (a₀ : A) (t : ℕ) (u : Fin n → A) : A :=
  if h : ∃ b : A, t + 1 ≤ symCount u b then Classical.choose h else a₀

private lemma majoritySymbol_eq_of_ge {t : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (a₀ : A) (u : Fin (2 * t) → A) {a : A} (ha : t + 1 ≤ symCount u a) :
    majoritySymbol a₀ t u = a := by
  have hex : ∃ b : A, t + 1 ≤ symCount u b := ⟨a, ha⟩
  rw [majoritySymbol, dite_eq_left hex]
  by_contra hne
  have hspec : t + 1 ≤ symCount u (Classical.choose hex) := Classical.choose_spec hex
  have hsum := symCount_add_le_of_ne u hne
  omega

private lemma majoritySymbol_eq_or_default {t : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (a₀ : A) (u : Fin (2 * t) → A) {a : A}
    (herr : (Finset.univ.filter fun m : Fin (2 * t) ↦ u m ≠ a).card ≤ t) :
    majoritySymbol a₀ t u = a ∨ majoritySymbol a₀ t u = a₀ := by
  by_cases hex : ∃ b : A, t + 1 ≤ symCount u b
  · left
    rw [majoritySymbol, dite_eq_left hex]
    by_contra hne
    have hspec : t + 1 ≤ symCount u (Classical.choose hex) := Classical.choose_spec hex
    have hle := symCount_le_ne_card_of_ne u hne
    omega
  · right
    rw [majoritySymbol, dite_eq_right hex]

/-- **Family `D_t` one-shot maximum code size** (`[beemer2023network, Section V.C]`):
for any `t ≥ 1` and finite nonempty alphabet `A`, `M₁(D_t, A_{D_t}; A) = |A|`. -/
theorem maxCodeCard_familyD (A : Type*) [Fintype A] [Nonempty A] {t : ℕ} (ht : 1 ≤ t) :
    (familyD t).maxCodeCard (familyDAdv t) A (twoLevelGraph_isAcyclic _ _) = Fintype.card A := by
  classical
  apply le_antisymm
  · rw [AdversarialNetwork.maxCodeCard_le_iff]
    intro F C _ hC
    have hcut := (familyD t).card_le_pow_forwardCut (familyDAdv t) A (twoLevelGraph_isAcyclic _ _)
      (Finset.mem_singleton_self _) (isForwardCut_source_midZero _ _) hC
    rwa [familyD_cut_exponent t, pow_one] at hcut
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    refine twoBranch_maxCodeCard_ge_of_decoder (by omega : 0 < 2 * t)
      (fun _ u _ ↦ majoritySymbol a₀ t u)
      (fun y₀ y₁ ↦ if y₀ 0 = a₀ then y₁ 0 else y₀ 0) fun c u₀ u₁ herr ↦ ?_
    have h0 : majoritySymbol a₀ t u₀ = c ∨ majoritySymbol a₀ t u₀ = a₀ :=
      majoritySymbol_eq_or_default a₀ u₀ (by omega)
    have h1 : majoritySymbol a₀ t u₁ = c ∨ majoritySymbol a₀ t u₁ = a₀ :=
      majoritySymbol_eq_or_default a₀ u₁ (by omega)
    have h01 : majoritySymbol a₀ t u₀ = c ∨ majoritySymbol a₀ t u₁ = c := by
      by_cases hlt0 : (Finset.univ.filter fun m : Fin (2 * t) ↦ u₀ m ≠ c).card < t
      · have hcnt0 := symCount_add_ne_card u₀ c
        exact Or.inl (majoritySymbol_eq_of_ge a₀ u₀ (by omega))
      · have hcnt1 := symCount_add_ne_card u₁ c
        exact Or.inr (majoritySymbol_eq_of_ge a₀ u₁ (by omega))
    dsimp only
    split_ifs with heq
    · rcases h01 with h0c | h1c
      · rcases h1 with h1c | h1a
        · exact h1c
        · exact h1a.trans (heq.symm.trans h0c)
      · exact h1c
    · rcases h0 with h0c | h0a
      · exact h0c
      · exact False.elim (heq h0a)

/-- **Family `D_t` one-shot capacity** (`[beemer2023network, Section V.C]`):
for any `t ≥ 1` and finite alphabet `A` with `|A| ≥ 2`, `C₁(D_t, A_{D_t}) = 1`. -/
theorem oneShotCapacity_familyD (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {t : ℕ} (ht : 1 ≤ t) :
    (familyD t).oneShotCapacity (familyDAdv t) A (twoLevelGraph_isAcyclic _ _) = 1 := by
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  rw [AdversarialNetwork.oneShotCapacity_def, maxCodeCard_familyD A ht, Real.logb_self_eq_one h1q]

/-- **Mirrored Diamond Network one-shot maximum code size** (`[BEEMER202236, Proposition 14]`):
`M₁(S, A_S; A) = |A|` for any finite nonempty alphabet `A`. -/
theorem maxCodeCard_mirroredNet (A : Type*) [Fintype A] [Nonempty A] :
    mirroredNet.maxCodeCard mirroredAdv A (twoLevelGraph_isAcyclic _ _) = Fintype.card A :=
  maxCodeCard_familyD A (le_refl 1)

/-- **Mirrored Diamond Network one-shot capacity** (`[BEEMER202236, Proposition 14]`):
`C₁(S, A_S) = 1` for any finite alphabet `A` with `|A| ≥ 2`. -/
theorem oneShotCapacity_mirroredNet (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    mirroredNet.oneShotCapacity mirroredAdv A (twoLevelGraph_isAcyclic _ _) = 1 :=
  oneShotCapacity_familyD A hA (le_refl 1)

end FamilyDBaselines

section FamilyCBaselines

private def diffZeroCount {t : ℕ} (ht : 2 ≤ t) {A : Type*} [DecidableEq A] (w : Fin t → A) : ℕ :=
  (Finset.univ.filter fun m : Fin t ↦ w m ≠ w ⟨0, by omega⟩).card

private noncomputable def encodeFamilyCV₁ {A : Type*} [Fintype A] [DecidableEq A]
    (a₀ a₁ : A) (t : ℕ) (v : Fin (t + 1) → A) : Fin t → A :=
  if h1 : ∃ x : A, symCount v x = t + 1 then
    fun _ ↦ Classical.choose h1
  else if h2 : ∃ x : A, t + 2 ≤ 2 * symCount v x ∧ 2 * symCount v x ≤ 2 * t then
    let x := Classical.choose h2
    let d := if x = a₀ then a₁ else a₀
    fun m : Fin t ↦ if m.1 < symCount v x - 1 then x else d
  else
    fun m : Fin t ↦ if m.1 = 0 then a₀ else a₁

private noncomputable def decodeFamilyC {A : Type*} [Fintype A] [DecidableEq A]
    (a₀ : A) {t : ℕ} (ht : 2 ≤ t) (u w : Fin t → A) : A :=
  let r := diffZeroCount ht w
  let w0 := w ⟨0, by omega⟩
  if r = 0 ∨ (2 * r ≤ t ∧ r ≤ symCount u w0) then w0
  else if h : ∃ x : A, t + 1 ≤ 2 * symCount u x then Classical.choose h
  else a₀

private lemma decodeFamilyC_eq_of_zero_branch {A : Type*} [Fintype A] [DecidableEq A]
    (a₀ : A) {t : ℕ} (ht : 2 ≤ t) {u w : Fin t → A}
    (h0 : diffZeroCount ht w = 0 ∨
      (2 * diffZeroCount ht w ≤ t ∧ diffZeroCount ht w ≤ symCount u (w ⟨0, by omega⟩))) :
    decodeFamilyC a₀ ht u w = w ⟨0, by omega⟩ := by
  simp [decodeFamilyC, h0]

private lemma decodeFamilyC_eq_of_majority {A : Type*} [Fintype A] [DecidableEq A]
    (a₀ : A) {t : ℕ} (ht : 2 ≤ t) {u w : Fin t → A}
    (hn0 : ¬ (diffZeroCount ht w = 0 ∨
      (2 * diffZeroCount ht w ≤ t ∧ diffZeroCount ht w ≤ symCount u (w ⟨0, by omega⟩))))
    {c : A} (hc : t + 1 ≤ 2 * symCount u c) :
    decodeFamilyC a₀ ht u w = c := by
  have hex : ∃ x : A, t + 1 ≤ 2 * symCount u x := ⟨c, hc⟩
  simp only [decodeFamilyC, hn0, ↓reduceIte, hex, ↓reduceDIte]
  by_contra hne
  have hspec : t + 1 ≤ 2 * symCount u (Classical.choose hex) := Classical.choose_spec hex
  have hsum := symCount_add_le_of_ne u hne
  omega

private lemma encodeFamilyCV₁_case2 {A : Type*} [Fintype A] [DecidableEq A]
    {a₀ a₁ : A} (ha₀₁ : a₁ ≠ a₀) {t : ℕ} (ht : 2 ≤ t) {v : Fin (t + 1) → A}
    (hn1 : ¬ ∃ x : A, symCount v x = t + 1)
    (h2 : ∃ x : A, t + 2 ≤ 2 * symCount v x ∧ 2 * symCount v x ≤ 2 * t) :
    ∃ x : A, t + 2 ≤ 2 * symCount v x ∧ 2 * symCount v x ≤ 2 * t ∧
      encodeFamilyCV₁ a₀ a₁ t v ⟨0, by omega⟩ = x ∧
      diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) = t + 1 - symCount v x ∧
      1 ≤ diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) ∧
      2 * diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) ≤ t := by
  let x := Classical.choose h2
  have hx_lo : t + 2 ≤ 2 * symCount v x := (Classical.choose_spec h2).1
  have hx_hi : 2 * symCount v x ≤ 2 * t := (Classical.choose_spec h2).2
  let d := if x = a₀ then a₁ else a₀
  have hdx : d ≠ x := by
    dsimp [d]; split_ifs with hxa
    · exact fun h ↦ ha₀₁ (h.trans hxa)
    · exact Ne.symm hxa
  have hw : encodeFamilyCV₁ a₀ a₁ t v =
      fun m : Fin t ↦ if m.1 < symCount v x - 1 then x else d := by
    rw [encodeFamilyCV₁, dite_eq_right hn1, dite_eq_left h2]
  have hw0 : encodeFamilyCV₁ a₀ a₁ t v ⟨0, by omega⟩ = x := by
    rw [hw]; simp [show 0 < symCount v x - 1 by omega]
  have hdiff : diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) = t + 1 - symCount v x := by
    rw [diffZeroCount, hw0, hw]
    have hsub : (Finset.univ.filter fun m : Fin t ↦
        (if m.1 < symCount v x - 1 then x else d) ≠ x) =
        Finset.univ.filter fun m : Fin t ↦ ¬ (m.1 < symCount v x - 1) := by ext m; simp [hdx]
    have hlt_card : (Finset.univ.filter fun m : Fin t ↦ m.1 < symCount v x - 1).card =
        symCount v x - 1 := by
      let emb : Fin (symCount v x - 1) → Fin t := fun k ↦ ⟨k.1, by omega⟩
      have himg : (Finset.univ : Finset (Fin (symCount v x - 1))).image emb =
          Finset.univ.filter fun m : Fin t ↦ m.1 < symCount v x - 1 := by
        ext m
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hm ↦ ⟨⟨m.1, hm⟩, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t))) (fun m : Fin t ↦ m.1 < symCount v x - 1)
    rw [hsub]
    rw [Finset.card_univ, Fintype.card_fin, hlt_card] at htot
    omega
  exact ⟨x, hx_lo, hx_hi, hw0, hdiff, by omega, by omega⟩

private lemma encodeFamilyCV₁_case3 {A : Type*} [Fintype A] [DecidableEq A]
    {a₀ a₁ : A} (ha₀₁ : a₁ ≠ a₀) {t : ℕ} (ht : 2 ≤ t) {v : Fin (t + 1) → A}
    (hn1 : ¬ ∃ x : A, symCount v x = t + 1)
    (hn2 : ¬ ∃ x : A, t + 2 ≤ 2 * symCount v x ∧ 2 * symCount v x ≤ 2 * t) :
    encodeFamilyCV₁ a₀ a₁ t v ⟨0, by omega⟩ = a₀ ∧
      diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) = t - 1 ∧
      ∀ x : A, 2 * symCount v x ≤ t + 1 := by
  have hw : encodeFamilyCV₁ a₀ a₁ t v = fun m : Fin t ↦ if m.1 = 0 then a₀ else a₁ := by
    rw [encodeFamilyCV₁, dite_eq_right hn1, dite_eq_right hn2]
  have hw0 : encodeFamilyCV₁ a₀ a₁ t v ⟨0, by omega⟩ = a₀ := by simp [hw]
  have hdiff : diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) = t - 1 := by
    rw [diffZeroCount, hw0, hw]
    have hsub : (Finset.univ.filter fun m : Fin t ↦ (if m.1 = 0 then a₀ else a₁) ≠ a₀) =
        Finset.univ.filter fun m : Fin t ↦ ¬ (m.1 = 0) := by ext m; simp [ha₀₁]
    have hzero : (Finset.univ.filter fun m : Fin t ↦ m.1 = 0) =
        ({⟨0, by omega⟩} : Finset (Fin t)) := by ext m; simp [Fin.ext_iff]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t))) (fun m : Fin t ↦ m.1 = 0)
    rw [hsub]
    rw [Finset.card_univ, Fintype.card_fin, hzero, Finset.card_singleton] at htot
    omega
  refine ⟨hw0, hdiff, fun x ↦ ?_⟩
  push Not at hn1 hn2
  have hne1 := hn1 x
  have hle1 : symCount v x ≤ t + 1 := by
    simpa [symCount] using Finset.card_le_univ (Finset.univ.filter fun m : Fin (t + 1) ↦ v m = x)
  by_contra hgt
  exact Nat.not_lt_of_ge (hn2 x (by omega)) (by omega)

private lemma decodeFamilyC_encodeFamilyCV₁_eq {A : Type*} [Fintype A] [DecidableEq A]
    {a₀ a₁ : A} (ha₀₁ : a₁ ≠ a₀) {t : ℕ} (ht : 2 ≤ t)
    {u : Fin t → A} {v : Fin (t + 1) → A} {c : A}
    (herr : (Finset.univ.filter fun m : Fin t ↦ u m ≠ c).card +
      (Finset.univ.filter fun m : Fin (t + 1) ↦ v m ≠ c).card ≤ t) :
    decodeFamilyC a₀ ht u (encodeFamilyCV₁ a₀ a₁ t v) = c := by
  have hu_cnt : symCount u c + (Finset.univ.filter fun m : Fin t ↦ u m ≠ c).card = t :=
    symCount_add_ne_card u c
  have hv_cnt : symCount v c + (Finset.univ.filter fun m : Fin (t + 1) ↦ v m ≠ c).card = t + 1 :=
    symCount_add_ne_card v c
  by_cases h1 : ∃ x : A, symCount v x = t + 1
  · let x := Classical.choose h1
    have hx : symCount v x = t + 1 := Classical.choose_spec h1
    have hw : encodeFamilyCV₁ a₀ a₁ t v = fun _ ↦ x := by rw [encodeFamilyCV₁, dite_eq_left h1]
    have hxc : x = c := by
      by_contra hne
      have hsum := symCount_add_le_of_ne v hne
      omega
    have hr0 : diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) = 0 := by simp [diffZeroCount, hw]
    rw [decodeFamilyC_eq_of_zero_branch a₀ ht (Or.inl hr0)]
    simp [hw, hxc]
  · by_cases h2 : ∃ x : A, t + 2 ≤ 2 * symCount v x ∧ 2 * symCount v x ≤ 2 * t
    · obtain ⟨x, hx_lo, hx_hi, hw0, hdiff, hr1, hr2⟩ := encodeFamilyCV₁_case2 ha₀₁ ht h1 h2
      by_cases hxc : x = c
      · have hrc : diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) ≤
            symCount u (encodeFamilyCV₁ a₀ a₁ t v ⟨0, by omega⟩) := by
          rw [hw0, hdiff, hxc]; omega
        rw [decodeFamilyC_eq_of_zero_branch a₀ ht (Or.inr ⟨hr2, hrc⟩), hw0, hxc]
      · have hx_le := symCount_le_ne_card_of_ne v hxc
        have hux_le : symCount u (encodeFamilyCV₁ a₀ a₁ t v ⟨0, by omega⟩) ≤
            (Finset.univ.filter fun m : Fin t ↦ u m ≠ c).card := by
          rw [hw0]; exact symCount_le_ne_card_of_ne u hxc
        have hn0 : ¬ (diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) = 0 ∨
            (2 * diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) ≤ t ∧
              diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) ≤
                symCount u (encodeFamilyCV₁ a₀ a₁ t v ⟨0, by omega⟩))) := by omega
        exact decodeFamilyC_eq_of_majority a₀ ht hn0 (by omega)
    · obtain ⟨hw0, hdiff, hall⟩ := encodeFamilyCV₁_case3 ha₀₁ ht h1 h2
      have hvc : 2 * symCount v c ≤ t + 1 := hall c
      by_cases hcond : diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) = 0 ∨
          (2 * diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) ≤ t ∧
            diffZeroCount ht (encodeFamilyCV₁ a₀ a₁ t v) ≤
              symCount u (encodeFamilyCV₁ a₀ a₁ t v ⟨0, by omega⟩))
      · rw [decodeFamilyC_eq_of_zero_branch a₀ ht hcond, hw0]
        by_contra ha₀c
        have hua₀ := symCount_le_ne_card_of_ne u ha₀c
        rw [hw0] at hcond
        omega
      · exact decodeFamilyC_eq_of_majority a₀ ht hcond (by omega)

/-- **Family `C_t` one-shot maximum code size** (`[beemer2023network, Section V.C]`):
for any `t ≥ 2` and finite nonempty alphabet `A`, `M₁(C_t, A_{C_t}; A) = |A|`. -/
theorem maxCodeCard_familyC (A : Type*) [Fintype A] [Nonempty A] {t : ℕ} (ht : 2 ≤ t) :
    (familyC t).maxCodeCard (familyCAdv t) A (twoLevelGraph_isAcyclic _ _) = Fintype.card A := by
  classical
  apply le_antisymm
  · rw [AdversarialNetwork.maxCodeCard_le_iff]
    intro F C _ hC
    have hcut := (familyC t).card_le_pow_forwardCut (familyCAdv t) A (twoLevelGraph_isAcyclic _ _)
      (Finset.mem_singleton_self _) (isForwardCut_source _ _) hC
    rwa [familyC_cut_exponent t, pow_one] at hcut
  · by_cases hA : 2 ≤ Fintype.card A
    · obtain ⟨a₀⟩ := ‹Nonempty A›
      have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a₁, ha₀₁⟩ := exists_ne a₀
      let f : ∀ k : Fin 2,
          (Fin (twoBranch t (t + 1) k) → A) → (Fin (twoBranch t t k) → A) := fun
        | ⟨0, _⟩ => fun u ↦ u
        | ⟨1, _⟩ => fun v ↦ encodeFamilyCV₁ a₀ a₁ t v
      exact twoBranch_maxCodeCard_ge_of_decoder (by omega : 0 < t) f (decodeFamilyC a₀ ht)
        fun _ _ _ herr ↦ decodeFamilyC_encodeFamilyCV₁_eq ha₀₁ ht herr
    · have h1le := (familyC t).one_le_maxCodeCard (familyCAdv t) A (twoLevelGraph_isAcyclic _ _)
      have hpos : 0 < Fintype.card A := Fintype.card_pos
      omega

/-- **Family `C_t` one-shot capacity** (`[beemer2023network, Section V.C]`):
for any `t ≥ 2` and finite alphabet `A` with `|A| ≥ 2`, `C₁(C_t, A_{C_t}) = 1`. -/
theorem oneShotCapacity_familyC (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {t : ℕ} (ht : 2 ≤ t) :
    (familyC t).oneShotCapacity (familyCAdv t) A (twoLevelGraph_isAcyclic _ _) = 1 := by
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  rw [AdversarialNetwork.oneShotCapacity_def, maxCodeCard_familyC A ht, Real.logb_self_eq_one h1q]

end FamilyCBaselines

end Papers.arxiv_2307_08839
