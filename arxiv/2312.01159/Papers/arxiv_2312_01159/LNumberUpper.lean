module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Canakci, Hannah Christenson, Robert
   Fleischman, William Gasarch, Nicole McNabb, and Daniel Smolyak, "On SAT Solvers and Ramsey-type
   Numbers", arXiv:2312.01159 (ramseysat.tex, 2023-12-02), https://arxiv.org/abs/2312.01159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import «Papers».arxiv_2312_01159.«LNumber»

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Upper Bound $R_3(L) \le 2593$ (Theorem 2.3)

This module formalizes Theorem 2.3 from Section 2 of *"On SAT Solvers and Ramsey-type Numbers"*
(`arXiv:2312.01159`, `ramseysat.tex`):

- Formalizes the Graham–Solymosi diagonal and subdiagonal pigeonhole argument
  (`isLRamsey_three_of_pigeonhole`).
- Instantiates the pigeonhole criterion at `n = 2593` (and sharpened ceiling threshold `n = 2557`)
  to prove $R_3(L) \le 2557$ and $R_3(L) \le 2593$ (`lNumber_three_le_2557`,
  `lNumber_three_le_2593`).

## Main declarations

- `Papers.«arxiv-2312.01159».isLRamsey_three_of_pigeonhole`: general Graham–Solymosi diagonal and
  subdiagonal pigeonhole criterion for `IsLRamsey n 3`.
- `Papers.«arxiv-2312.01159».isLRamsey_2557_three`,
  `Papers.«arxiv-2312.01159».isLRamsey_2593_three`: monochromatic $L$ forcing on `[2557] × [2557]`
  and `[2593] × [2593]`.
- `Papers.«arxiv-2312.01159».lNumber_three_le_2557`,
  `Papers.«arxiv-2312.01159».lNumber_three_le_2593`: Theorem 2.3 ($R_3(L) \le 2593$).

## Source correspondence

Formalizes Theorem 2.3 of `ramseysat.tex` (`arXiv:2312.01159`,
lines 109–115):
- `Papers.«arxiv-2312.01159».isLRamsey_2593_three`
- `Papers.«arxiv-2312.01159».lNumber_three_le_2593`
-/

@[expose] public section

namespace Papers.arxiv_2312_01159

private lemma exists_fiber_card_ge_ceil {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) {k : ℕ} (hk : Fintype.card β * k < s.card) :
    ∃ b : β, k + 1 ≤ (s.filter fun x ↦ f x = b).card := by
  classical
  by_contra! hle
  have hsum : s.card = ∑ b : β, (s.filter fun x ↦ f x = b).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro b₁ _ b₂ _ hne
      exact Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hbound : ∑ b : β, (s.filter fun x ↦ f x = b).card ≤ Fintype.card β * k := by
    calc
      ∑ b : β, (s.filter fun x ↦ f x = b).card ≤ ∑ _b : β, k :=
        Finset.sum_le_sum fun b _ ↦ Nat.lt_succ_iff.mp (hle b)
      _ = Fintype.card β * k := by simp
  omega

private lemma exists_icc_fiber_card_ge {α : Type*} (s : Finset α) (f : α → ℕ)
    {a b k : ℕ} (hmaps : ∀ x ∈ s, a ≤ f x ∧ f x ≤ b)
    (hk : (b + 1 - a) * k < s.card) :
    ∃ m : ℕ, a ≤ m ∧ m ≤ b ∧ k + 1 ≤ (s.filter fun x ↦ f x = m).card := by
  classical
  let g : s → Finset.Icc a b := fun x ↦ ⟨f x.1, Finset.mem_Icc.mpr (hmaps x.1 x.2)⟩
  have hgt : Fintype.card (Finset.Icc a b) * k < (Finset.univ : Finset s).card := by
    rw [Finset.card_univ, Fintype.card_coe, Fintype.card_coe, Nat.card_Icc]
    exact hk
  obtain ⟨mSub, hm_card⟩ := exists_fiber_card_ge_ceil (Finset.univ : Finset s) g hgt
  refine ⟨mSub.1, (Finset.mem_Icc.mp mSub.2).1, (Finset.mem_Icc.mp mSub.2).2, ?_⟩
  have hsub : ((Finset.univ : Finset s).filter fun x ↦ g x = mSub).image Subtype.val ⊆
      s.filter fun x ↦ f x = mSub.1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    have hq' := congrArg Subtype.val (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨q.2, hq'⟩
  have hinj : Set.InjOn (Subtype.val : s → α)
      ↑((Finset.univ : Finset s).filter fun x ↦ g x = mSub) :=
    Subtype.val_injective.injOn
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hle
  exact le_trans hm_card hle

private lemma offDiag_lt_card {n : ℕ} (S : Finset (Fin n)) :
    (S.offDiag.filter fun p ↦ p.1.1 < p.2.1).card = S.card.choose 2 := by
  classical
  let P := S.offDiag.filter fun p ↦ p.1.1 < p.2.1
  let P' := S.offDiag.filter fun p ↦ p.2.1 < p.1.1
  have hdisj : Disjoint P P' := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : P ∪ P' = S.offDiag := by
    ext ⟨a, b⟩
    simp only [P, P', Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [h, h]
    · intro h
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact absurd (Fin.ext heq) h.2.2
      · exact Or.inr ⟨h, hgt⟩
  have heq_card : P'.card = P.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p q _ _ hpq ↦ ?_)
      (fun p hp ↦ ⟨(p.2, p.1), ?_, rfl⟩)
    · simp only [P', P, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
    · simp only [P', P, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
  have hsym : P.card * 2 = S.offDiag.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, heq_card, Nat.mul_two]
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  change P.card = S.card.choose 2
  rw [Nat.choose_two_right]
  omega

private lemma exists_finset_fiber_card_ge {α β : Type*} [DecidableEq β]
    (s : Finset α) (T : Finset β) (f : α → β) {k : ℕ}
    (hmaps : ∀ x ∈ s, f x ∈ T) (hk : T.card * k < s.card) :
    ∃ b ∈ T, k + 1 ≤ (s.filter fun x ↦ f x = b).card := by
  classical
  let g : s → T := fun x ↦ ⟨f x.1, hmaps x.1 x.2⟩
  have hgt : Fintype.card T * k < (Finset.univ : Finset s).card := by
    rw [Finset.card_univ, Fintype.card_coe, Fintype.card_coe]
    exact hk
  obtain ⟨bSub, hb_card⟩ := exists_fiber_card_ge_ceil (Finset.univ : Finset s) g hgt
  refine ⟨bSub.1, bSub.2, ?_⟩
  have hsub : ((Finset.univ : Finset s).filter fun x ↦ g x = bSub).image Subtype.val ⊆
      s.filter fun x ↦ f x = bSub.1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    have hq' := congrArg Subtype.val (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨q.2, hq'⟩
  have hinj : Set.InjOn (Subtype.val : s → α)
      ↑((Finset.univ : Finset s).filter fun x ↦ g x = bSub) :=
    Subtype.val_injective.injOn
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hle
  exact le_trans hb_card hle

/-- General Graham–Solymosi diagonal-and-subdiagonal pigeonhole criterion for `IsLRamsey n 3`:
if `r₀` is the ceiling of `n / 3`, `s₁` of `r₀.choose 2 / (n - 1)`, `b₀` of `s₁ / 2`, and
`n - 2 < b₀.choose 2`, then every `3`-coloring of `Fin n × Fin n` has a monochromatic $L$. -/
theorem isLRamsey_three_of_pigeonhole {n r₀ s₁ b₀ : ℕ} (hn : 3 ≤ n)
    (hr₀ : 3 * r₀ < n + 3) (hr₀_ge : n ≤ 3 * r₀)
    (hs₁ : (n - 1) * (s₁ - 1) < r₀.choose 2) (hs₁_pos : 1 ≤ s₁)
    (hb₀ : 2 * (b₀ - 1) < s₁) (hb₀_pos : 1 ≤ b₀)
    (hfinal : n - 2 < b₀.choose 2) : IsLRamsey n 3 := by
  classical
  intro col
  by_contra hno
  -- Step 1: majority color `r` on the main diagonal has ≥ r₀ points.
  have hdiag_gt : 3 * (r₀ - 1) < (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨r, hr_card⟩ :=
    exists_fiber_card_ge_ceil (Finset.univ : Finset (Fin n)) (fun i ↦ col (i, i)) hdiag_gt
  let R : Finset (Fin n) := Finset.univ.filter fun i ↦ col (i, i) = r
  have hR_card : r₀ ≤ R.card := by
    have : r₀ - 1 + 1 ≤ R.card := hr_card
    omega
  have hR_forbid : ∀ i ∈ R, ∀ j ∈ R, i.1 < j.1 → col (i, j) ≠ r := by
    intro i hi j hj hij hcol
    have hiR : col (i, i) = r := (Finset.mem_filter.mp hi).2
    have hjR : col (j, j) = r := (Finset.mem_filter.mp hj).2
    let t := j.1 - i.1
    have ht : 1 ≤ t := by omega
    have hi_t : i.1 + t < n := by have := j.2; omega
    have hj_t : i.1 + t < n := hi_t
    have hpt2 : (⟨i.1, i.2⟩, ⟨i.1 + t, hj_t⟩) = (i, j) :=
      Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [t]; omega))
    have hpt3 : (⟨i.1 + t, hi_t⟩, ⟨i.1 + t, hj_t⟩) = (j, j) :=
      Prod.ext (Fin.ext (by dsimp [t]; omega)) (Fin.ext (by dsimp [t]; omega))
    exact hno ⟨r, i.1, i.1, t, ht, hi_t, hj_t, hiR, hpt2 ▸ hcol, hpt3 ▸ hjR⟩
  -- Step 2: pairs (i, j) in R with i < j, classified by subdiagonal offset j - i ∈ [1, n - 1].
  let P₁ : Finset (Fin n × Fin n) := R.offDiag.filter fun p ↦ p.1.1 < p.2.1
  have hP₁_ge : r₀.choose 2 ≤ P₁.card := by
    rw [offDiag_lt_card]; exact Nat.choose_le_choose 2 hR_card
  obtain ⟨s, hs_ge1, hs_le, hs_card⟩ :=
    exists_icc_fiber_card_ge P₁ (fun p ↦ p.2.1 - p.1.1) (a := 1) (b := n - 1) (k := s₁ - 1)
      (fun p hp ↦ by have hp' := (Finset.mem_filter.mp hp).2; have hp2 := p.2.2; omega)
      (by simp only [Nat.add_sub_cancel]; omega)
  -- Step 3: ≥ s₁ points on subdiagonal s, colored with remaining 2 colors ≠ r.
  let Qs : Finset (Fin n × Fin n) := P₁.filter fun p ↦ p.2.1 - p.1.1 = s
  have hQs_card : s₁ ≤ Qs.card := by
    have : s₁ - 1 + 1 ≤ Qs.card := hs_card
    omega
  let otherColors : Finset (Fin 3) := Finset.univ.erase r
  have hother_card : otherColors.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  obtain ⟨b, hb_mem, hb_card⟩ :=
    exists_finset_fiber_card_ge Qs otherColors col (k := b₀ - 1)
      (fun p hp ↦ by
        have hpP₁ : p ∈ P₁ := (Finset.mem_filter.mp hp).1
        have hpoff := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpP₁).1
        exact Finset.mem_erase.mpr
          ⟨hR_forbid p.1 hpoff.1 p.2 hpoff.2.1 (Finset.mem_filter.mp hpP₁).2, Finset.mem_univ _⟩)
      (by rw [hother_card]; omega)
  have hbr : b ≠ r := (Finset.mem_erase.mp hb_mem).1
  let Bpairs : Finset (Fin n × Fin n) := Qs.filter fun p ↦ col p = b
  have hBpairs_card : b₀ ≤ Bpairs.card := by
    have : b₀ - 1 + 1 ≤ Bpairs.card := hb_card
    omega
  -- Map Bpairs injectively to first coordinates B ⊆ R.
  let B : Finset (Fin n) := Bpairs.image Prod.fst
  have hB_card : B.card = Bpairs.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq hpq
    have hpQ := (Finset.mem_filter.mp hp).1
    have hqQ := (Finset.mem_filter.mp hq).1
    have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpQ).1).2
    have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hqQ).1).2
    have hps := (Finset.mem_filter.mp hpQ).2
    have hqs := (Finset.mem_filter.mp hqQ).2
    exact Prod.ext hpq (Fin.ext (by have hpq1 : p.1.1 = q.1.1 := congrArg Fin.val hpq; omega))
  have hb₀_B : b₀ ≤ B.card := hB_card ▸ hBpairs_card
  have hB_prop : ∀ i ∈ B, ∃ j : Fin n, j.1 = i.1 + s ∧ i ∈ R ∧ j ∈ R ∧ col (i, j) = b := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨⟨i', j⟩, hp, rfl⟩
    have hpQ := (Finset.mem_filter.mp hp).1
    have hpP₁ := (Finset.mem_filter.mp hpQ).1
    have hpoff := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpP₁).1
    have hlt := (Finset.mem_filter.mp hpP₁).2
    have hs_eq := (Finset.mem_filter.mp hpQ).2
    dsimp only at hlt hs_eq ⊢
    exact ⟨j, by omega, hpoff.1, hpoff.2.1, (Finset.mem_filter.mp hp).2⟩
  -- Pick unique 3rd color g ≠ r, b.
  have hne_g : (otherColors.erase b).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hb_mem, hother_card]
    omega
  let g_fin : Fin 3 := hne_g.choose
  have hg_mem : g_fin ∈ otherColors.erase b := hne_g.choose_spec
  have hgr : g_fin ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hg_mem).2).1
  have hgb : g_fin ≠ b := (Finset.mem_erase.mp hg_mem).1
  -- Step 4: pairs (i₁, i₂) in B with i₁ < i₂.
  let P₂ : Finset (Fin n × Fin n) := B.offDiag.filter fun p ↦ p.1.1 < p.2.1
  have hP₂_card : P₂.card = B.card.choose 2 := offDiag_lt_card B
  have hch : b₀.choose 2 ≤ B.card.choose 2 := Nat.choose_le_choose 2 hb₀_B
  have hmaps₃ : ∀ p ∈ P₂, s + 1 ≤ (p.2.1 + s) - p.1.1 ∧ (p.2.1 + s) - p.1.1 ≤ n - 1 := by
    intro p hp
    have hpoff := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
    have hlt := (Finset.mem_filter.mp hp).2
    obtain ⟨j₂, hj₂_eq, _, _, _⟩ := hB_prop p.2 hpoff.2.1
    have hj₂_lt := j₂.2
    omega
  obtain ⟨s', _, _, hs'_card⟩ :=
    exists_icc_fiber_card_ge P₂ (fun p ↦ (p.2.1 + s) - p.1.1) (a := s + 1) (b := n - 1) (k := 1)
      hmaps₃ (by omega)
  let Qs' := P₂.filter fun p ↦ (p.2.1 + s) - p.1.1 = s'
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp hs'_card
  have hlt1 : p₁.1.1 < p₁.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
  have hlt2 : p₂.1.1 < p₂.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
  have hs'1 : p₁.2.1 + s - p₁.1.1 = s' := (Finset.mem_filter.mp hp₁).2
  have hs'2 : p₂.2.1 + s - p₂.1.1 = s' := (Finset.mem_filter.mp hp₂).2
  have hp_fst_ne : p₁.1.1 ≠ p₂.1.1 := fun heq ↦
    hpne (Prod.ext (Fin.ext heq) (Fin.ext (by omega)))
  -- WLOG p₁.1 < p₂.1 (swap if needed).
  suffices hmain : ∀ q₁ q₂ : Fin n × Fin n, q₁ ∈ Qs' → q₂ ∈ Qs' → q₁.1.1 < q₂.1.1 → False by
    rcases lt_or_gt_of_ne hp_fst_ne with h12 | h21
    · exact hmain p₁ p₂ hp₁ hp₂ h12
    · exact hmain p₂ p₁ hp₂ hp₁ h21
  intro q₁ q₂ hq₁ hq₂ hq12
  have hq₁P₂ := (Finset.mem_filter.mp hq₁).1
  have hq₂P₂ := (Finset.mem_filter.mp hq₂).1
  have hq₁off := Finset.mem_offDiag.mp (Finset.mem_filter.mp hq₁P₂).1
  have hq₂off := Finset.mem_offDiag.mp (Finset.mem_filter.mp hq₂P₂).1
  have hq₁lt : q₁.1.1 < q₁.2.1 := (Finset.mem_filter.mp hq₁P₂).2
  have hq₂lt : q₂.1.1 < q₂.2.1 := (Finset.mem_filter.mp hq₂P₂).2
  have hq₁s' : q₁.2.1 + s - q₁.1.1 = s' := (Finset.mem_filter.mp hq₁).2
  have hq₂s' : q₂.2.1 + s - q₂.1.1 = s' := (Finset.mem_filter.mp hq₂).2
  obtain ⟨j₁, hj₁_eq, hq11R, hj1R, hq11_b⟩ := hB_prop q₁.1 hq₁off.1
  obtain ⟨k₁, hk₁_eq, hq12R, hk1R, hq12_b⟩ := hB_prop q₁.2 hq₁off.2.1
  obtain ⟨j₂, hj₂_eq, hq21R, hj2R, hq21_b⟩ := hB_prop q₂.1 hq₂off.1
  obtain ⟨k₂, hk₂_eq, hq22R, hk2R, hq22_b⟩ := hB_prop q₂.2 hq₂off.2.1
  have hcol_g : ∀ (a b' k : Fin n), a ∈ B → b' ∈ B → a.1 < b'.1 →
      k.1 = b'.1 + s → k ∈ R → col (b', k) = b → col (a, k) = g_fin := by
    intro a b' k haB hb'B hab hk_eq hkR hbk
    obtain ⟨ja, hja_eq, haR, _, haj_b⟩ := hB_prop a haB
    have hak_ne_r : col (a, k) ≠ r := hR_forbid a haR k hkR (by omega)
    have hak_ne_b : col (a, k) ≠ b := by
      intro hcolb
      let t := b'.1 - a.1
      have ht : 1 ≤ t := by omega
      have ha_t : a.1 + t < n := by have := b'.2; omega
      have hk_t : ja.1 + t < n := by have := k.2; omega
      have hp2 : (⟨a.1, a.2⟩, ⟨ja.1 + t, hk_t⟩) = (a, k) :=
        Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [t]; omega))
      have hp3 : (⟨a.1 + t, ha_t⟩, ⟨ja.1 + t, hk_t⟩) = (b', k) :=
        Prod.ext (Fin.ext (by dsimp [t]; omega)) (Fin.ext (by dsimp [t]; omega))
      exact hno ⟨b, a.1, ja.1, t, ht, ha_t, hk_t, haj_b, hp2 ▸ hcolb, hp3 ▸ hbk⟩
    have hfin3 : (col (a, k)).1 < 3 := (col (a, k)).2
    have hr3 : r.1 < 3 := r.2; have hb3 : b.1 < 3 := b.2; have hg3 : g_fin.1 < 3 := g_fin.2
    have hne1 : r.1 ≠ b.1 := fun h ↦ hbr (Fin.ext h.symm)
    have hne2 : g_fin.1 ≠ r.1 := fun h ↦ hgr (Fin.ext h)
    have hne3 : g_fin.1 ≠ b.1 := fun h ↦ hgb (Fin.ext h)
    have hc1 : (col (a, k)).1 ≠ r.1 := fun h ↦ hak_ne_r (Fin.ext h)
    have hc2 : (col (a, k)).1 ≠ b.1 := fun h ↦ hak_ne_b (Fin.ext h)
    ext; omega
  have hq1_g : col (q₁.1, k₁) = g_fin :=
    hcol_g q₁.1 q₁.2 k₁ hq₁off.1 hq₁off.2.1 hq₁lt hk₁_eq hk1R hq12_b
  have hq2_g : col (q₂.1, k₂) = g_fin :=
    hcol_g q₂.1 q₂.2 k₂ hq₂off.1 hq₂off.2.1 hq₂lt hk₂_eq hk2R hq22_b
  have hne_r : col (q₁.1, k₂) ≠ r := hR_forbid q₁.1 hq11R k₂ hk2R (by omega)
  have hne_b : col (q₁.1, k₂) ≠ b := by
    intro hcolb
    let t := q₂.2.1 - q₁.1.1
    have ht : 1 ≤ t := by omega
    have hq_t : q₁.1.1 + t < n := by have := q₂.2.2; omega
    have hk_t : j₁.1 + t < n := by have := k₂.2; omega
    have hp2 : (⟨q₁.1.1, q₁.1.2⟩, ⟨j₁.1 + t, hk_t⟩) = (q₁.1, k₂) :=
      Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [t]; omega))
    have hp3 : (⟨q₁.1.1 + t, hq_t⟩, ⟨j₁.1 + t, hk_t⟩) = (q₂.2, k₂) :=
      Prod.ext (Fin.ext (by dsimp [t]; omega)) (Fin.ext (by dsimp [t]; omega))
    exact hno ⟨b, q₁.1.1, j₁.1, t, ht, hq_t, hk_t, hq11_b, hp2 ▸ hcolb, hp3 ▸ hq22_b⟩
  have hne_g : col (q₁.1, k₂) ≠ g_fin := by
    intro hcolg
    let t := q₂.1.1 - q₁.1.1
    have ht : 1 ≤ t := by omega
    have hq_t : q₁.1.1 + t < n := by have := q₂.1.2; omega
    have hk_t : k₁.1 + t < n := by have := k₂.2; omega
    have hp2 : (⟨q₁.1.1, q₁.1.2⟩, ⟨k₁.1 + t, hk_t⟩) = (q₁.1, k₂) :=
      Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [t]; omega))
    have hp3 : (⟨q₁.1.1 + t, hq_t⟩, ⟨k₁.1 + t, hk_t⟩) = (q₂.1, k₂) :=
      Prod.ext (Fin.ext (by dsimp [t]; omega)) (Fin.ext (by dsimp [t]; omega))
    exact hno ⟨g_fin, q₁.1.1, k₁.1, t, ht, hq_t, hk_t, hq1_g, hp2 ▸ hcolg, hp3 ▸ hq2_g⟩
  have hfin3 : (col (q₁.1, k₂)).1 < 3 := (col (q₁.1, k₂)).2
  have hr3 : r.1 < 3 := r.2; have hb3 : b.1 < 3 := b.2; have hg3 : g_fin.1 < 3 := g_fin.2
  have hne1 : r.1 ≠ b.1 := fun h ↦ hbr (Fin.ext h.symm)
  have hne2 : g_fin.1 ≠ r.1 := fun h ↦ hgr (Fin.ext h)
  have hne3 : g_fin.1 ≠ b.1 := fun h ↦ hgb (Fin.ext h)
  have hc1 : (col (q₁.1, k₂)).1 ≠ r.1 := fun h ↦ hne_r (Fin.ext h)
  have hc2 : (col (q₁.1, k₂)).1 ≠ b.1 := fun h ↦ hne_b (Fin.ext h)
  have hc3 : (col (q₁.1, k₂)).1 ≠ g_fin.1 := fun h ↦ hne_g (Fin.ext h)
  omega

/-- Every `3`-coloring of `[2557] × [2557]` contains a monochromatic $L$ (sharpened ceiling bound
from the proof of Theorem 2.3). -/
theorem isLRamsey_2557_three : IsLRamsey 2557 3 :=
  isLRamsey_three_of_pigeonhole (n := 2557) (r₀ := 853) (s₁ := 143) (b₀ := 72)
    (by omega) (by omega) (by omega)
    (by rw [Nat.choose_two_right]; omega) (by omega)
    (by omega) (by omega)
    (by rw [Nat.choose_two_right]; omega)

/-- Every `3`-coloring of `[2593] × [2593]` contains a monochromatic $L$. -/
theorem isLRamsey_2593_three : IsLRamsey 2593 3 :=
  isLRamsey_three_of_pigeonhole (n := 2593) (r₀ := 865) (s₁ := 145) (b₀ := 73)
    (by omega) (by omega) (by omega)
    (by rw [Nat.choose_two_right]; omega) (by omega)
    (by omega) (by omega)
    (by rw [Nat.choose_two_right]; omega)

/-- Sharpened upper bound $R_3(L) \le 2557$. -/
theorem lNumber_three_le_2557 : lNumber 3 ≤ 2557 :=
  (lNumber_le_iff (by omega)).mpr isLRamsey_2557_three

/-- **Theorem 2.3**: Upper bound $R_3(L) \le 2593$. -/
theorem lNumber_three_le_2593 : lNumber 3 ≤ 2593 :=
  (lNumber_le_iff (by omega)).mpr isLRamsey_2593_three

end Papers.arxiv_2312_01159

end
