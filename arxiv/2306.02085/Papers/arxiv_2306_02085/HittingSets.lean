module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Conner, Mateusz Michalek, Michael
   Schindler, Balazs Szendroi, "Polynomial systems admitting a simultaneous solution",
   arXiv:2306.02085, https://arxiv.org/abs/2306.02085, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.12.015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02085.MinorWalks

/-!
# Minimal Hitting Sets of Reduced Minor Walks

This module formalizes the minimal hitting sets $S_{s,t}$ of reduced minor walks and their
exact classification from Proposition 12 (`\label{prop:V(ltG)}`) of Conner, Michałek, Schindler,
and Szendrői (`arXiv:2306.02085`).

## Main declarations

- `Papers.arxiv_2306_02085.hittingSet`, `Papers.arxiv_2306_02085.mem_hittingSet`,
  `Papers.arxiv_2306_02085.card_hittingSet`, `Papers.arxiv_2306_02085.hittingSet_injective`,
  `Papers.arxiv_2306_02085.card_image_hittingSet`: the $nd$ distinct sets
  $S_{s,t} = \{a_{i, t-1} : i < s\} \cup \{a_{i, t} : s < i\}$ of cardinality $n - 1$.
- `Papers.arxiv_2306_02085.hittingSet_inter_range_nonempty`,
  `Papers.arxiv_2306_02085.exists_isReducedMinorWalk_disjoint_erase_hittingSet`: every minor
  walk meets $S_{s,t}$, and $S_{s,t}$ is inclusion-minimal with respect to reduced minor walks.
- `Papers.arxiv_2306_02085.eq_hittingSet_of_minimal_hitting`,
  `Papers.arxiv_2306_02085.exists_hittingSet_subset_of_forall_inter_nonempty`: every
  inclusion-minimal hitting set of reduced minor walks equals $S_{s,t}$ for some $(s, t)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.02085v3`, Section 3,
lines 333–364):
- Proposition 12 (`\label{prop:V(ltG)}`): `hittingSet`, `card_hittingSet`, `hittingSet_injective`,
  `card_image_hittingSet`, `hittingSet_inter_range_nonempty`,
  `exists_isReducedMinorWalk_disjoint_erase_hittingSet`, `eq_hittingSet_of_minimal_hitting`,
  `exists_hittingSet_subset_of_forall_inter_nonempty`.
-/

@[expose] public section

namespace Papers.arxiv_2306_02085

/-! ### Minimal hitting sets of reduced minor walks (`Proposition 12`, `\label{prop:V(ltG)}`) -/

section HittingSet

/-- The canonical minimal hitting set `S_{s,t} = { (i, t) | i < s } ∪ { (i, t + 1) | s < i }` of
size `n - 1` associated with `(s, t) : Fin n × Fin d`. -/
def hittingSet (n d : ℕ) (s : Fin n) (t : Fin d) : Finset (Fin n × Fin (d + 1)) :=
  Finset.univ.filter fun p : Fin n × Fin (d + 1) ↦
    (p.2 = t.castSucc ∧ p.1 < s) ∨ (p.2 = t.succ ∧ s < p.1)

@[simp]
theorem mem_hittingSet {n d : ℕ} {s : Fin n} {t : Fin d} {p : Fin n × Fin (d + 1)} :
    p ∈ hittingSet n d s t ↔ (p.2 = t.castSucc ∧ p.1 < s) ∨ (p.2 = t.succ ∧ s < p.1) := by
  simp [hittingSet]

/-- For `1 ≤ n`, each canonical hitting set `hittingSet n d s t` has cardinality `n - 1`. -/
theorem card_hittingSet {n d : ℕ} (_hn : 1 ≤ n) (s : Fin n) (t : Fin d) :
    (hittingSet n d s t).card = n - 1 := by
  let f : Fin n → Fin n × Fin (d + 1) :=
    fun i ↦ if i < s then (i, t.castSucc) else (i, t.succ)
  have himg : (Finset.univ.erase s).image f = hittingSet n d s t := by
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, mem_hittingSet, f]
    constructor
    · rintro ⟨i', hne, hpair⟩
      split_ifs at hpair with hlt
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, hlt⟩
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact Or.inr ⟨rfl, lt_of_le_of_ne (not_lt.1 hlt) hne.symm⟩
    · rintro (⟨rfl, hlt⟩ | ⟨rfl, hgt⟩)
      · exact ⟨i, hlt.ne, by simp [hlt]⟩
      · exact ⟨i, hgt.ne', by simp [not_lt.2 hgt.le]⟩
  rw [← himg, Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ s),
    Finset.card_univ, Fintype.card_fin]
  intro i₁ _ i₂ _ hfeq
  have h1 : (f i₁).1 = i₁ := by dsimp [f]; split_ifs <;> rfl
  have h2 : (f i₂).1 = i₂ := by dsimp [f]; split_ifs <;> rfl
  rw [← h1, ← h2, hfeq]

/-- For `2 ≤ n`, the `n * d` canonical hitting sets `hittingSet n d s t` are pairwise distinct
(`Proposition 12`). -/
theorem hittingSet_injective {n d : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun p : Fin n × Fin d ↦ hittingSet n d p.1 p.2) := by
  rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ heq
  dsimp only at heq
  have hs : s₁ = s₂ := by
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have hmem : (s₁, t₂.castSucc) ∈ hittingSet n d s₂ t₂ :=
        mem_hittingSet.2 (Or.inl ⟨rfl, hlt⟩)
      rw [← heq, mem_hittingSet] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (lt_irrefl s₁)
    · rfl
    · have hmem : (s₁, t₂.succ) ∈ hittingSet n d s₂ t₂ :=
        mem_hittingSet.2 (Or.inr ⟨rfl, hgt⟩)
      rw [← heq, mem_hittingSet] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (lt_irrefl s₁)
  subst hs
  have ht : t₁ = t₂ := by
    let i : Fin n := if s₁.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi_ne : i ≠ s₁ := by
      dsimp only [i]
      split_ifs with h0 <;> intro h <;> have hval := congrArg Fin.val h <;>
        dsimp only at hval <;> omega
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have hmem : (i, t₁.castSucc) ∈ hittingSet n d s₁ t₁ :=
        mem_hittingSet.2 (Or.inl ⟨rfl, hlt⟩)
      rw [heq, mem_hittingSet] at hmem
      rcases hmem with ⟨hcol, _⟩ | ⟨_, hgt'⟩
      · exact Fin.castSucc_inj.mp hcol
      · exact absurd hgt' (lt_asymm hlt)
    · have hmem : (i, t₁.succ) ∈ hittingSet n d s₁ t₁ :=
        mem_hittingSet.2 (Or.inr ⟨rfl, hgt⟩)
      rw [heq, mem_hittingSet] at hmem
      rcases hmem with ⟨_, hlt'⟩ | ⟨hcol, _⟩
      · exact absurd hlt' (lt_asymm hgt)
      · exact Fin.succ_inj.mp hcol
  exact Prod.ext rfl ht

/-- For `2 ≤ n`, there are exactly `n * d` distinct canonical minimal hitting sets
(`Proposition 12`, `\label{prop:V(ltG)}`). -/
theorem card_image_hittingSet {n d : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.image (fun p : Fin n × Fin d ↦ hittingSet n d p.1 p.2)).card = n * d := by
  rw [Finset.card_image_of_injective _ (hittingSet_injective hn), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Every minor walk visits at least one vertex in `hittingSet n d s t`. -/
theorem hittingSet_inter_range_nonempty {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d len w) (s : Fin n) (t : Fin d) :
    ∃ r : Fin len, w r ∈ hittingSet n d s t := by
  have hex_cross : ∃ r : Fin len, ∃ hr : r.1 + 1 < len,
      (w r).2.1 ≤ t.1 ∧ t.1 + 1 ≤ (w ⟨r.1 + 1, hr⟩).2.1 := by
    by_contra! hno
    have hle_all : ∀ m : ℕ, ∀ hm : m < len, (w ⟨m, hm⟩).2.1 ≤ t.1 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 := hw.2.2.1 hm
        omega
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        have h1 := hno ⟨m, by omega⟩ hm ihm
        dsimp only at h1
        omega
    have hlast := hw.2.2.2 hw.1
    have hle_last := hle_all (len - 1) (Nat.sub_lt hw.1 Nat.one_pos)
    have ht := t.2
    omega
  obtain ⟨r, hr, hle1, hge2⟩ := hex_cross
  have hstep := hw.2.1 r hr
  have hv1 : (w r).2 = t.castSucc := Fin.ext (by dsimp; omega)
  have hv2 : (w ⟨r.1 + 1, hr⟩).2 = t.succ := Fin.ext (by dsimp; omega)
  have hu : (w r).1.1 < (w ⟨r.1 + 1, hr⟩).1.1 := by omega
  by_cases hlt : (w r).1 < s
  · exact ⟨r, mem_hittingSet.2 (Or.inl ⟨hv1, hlt⟩)⟩
  · exact ⟨⟨r.1 + 1, hr⟩, mem_hittingSet.2 (Or.inr ⟨hv2, by
      change s.1 < (w ⟨r.1 + 1, hr⟩).1.1
      have : s.1 ≤ (w r).1.1 := not_lt.1 hlt
      omega⟩)⟩

/-- Each `hittingSet n d s t` is inclusion-minimal among sets intersecting every reduced minor
walk: deleting any element `p ∈ hittingSet n d s t` leaves a set disjoint from some reduced minor
walk (`Proposition 12`). -/
theorem exists_isReducedMinorWalk_disjoint_erase_hittingSet {n d : ℕ} (hd : 1 ≤ d)
    (s : Fin n) (t : Fin d) {p : Fin n × Fin (d + 1)} (hp : p ∈ hittingSet n d s t) :
    ∃ (len : ℕ) (w : Fin len → Fin n × Fin (d + 1)),
      IsReducedMinorWalk n d len w ∧ ∀ r : Fin len, w r ∉ (hittingSet n d s t).erase p := by
  rcases mem_hittingSet.1 hp with ⟨hp2, hp1⟩ | ⟨hp2, hp1⟩
  · refine ⟨2 * d, altReducedWalk hd hp1, isReducedMinorWalk_altReducedWalk hd hp1, fun r hr ↦ ?_⟩
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hr
    have hfst : (altReducedWalk hd hp1 r).1 = p.1 ∨ (altReducedWalk hd hp1 r).1 = s := by
      simp only [altReducedWalk_apply]; split_ifs <;> simp
    rcases mem_hittingSet.1 hmem with ⟨hv, hu⟩ | ⟨hv, hu⟩
    · rcases hfst with h1 | h2
      · exact hne (Prod.ext h1 (hv.trans hp2.symm))
      · rw [h2] at hu; exact lt_irrefl s hu
    · rcases hfst with h1 | h2
      · rw [h1] at hu; exact lt_asymm hp1 hu
      · rw [h2] at hu; exact lt_irrefl s hu
  · refine ⟨2 * d, altReducedWalk hd hp1, isReducedMinorWalk_altReducedWalk hd hp1, fun r hr ↦ ?_⟩
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hr
    have hfst : (altReducedWalk hd hp1 r).1 = s ∨ (altReducedWalk hd hp1 r).1 = p.1 := by
      simp only [altReducedWalk_apply]; split_ifs <;> simp
    rcases mem_hittingSet.1 hmem with ⟨hv, hu⟩ | ⟨hv, hu⟩
    · rcases hfst with h1 | h2
      · rw [h1] at hu; exact lt_irrefl s hu
      · rw [h2] at hu; exact lt_asymm hp1 hu
    · rcases hfst with h1 | h2
      · rw [h1] at hu; exact lt_irrefl s hu
      · exact hne (Prod.ext h2 (hv.trans hp2.symm))

private lemma hittingSet_splice_contradiction {n d len₁ len₂ : ℕ}
    {S : Finset (Fin n × Fin (d + 1))}
    (hS_hit : ∀ len w, IsMinorWalk n d len w → ∃ r : Fin len, w r ∈ S)
    {w₁ : Fin len₁ → Fin n × Fin (d + 1)} (hw₁ : IsMinorWalk n d len₁ w₁)
    {w₂ : Fin len₂ → Fin n × Fin (d + 1)} (hw₂ : IsMinorWalk n d len₂ w₂)
    {p₁ p₂ : Fin n × Fin (d + 1)}
    (hw₁_only : ∀ r : Fin len₁, w₁ r ∈ S → w₁ r = p₁)
    (hw₂_only : ∀ r : Fin len₂, w₂ r ∈ S → w₂ r = p₂)
    (hcond : p₁.2.1 + 2 ≤ p₂.2.1 ∨ (p₁.2.1 + 1 = p₂.2.1 ∧ p₂.1.1 ≤ p₁.1.1)) :
    False := by
  have hex₁ : ∃ r : Fin len₁, w₁ r = p₁ := by
    obtain ⟨r, hr⟩ := hS_hit len₁ w₁ hw₁
    exact ⟨r, hw₁_only r hr⟩
  have hex₂ : ∃ r : Fin len₂, w₂ r = p₂ := by
    obtain ⟨r, hr⟩ := hS_hit len₂ w₂ hw₂
    exact ⟨r, hw₂_only r hr⟩
  let S₂ := Finset.univ.filter fun r : Fin len₂ ↦ w₂ r = p₂
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨r, hr⟩ := hex₂
    exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩⟩
  let r₂ : Fin len₂ := S₂.min' hS₂_ne
  have hr₂_eq : w₂ r₂ = p₂ := (Finset.mem_filter.1 (S₂.min'_mem hS₂_ne)).2
  have hr₂_first : ∀ a : Fin len₂, a < r₂ → w₂ a ∉ S := by
    intro a ha haS
    have ha_eq : w₂ a = p₂ := hw₂_only a haS
    have ha_mem : a ∈ S₂ := Finset.mem_filter.2 ⟨Finset.mem_univ a, ha_eq⟩
    exact not_lt_of_ge (S₂.min'_le a ha_mem) ha
  let S₁ := Finset.univ.filter fun r : Fin len₁ ↦ w₁ r = p₁
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨r, hr⟩ := hex₁
    exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩⟩
  let r₁ : Fin len₁ := S₁.max' hS₁_ne
  have hr₁_eq : w₁ r₁ = p₁ := (Finset.mem_filter.1 (S₁.max'_mem hS₁_ne)).2
  have hr₁_last : ∀ b : Fin len₁, r₁ < b → w₁ b ∉ S := by
    intro b hb hbS
    have hb_eq : w₁ b = p₁ := hw₁_only b hbS
    have hb_mem : b ∈ S₁ := Finset.mem_filter.2 ⟨Finset.mem_univ b, hb_eq⟩
    exact not_lt_of_ge (S₁.le_max' b hb_mem) hb
  have hr₂_pos : 0 < r₂.1 := by
    by_contra! h0
    have hr₂_0 : r₂ = ⟨0, hw₂.1⟩ := Fin.ext (by dsimp only; omega)
    have hv0 := hw₂.2.2.1 hw₂.1
    rw [← hr₂_0, hr₂_eq] at hv0
    omega
  have hr₁_lt : r₁.1 + 1 < len₁ := by
    by_contra! hge
    have hr₁_last' : r₁ = ⟨len₁ - 1, Nat.sub_lt hw₁.1 Nat.one_pos⟩ :=
      Fin.ext (by have := r₁.2; dsimp only; omega)
    have hlast := hw₁.2.2.2 hw₁.1
    rw [← hr₁_last', hr₁_eq] at hlast
    have hp₂_d : p₂.2.1 ≤ d := Nat.lt_succ_iff.1 p₂.2.2
    omega
  let len' := r₂.1 + (len₁ - 1 - r₁.1)
  have hlen'_pos : 0 < len' := by dsimp [len']; omega
  let w' : Fin len' → Fin n × Fin (d + 1) := fun k ↦
    if hk : k.1 < r₂.1 then w₂ ⟨k.1, by have := r₂.2; omega⟩
    else w₁ ⟨r₁.1 + 1 + (k.1 - r₂.1), by dsimp [len'] at *; omega⟩
  have hw'_walk : IsMinorWalk n d len' w' := by
    refine ⟨hlen'_pos, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hk1 : k.1 + 1 < r₂.1
      · simp only [w', dite_eq_left (show k.1 < r₂.1 by omega), dite_eq_left hk1]
        exact hw₂.2.1 ⟨k.1, by have := r₂.2; omega⟩ (by have := r₂.2; dsimp only; omega)
      · by_cases hk2 : k.1 + 1 = r₂.1
        · simp only [w', dite_eq_left (show k.1 < r₂.1 by omega), dite_eq_right hk1]
          have hidx1 : (⟨r₁.1 + 1 + (k.1 + 1 - r₂.1), by dsimp [len'] at *; omega⟩ : Fin len₁) =
              ⟨r₁.1 + 1, hr₁_lt⟩ := by ext; dsimp only; omega
          rw [hidx1]
          have hstep2 := hw₂.2.1 ⟨k.1, by have := r₂.2; omega⟩
            (by have := r₂.2; dsimp only; omega)
          have hidx2 : (⟨k.1 + 1, by have := r₂.2; omega⟩ : Fin len₂) = r₂ := Fin.ext hk2
          rw [hidx2, hr₂_eq] at hstep2
          have hstep1 := hw₁.2.1 r₁ hr₁_lt
          rw [hr₁_eq] at hstep1
          rcases hcond with hfar | ⟨hv_adj, hu_le⟩
          · left
            rcases hstep2 with h2 | ⟨h2, _⟩ <;> rcases hstep1 with h1 | ⟨h1, _⟩ <;> omega
          · rcases hstep2 with h2 | ⟨h2, hu2⟩
            · left
              rcases hstep1 with h1 | ⟨h1, _⟩ <;> omega
            · rcases hstep1 with h1 | ⟨h1, hu1⟩
              · left; omega
              · right; exact ⟨by omega, by omega⟩
        · simp only [w', dite_eq_right (show ¬ k.1 < r₂.1 by omega), dite_eq_right hk1]
          have hidx : (⟨r₁.1 + 1 + (k.1 - r₂.1) + 1, by dsimp [len'] at *; omega⟩ : Fin len₁) =
              ⟨r₁.1 + 1 + (k.1 + 1 - r₂.1), by dsimp [len'] at *; omega⟩ := by
            ext; dsimp only; omega
          have hst := hw₁.2.1 ⟨r₁.1 + 1 + (k.1 - r₂.1), by dsimp [len'] at *; omega⟩
            (by dsimp [len'] at *; omega)
          rwa [hidx] at hst
    · intro _
      simp only [w', dite_eq_left hr₂_pos]
      exact hw₂.2.2.1 hw₂.1
    · intro _
      simp only [w', dite_eq_right (show ¬ len' - 1 < r₂.1 by dsimp [len']; omega)]
      have hidx : (⟨r₁.1 + 1 + (len' - 1 - r₂.1), by dsimp [len'] at *; omega⟩ : Fin len₁) =
          ⟨len₁ - 1, Nat.sub_lt hw₁.1 Nat.one_pos⟩ := by ext; dsimp only [len']; omega
      rw [hidx]
      exact hw₁.2.2.2 hw₁.1
  obtain ⟨k, hk⟩ := hS_hit len' w' hw'_walk
  by_cases hkr : k.1 < r₂.1
  · simp only [w', dite_eq_left hkr] at hk
    exact hr₂_first ⟨k.1, by have := r₂.2; omega⟩ hkr hk
  · simp only [w', dite_eq_right hkr] at hk
    exact hr₁_last ⟨r₁.1 + 1 + (k.1 - r₂.1), by dsimp [len'] at *; omega⟩
      (show r₁.1 < r₁.1 + 1 + (k.1 - r₂.1) by omega) hk

private def pivotAvoidWalk {n d : ℕ} (_hd : 1 ≤ d) {t : Fin d} (_ht1 : 1 ≤ t.1)
    {i₀ : Fin n} (_hi0 : 0 < i₀.1) (_hi1 : i₀.1 < n - 1) :
    Fin (2 * d) → Fin n × Fin (d + 1) :=
  fun k ↦
    let u : Fin n :=
      if k.1 < 2 * t.1 then
        if k.1 % 2 = 0 then ⟨0, by omega⟩ else i₀
      else
        if k.1 % 2 = 0 then i₀ else ⟨n - 1, by omega⟩
    (u, ⟨(k.1 + 1) / 2, by omega⟩)

private lemma isMinorWalk_pivotAvoidWalk {n d : ℕ} (hd : 1 ≤ d) {t : Fin d} (ht1 : 1 ≤ t.1)
    {i₀ : Fin n} (hi0 : 0 < i₀.1) (hi1 : i₀.1 < n - 1) :
    IsMinorWalk n d (2 * d) (pivotAvoidWalk hd ht1 hi0 hi1) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hev : k.1 % 2 = 0
    · right
      have hodd : (k.1 + 1) % 2 ≠ 0 := by omega
      by_cases hlt : k.1 < 2 * t.1
      · have hlt1 : k.1 + 1 < 2 * t.1 := by omega
        simp only [pivotAvoidWalk, hev, hodd, hlt, hlt1, ↓reduceIte]
        exact ⟨by omega, hi0⟩
      · have hlt1 : ¬ (k.1 + 1 < 2 * t.1) := by omega
        simp only [pivotAvoidWalk, hev, hodd, hlt, hlt1, ↓reduceIte]
        exact ⟨by omega, hi1⟩
    · left
      simp only [pivotAvoidWalk]
      omega
  · intro _; simp [pivotAvoidWalk]
  · intro _; simp only [pivotAvoidWalk]; omega

private def avoidUmaxWalk {n d : ℕ} (_hd : 1 ≤ d) {t : Fin d} (_ht1 : 1 ≤ t.1)
    {i umax s : Fin n} (_hi : i < umax) (_hs : umax < s) :
    Fin (2 * d) → Fin n × Fin (d + 1) :=
  fun k ↦
    let u : Fin n :=
      if k.1 < 2 * t.1 then
        if k.1 % 2 = 0 then ⟨0, by omega⟩ else s
      else if k.1 = 2 * t.1 then i
      else if k.1 % 2 = 0 then i else umax
    (u, ⟨(k.1 + 1) / 2, by omega⟩)

private lemma isMinorWalk_avoidUmaxWalk {n d : ℕ} (hd : 1 ≤ d) {t : Fin d} (ht1 : 1 ≤ t.1)
    {i umax s : Fin n} (hi : i < umax) (hs : umax < s) :
    IsMinorWalk n d (2 * d) (avoidUmaxWalk hd ht1 hi hs) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hev : k.1 % 2 = 0
    · right
      have hodd : (k.1 + 1) % 2 ≠ 0 := by omega
      by_cases hlt : k.1 < 2 * t.1
      · have hlt1 : k.1 + 1 < 2 * t.1 := by omega
        simp only [avoidUmaxWalk, hev, hodd, hlt, hlt1, ↓reduceIte]
        have hi_lt_s : 0 < s.1 := by
          have h1 : i.1 < umax.1 := hi
          have h2 : umax.1 < s.1 := hs
          omega
        exact ⟨by omega, hi_lt_s⟩
      · have h1 : (avoidUmaxWalk hd ht1 hi hs k).1 = i := by
          by_cases heq : k.1 = 2 * t.1 <;> simp [avoidUmaxWalk, hev, hlt, heq]
        have h2 : (avoidUmaxWalk hd ht1 hi hs ⟨k.1 + 1, hk⟩).1 = umax := by
          have hlt1 : ¬ (k.1 + 1 < 2 * t.1) := by omega
          have hne1 : k.1 + 1 ≠ 2 * t.1 := by omega
          simp [avoidUmaxWalk, hodd, hlt1, hne1]
        rw [h1, h2]
        refine ⟨?_, hi⟩
        simp only [avoidUmaxWalk]
        omega
    · left
      simp only [avoidUmaxWalk]
      omega
  · intro _; simp [avoidUmaxWalk]
  · intro _; simp only [avoidUmaxWalk]; omega

private def avoidSuccWalk {n d : ℕ} (_hd : 1 ≤ d) {t : Fin d} (_ht1 : t.1 + 1 < d)
    {umax s i : Fin n} (_hs : umax < s) (_hi : s < i) :
    Fin (2 * d) → Fin n × Fin (d + 1) :=
  fun k ↦
    let u : Fin n :=
      if k.1 ≤ 2 * t.1 + 1 then
        if k.1 % 2 = 0 then s else i
      else if k.1 = 2 * t.1 + 2 then umax
      else if k.1 % 2 = 0 then umax else s
    (u, ⟨(k.1 + 1) / 2, by omega⟩)

private lemma isMinorWalk_avoidSuccWalk {n d : ℕ} (hd : 1 ≤ d) {t : Fin d} (ht1 : t.1 + 1 < d)
    {umax s i : Fin n} (hs : umax < s) (hi : s < i) :
    IsMinorWalk n d (2 * d) (avoidSuccWalk hd ht1 hs hi) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hev : k.1 % 2 = 0
    · right
      have hodd : (k.1 + 1) % 2 ≠ 0 := by omega
      by_cases hle : k.1 ≤ 2 * t.1 + 1
      · have hle1 : k.1 + 1 ≤ 2 * t.1 + 1 := by omega
        simp only [avoidSuccWalk, hev, hodd, hle, hle1, ↓reduceIte]
        exact ⟨by omega, hi⟩
      · have h1 : (avoidSuccWalk hd ht1 hs hi k).1 = umax := by
          by_cases heq : k.1 = 2 * t.1 + 2 <;> simp [avoidSuccWalk, hev, hle, heq]
        have h2 : (avoidSuccWalk hd ht1 hs hi ⟨k.1 + 1, hk⟩).1 = s := by
          have hle1 : ¬ (k.1 + 1 ≤ 2 * t.1 + 1) := by omega
          have hne1 : k.1 + 1 ≠ 2 * t.1 + 2 := by omega
          simp only [avoidSuccWalk, hodd, hle1, hne1, ↓reduceIte]
        rw [h1, h2]
        refine ⟨?_, hs⟩
        simp only [avoidSuccWalk]
        omega
    · left
      simp only [avoidSuccWalk]
      omega
  · intro _; simp [avoidSuccWalk]
  · intro _; simp only [avoidSuccWalk]; omega

/-- **Characterization of minimal hitting sets (`Proposition 12`, `\label{prop:V(ltG)}`).** For
`1 ≤ n` and `1 ≤ d`, every inclusion-minimal subset of variables intersecting every reduced minor
walk is equal to `hittingSet n d s t` for some `(s, t) : Fin n × Fin d`. -/
theorem eq_hittingSet_of_minimal_hitting {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {S : Finset (Fin n × Fin (d + 1))}
    (hS_hit : ∀ len w, IsReducedMinorWalk n d len w → ∃ r : Fin len, w r ∈ S)
    (hS_min : ∀ p ∈ S, ¬ ∀ len w, IsReducedMinorWalk n d len w →
      ∃ r : Fin len, w r ∈ S.erase p) :
    ∃ (s : Fin n) (t : Fin d), S = hittingSet n d s t := by
  have hS_all : ∀ len w, IsMinorWalk n d len w → ∃ r : Fin len, w r ∈ S := by
    intro len w hw
    obtain ⟨len', w', hw', hsub⟩ := hw.exists_reduced_subwalk
    obtain ⟨r', hr'⟩ := hS_hit len' w' hw'
    obtain ⟨r, hr⟩ := hsub ⟨r', rfl⟩
    exact ⟨r, hr ▸ hr'⟩
  have hmin_eq : ∀ {s : Fin n} {t : Fin d}, hittingSet n d s t ⊆ S → S = hittingSet n d s t := by
    intro s t hsub
    refine Finset.Subset.antisymm (fun p hp ↦ ?_) hsub
    by_contra hp_not
    refine hS_min p hp fun len w hw ↦ ?_
    obtain ⟨r, hr⟩ := hittingSet_inter_range_nonempty hw.1 s t
    refine ⟨r, Finset.mem_erase.2 ⟨fun heq ↦ hp_not (heq ▸ hr), hsub hr⟩⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨⟨0, Nat.one_pos⟩, ⟨0, hd⟩, ?_⟩
    have hS_empty : S = ∅ := by
      by_contra! hne
      obtain ⟨p, hp⟩ := hne
      refine hS_min p hp fun len w hw ↦ ?_
      have h0 := hw.1.2.2.1 hw.1.1
      have hlast := hw.1.2.2.2 hw.1.1
      have hnot_all : ¬ ∀ m : ℕ, ∀ hm : m < len, (w ⟨m, hm⟩).2.1 = 0 := by
        intro hall
        have := hall (len - 1) (Nat.sub_lt hw.1.1 Nat.one_pos)
        omega
      push Not at hnot_all
      obtain ⟨m, hm, hm_ne⟩ := hnot_all
      have hm_pos : 0 < m := by
        by_contra! hm0
        have hm0' : m = 0 := by omega
        subst hm0'; exact hm_ne h0
      have hleast : ∃ k : ℕ, ∃ hk : k + 1 < len,
          (w ⟨k, by omega⟩).2.1 = 0 ∧ (w ⟨k + 1, hk⟩).2.1 ≠ 0 := by
        by_contra! hnone
        have hzero : ∀ k : ℕ, ∀ hk : k < len, (w ⟨k, hk⟩).2.1 = 0 := by
          intro k
          induction k with
          | zero => intro hk; exact hw.1.2.2.1 hk
          | succ k ih => intro hk; exact hnone k hk (ih (by omega))
        exact hm_ne (hzero m hm)
      obtain ⟨k, hk, hk0, hk1⟩ := hleast
      rcases hw.1.2.1 ⟨k, by omega⟩ hk with hle | ⟨_, hu⟩
      · have hle' : (w ⟨k + 1, hk⟩).2.1 ≤ (w ⟨k, by omega⟩).2.1 := hle
        omega
      · have := (w ⟨k, by omega⟩).1.2
        have := (w ⟨k + 1, hk⟩).1.2
        omega
    rw [hS_empty]
    ext ⟨i, j⟩
    simp [Fin.eq_zero i]
  · have hw_only : ∀ p ∈ S, ∃ (len : ℕ) (w : Fin len → Fin n × Fin (d + 1)),
        IsReducedMinorWalk n d len w ∧ ∀ r : Fin len, w r ∈ S → w r = p := by
      intro p hp
      have hnot := hS_min p hp
      push Not at hnot
      obtain ⟨len, w, hw, havoid⟩ := hnot
      refine ⟨len, w, hw, fun r hr ↦ ?_⟩
      by_contra! hne
      exact havoid r (Finset.mem_erase.2 ⟨hne, hr⟩)
    have hS_ne : S.Nonempty := by
      obtain ⟨w, hw⟩ := exists_isReducedMinorWalk_length_two_mul hn2 hd
      obtain ⟨r, hr⟩ := hS_hit (2 * d) w hw
      exact ⟨w r, hr⟩
    have hpair : ∀ p₁ ∈ S, ∀ p₂ ∈ S,
        ¬ (p₁.2.1 + 2 ≤ p₂.2.1 ∨ (p₁.2.1 + 1 = p₂.2.1 ∧ p₂.1.1 ≤ p₁.1.1)) := by
      intro p₁ hp₁ p₂ hp₂ hcond
      obtain ⟨len₁, w₁, hw₁, ho₁⟩ := hw_only p₁ hp₁
      obtain ⟨len₂, w₂, hw₂, ho₂⟩ := hw_only p₂ hp₂
      exact hittingSet_splice_contradiction hS_all hw₁.1 hw₂.1 ho₁ ho₂ hcond
    let V := S.image fun p ↦ p.2.1
    have hV_ne : V.Nonempty := hS_ne.image _
    let vmin := V.min' hV_ne
    have hvmin_mem : vmin ∈ V := V.min'_mem hV_ne
    obtain ⟨p_min, hp_min_S, hp_min_v⟩ := Finset.mem_image.1 hvmin_mem
    have hvmin_le : ∀ p ∈ S, vmin ≤ p.2.1 := fun p hp ↦
      V.min'_le p.2.1 (Finset.mem_image_of_mem _ hp)
    by_cases hvmin_d : vmin = d
    · let t : Fin d := ⟨d - 1, by omega⟩
      refine ⟨⟨0, hn⟩, t, hmin_eq fun p hp ↦ ?_⟩
      rcases mem_hittingSet.1 hp with ⟨_, hu⟩ | ⟨hv, hu⟩
      · exact absurd hu (Nat.not_lt_zero _)
      · let w := altReducedWalk hd hu
        obtain ⟨r, hr⟩ := hS_hit (2 * d) w (isReducedMinorWalk_altReducedWalk hd hu)
        have hvd : (w r).2.1 = d := by
          have := hvmin_le _ hr; have := Nat.lt_succ_iff.1 (w r).2.2; omega
        have hv_odd : r.1 % 2 = 1 := by simp only [w, altReducedWalk_apply] at hvd; omega
        have hp_eq : w r = p :=
          Prod.ext (by simp [w, altReducedWalk_apply, hv_odd])
            (hv.trans (Fin.ext (by dsimp [t]; omega))).symm
        rwa [← hp_eq]
    · have hvmin_lt_d : vmin < d := by have := Nat.lt_succ_iff.1 p_min.2.2; omega
      let t : Fin d := ⟨vmin, hvmin_lt_d⟩
      have hcol_band : ∀ p ∈ S, p.2 = t.castSucc ∨ p.2 = t.succ := by
        intro p hp
        have h1 := hvmin_le p hp
        have h2 : ¬ (p_min.2.1 + 2 ≤ p.2.1) := fun hfar ↦ hpair p_min hp_min_S p hp (Or.inl hfar)
        have hpd := Nat.lt_succ_iff.1 p.2.2
        by_cases heq : p.2.1 = t.1
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (Fin.ext (by dsimp [t] at heq ⊢; omega))
      have hlr_ord : ∀ u₁ u₂ : Fin n,
          (u₁, t.castSucc) ∈ S → (u₂, t.succ) ∈ S → u₁ < u₂ := by
        intro u₁ u₂ h1 h2
        by_contra! hle
        exact hpair (u₁, t.castSucc) h1 (u₂, t.succ) h2 (Or.inr ⟨rfl, hle⟩)
      let L := Finset.univ.filter fun u : Fin n ↦ (u, t.castSucc) ∈ S
      have hL_ne : L.Nonempty := ⟨p_min.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have hp_eq : p_min = (p_min.1, t.castSucc) := Prod.ext rfl (Fin.ext hp_min_v)
        rwa [← hp_eq]⟩⟩
      let umax := L.max' hL_ne
      have humax_mem : (umax, t.castSucc) ∈ S := (Finset.mem_filter.1 (L.max'_mem hL_ne)).2
      have humax_le : ∀ u : Fin n, (u, t.castSucc) ∈ S → u ≤ umax := fun u hu ↦
        L.le_max' u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
      by_cases humax_last : umax.1 = n - 1
      · have hS_col0 : ∀ p ∈ S, p.2 = t.castSucc := by
          intro p hp
          rcases hcol_band p hp with h1 | h2
          · exact h1
          · have hmem : (p.1, t.succ) ∈ S := by rwa [← h2]
            have hlt := hlr_ord umax p.1 humax_mem hmem
            have := p.1.2
            change umax.1 < p.1.1 at hlt
            omega
        by_cases ht0 : t.1 = 0
        · refine ⟨⟨n - 1, by omega⟩, t, hmin_eq fun p hp ↦ ?_⟩
          rcases mem_hittingSet.1 hp with ⟨hv, hu⟩ | ⟨_, hu⟩
          · let w := altReducedWalk hd hu
            obtain ⟨r, hr⟩ := hS_hit (2 * d) w (isReducedMinorWalk_altReducedWalk hd hu)
            have hvt := hS_col0 _ hr
            have hv0 : (w r).2.1 = 0 := by rw [hvt]; exact ht0
            have hr0 : r.1 = 0 := by simp only [w, altReducedWalk_apply] at hv0; omega
            have hp_eq : w r = p :=
              Prod.ext (by simp [w, altReducedWalk_apply, hr0]) (hvt.trans hv.symm)
            rwa [← hp_eq]
          · have := p.1.2; change n - 1 < p.1.1 at hu; omega
        · let t' : Fin d := ⟨t.1 - 1, by omega⟩
          refine ⟨⟨0, hn⟩, t', hmin_eq fun p hp ↦ ?_⟩
          rcases mem_hittingSet.1 hp with ⟨_, hu⟩ | ⟨hv, hu⟩
          · exact absurd hu (Nat.not_lt_zero _)
          · have hp_col : p.2 = t.castSucc := by
              ext; have h1 := congrArg Fin.val hv; dsimp [t', t] at h1 ht0 ⊢; omega
            by_cases hplast : p.1.1 = n - 1
            · have hp_eq : p = (umax, t.castSucc) :=
                Prod.ext (Fin.ext (by dsimp [umax]; omega)) hp_col
              rwa [hp_eq]
            · have hp_pos : 0 < p.1.1 := hu
              have hp_lt : p.1.1 < n - 1 := by have := p.1.2; omega
              let w := pivotAvoidWalk hd (by omega : 1 ≤ t.1) hp_pos hp_lt
              obtain ⟨r, hr⟩ := hS_all (2 * d) w (isMinorWalk_pivotAvoidWalk hd _ hp_pos hp_lt)
              have hvt := hS_col0 _ hr
              have hvr : (r.1 + 1) / 2 = t.1 := congrArg Fin.val hvt
              have hfst : (w r).1 = p.1 := by
                dsimp [w, pivotAvoidWalk]
                by_cases hlt2 : r.1 < 2 * t.1
                · have hodd : r.1 % 2 ≠ 0 := by omega
                  simp [hlt2, hodd]
                · have hev : r.1 % 2 = 0 := by omega
                  simp [hlt2, hev]
              have hp_eq : w r = p := Prod.ext hfst (hvt.trans hp_col.symm)
              rwa [← hp_eq]
      · let s : Fin n := ⟨umax.1 + 1, by have := umax.2; omega⟩
        have humax_lt_s : umax < s := Nat.lt_succ_self umax.1
        have hleft_mem : ∀ i : Fin n, i < umax → (i, t.castSucc) ∈ S := by
          intro i hi
          by_cases ht0 : t.1 = 0
          · let w := altReducedWalk hd hi
            obtain ⟨r, hr⟩ := hS_hit (2 * d) w (isReducedMinorWalk_altReducedWalk hd hi)
            rcases hcol_band _ hr with hcol | hcol
            · have hv0 : (w r).2.1 = 0 := by rw [hcol]; exact ht0
              have hr0 : r.1 = 0 := by simp only [w, altReducedWalk_apply] at hv0; omega
              have hp_eq : w r = (i, t.castSucc) :=
                Prod.ext (by simp [w, altReducedWalk_apply, hr0]) hcol
              rwa [← hp_eq]
            · have hmem : ((w r).1, t.succ) ∈ S := by rwa [← hcol]
              have hfst : (w r).1 = i ∨ (w r).1 = umax := by
                simp only [w, altReducedWalk_apply]; split_ifs <;> simp
              rcases hfst with h1 | h2
              · rw [h1] at hmem; exact absurd (hlr_ord umax i humax_mem hmem) (lt_asymm hi)
              · rw [h2] at hmem; exact absurd (hlr_ord umax umax humax_mem hmem) (lt_irrefl umax)
          · let w := avoidUmaxWalk hd (by omega : 1 ≤ t.1) hi humax_lt_s
            obtain ⟨r, hr⟩ := hS_all (2 * d) w (isMinorWalk_avoidUmaxWalk hd _ hi humax_lt_s)
            rcases hcol_band _ hr with hcol | hcol
            · have hmem : ((w r).1, t.castSucc) ∈ S := by rwa [← hcol]
              have hvr : (r.1 + 1) / 2 = t.1 := congrArg Fin.val hcol
              by_cases hr_lt : r.1 < 2 * t.1
              · have hodd : r.1 % 2 ≠ 0 := by omega
                have hfst : (w r).1 = s := by simp [w, avoidUmaxWalk, hr_lt, hodd]
                rw [hfst] at hmem
                exact absurd (humax_le s hmem) (not_le_of_gt humax_lt_s)
              · have heq2 : r.1 = 2 * t.1 := by omega
                have hfst : (w r).1 = i := by simp [w, avoidUmaxWalk, heq2]
                have hp_eq : w r = (i, t.castSucc) := Prod.ext hfst hcol
                rwa [← hp_eq]
            · have hmem : ((w r).1, t.succ) ∈ S := by rwa [← hcol]
              have hvr : (r.1 + 1) / 2 = t.1 + 1 := congrArg Fin.val hcol
              have hgt2 : ¬ (r.1 < 2 * t.1) := by omega
              have hne2 : r.1 ≠ 2 * t.1 := by omega
              by_cases hev : r.1 % 2 = 0
              · have hfst : (w r).1 = i := by simp [w, avoidUmaxWalk, hgt2, hne2, hev]
                rw [hfst] at hmem; exact absurd (hlr_ord umax i humax_mem hmem) (lt_asymm hi)
              · have hfst : (w r).1 = umax := by simp [w, avoidUmaxWalk, hgt2, hne2, hev]
                rw [hfst] at hmem; exact absurd (hlr_ord umax umax humax_mem hmem) (lt_irrefl umax)
        by_cases hs_right : (s, t.succ) ∈ S
        · refine ⟨umax, t, hmin_eq fun p hp ↦ ?_⟩
          rcases mem_hittingSet.1 hp with ⟨hv, hu⟩ | ⟨hv, hu⟩
          · have hp_eq : p = (p.1, t.castSucc) := Prod.ext rfl hv
            rw [hp_eq]; exact hleft_mem p.1 hu
          · by_cases hps : p.1 = s
            · have hp_eq : p = (s, t.succ) := Prod.ext hps hv; rwa [hp_eq]
            · have hsi : s < p.1 := lt_of_le_of_ne (Nat.succ_le_of_lt hu) (Ne.symm hps)
              by_cases htd : t.1 + 1 = d
              · let w := altReducedWalk hd hsi
                obtain ⟨r, hr⟩ := hS_hit (2 * d) w (isReducedMinorWalk_altReducedWalk hd hsi)
                rcases hcol_band _ hr with hcol | hcol
                · have hmem : ((w r).1, t.castSucc) ∈ S := by rwa [← hcol]
                  have hfst : (w r).1 = s ∨ (w r).1 = p.1 := by
                    simp only [w, altReducedWalk_apply]; split_ifs <;> simp
                  rcases hfst with h1 | h2
                  · rw [h1] at hmem; exact absurd (humax_le s hmem) (not_le_of_gt humax_lt_s)
                  · rw [h2] at hmem
                    exact absurd (humax_le p.1 hmem) (not_le_of_gt (lt_trans humax_lt_s hsi))
                · have hvd : (w r).2.1 = d := by rw [hcol]; exact htd
                  have hv_odd : r.1 % 2 = 1 := by simp only [w, altReducedWalk_apply] at hvd; omega
                  have hp_eq : w r = p :=
                    Prod.ext (by simp [w, altReducedWalk_apply, hv_odd]) (hcol.trans hv.symm)
                  rwa [← hp_eq]
              · let w := avoidSuccWalk hd (by omega : t.1 + 1 < d) humax_lt_s hsi
                obtain ⟨r, hr⟩ := hS_all (2 * d) w (isMinorWalk_avoidSuccWalk hd _ humax_lt_s hsi)
                rcases hcol_band _ hr with hcol | hcol
                · have hmem : ((w r).1, t.castSucc) ∈ S := by rwa [← hcol]
                  have hvr : (r.1 + 1) / 2 = t.1 := congrArg Fin.val hcol
                  have hle2 : r.1 ≤ 2 * t.1 + 1 := by omega
                  by_cases hev : r.1 % 2 = 0
                  · have hfst : (w r).1 = s := by simp [w, avoidSuccWalk, hle2, hev]
                    rw [hfst] at hmem; exact absurd (humax_le s hmem) (not_le_of_gt humax_lt_s)
                  · have hfst : (w r).1 = p.1 := by simp [w, avoidSuccWalk, hle2, hev]
                    rw [hfst] at hmem
                    exact absurd (humax_le p.1 hmem) (not_le_of_gt (lt_trans humax_lt_s hsi))
                · have hvr : (r.1 + 1) / 2 = t.1 + 1 := congrArg Fin.val hcol
                  by_cases hle2 : r.1 ≤ 2 * t.1 + 1
                  · have hodd : r.1 % 2 ≠ 0 := by omega
                    have hfst : (w r).1 = p.1 := by simp [w, avoidSuccWalk, hle2, hodd]
                    have hp_eq : w r = p := Prod.ext hfst (hcol.trans hv.symm)
                    rwa [← hp_eq]
                  · have hmem : ((w r).1, t.succ) ∈ S := by rwa [← hcol]
                    have heq2 : r.1 = 2 * t.1 + 2 := by omega
                    have hfst : (w r).1 = umax := by simp [w, avoidSuccWalk, heq2]
                    rw [hfst] at hmem
                    exact absurd (hlr_ord umax umax humax_mem hmem) (lt_irrefl umax)
        · refine ⟨s, t, hmin_eq fun p hp ↦ ?_⟩
          rcases mem_hittingSet.1 hp with ⟨hv, hu⟩ | ⟨hv, hu⟩
          · by_cases hp_umax : p.1 = umax
            · have hp_eq : p = (umax, t.castSucc) := Prod.ext hp_umax hv; rwa [hp_eq]
            · have hlt : p.1 < umax := lt_of_le_of_ne (Nat.lt_succ_iff.1 hu) hp_umax
              have hp_eq : p = (p.1, t.castSucc) := Prod.ext rfl hv
              rw [hp_eq]; exact hleft_mem p.1 hlt
          · let w := altReducedWalk hd hu
            obtain ⟨r, hr⟩ := hS_hit (2 * d) w (isReducedMinorWalk_altReducedWalk hd hu)
            rcases hcol_band _ hr with hcol | hcol
            · have hmem : ((w r).1, t.castSucc) ∈ S := by rwa [← hcol]
              have hfst : (w r).1 = s ∨ (w r).1 = p.1 := by
                simp only [w, altReducedWalk_apply]; split_ifs <;> simp
              rcases hfst with h1 | h2
              · rw [h1] at hmem; exact absurd (humax_le s hmem) (not_le_of_gt humax_lt_s)
              · rw [h2] at hmem
                exact absurd (humax_le p.1 hmem) (not_le_of_gt (lt_trans humax_lt_s hu))
            · have hmem : ((w r).1, t.succ) ∈ S := by rwa [← hcol]
              have hfst : (w r).1 = s ∨ (w r).1 = p.1 := by
                simp only [w, altReducedWalk_apply]; split_ifs <;> simp
              rcases hfst with h1 | h2
              · rw [h1] at hmem; exact absurd hmem hs_right
              · have hp_eq : w r = p := Prod.ext h2 (hcol.trans hv.symm)
                rwa [← hp_eq]

/-- For `1 ≤ n` and `1 ≤ d`, every set of variables intersecting every reduced minor walk
contains `hittingSet n d s t` for some `(s, t) : Fin n × Fin d` (`Proposition 12`). -/
theorem exists_hittingSet_subset_of_forall_inter_nonempty {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {S : Finset (Fin n × Fin (d + 1))}
    (hS_hit : ∀ len w, IsReducedMinorWalk n d len w → ∃ r : Fin len, w r ∈ S) :
    ∃ (s : Fin n) (t : Fin d), hittingSet n d s t ⊆ S := by
  suffices h : ∀ m : ℕ, ∀ T : Finset (Fin n × Fin (d + 1)), T.card = m →
      (∀ len w, IsReducedMinorWalk n d len w → ∃ r : Fin len, w r ∈ T) →
      ∃ (s : Fin n) (t : Fin d), hittingSet n d s t ⊆ T from
    h S.card S rfl hS_hit
  intro m
  induction m with
  | zero =>
    intro T hcard hT
    rw [Finset.card_eq_zero] at hcard; subst hcard
    obtain ⟨s, t, heq⟩ := eq_hittingSet_of_minimal_hitting hn hd hT (by simp)
    exact ⟨s, t, heq ▸ Finset.Subset.refl _⟩
  | succ m ih =>
    intro T hcard hT
    by_cases hmin : ∀ p ∈ T, ¬ ∀ len w, IsReducedMinorWalk n d len w →
        ∃ r : Fin len, w r ∈ T.erase p
    · obtain ⟨s, t, heq⟩ := eq_hittingSet_of_minimal_hitting hn hd hT hmin
      exact ⟨s, t, heq ▸ Finset.Subset.refl _⟩
    · push Not at hmin
      obtain ⟨p, hp, hTp⟩ := hmin
      obtain ⟨s, t, hsub⟩ := ih (T.erase p) (by rw [Finset.card_erase_of_mem hp, hcard]; rfl) hTp
      exact ⟨s, t, Finset.Subset.trans hsub (Finset.erase_subset p T)⟩

end HittingSet

end Papers.arxiv_2306_02085
