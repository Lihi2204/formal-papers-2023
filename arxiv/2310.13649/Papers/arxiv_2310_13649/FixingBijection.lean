module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Long increasing subsequences
   and non-algebraicity", arXiv:2310.13649v6, https://arxiv.org/abs/2310.13649v6, DOI:
   https://doi.org/10.46298/dmtcs.12539. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13649.Defs

import Mathlib.Data.Finset.Sort

/-!
# Co-Rank and West's Fixing Bijection (`\label{fixing}`)

Formalization of co-rank, right-to-left maximum characterization, and Lemma `\label{fixing}`
(West's bijection `Av_n(12...ℓ) ≃ Av_n(213...ℓ)` fixing all entries of co-rank `≤ ℓ - 2`) in
Section 4 of Miklos Bona's paper *Long increasing subsequences and non-algebraicity*
(`arXiv:2310.13649`, `DMTCS` vol. 26:1, doi `10.46298/dmtcs.12539`).

## Main declarations

- `Papers.«arxiv-2310.13649».coRank`, `Papers.«arxiv-2310.13649».coRank_def`,
  `Papers.«arxiv-2310.13649».one_le_coRank`,
  `Papers.«arxiv-2310.13649».isRightToLeftMaxAt_iff_coRank_eq_one`:
  length of the longest increasing subsequence starting at a given position, and equivalence with
  right-to-left maxima (`Equiv.Perm.IsRightToLeftMaxAt`) at co-rank `1`.
- `Papers.«arxiv-2310.13649».fixing_lemma`:
  Lemma `\label{fixing}`, constructing for `ℓ ≥ 3` a bijection
  `Av_n(12...ℓ) ≃ Av_n(213...ℓ)` leaving every position and value of co-rank `m ≤ ℓ - 2` fixed.

## Source correspondence

Compiled source: `finallongtail_qed_right_aligned.tex`:
- Section 4 (lines 307-322): `coRank`, `isRightToLeftMaxAt_iff_coRank_eq_one`, `fixing_lemma`.
-/

public section

namespace Papers.arxiv_2310_13649

/-! ### Co-Rank and Longest Increasing Subsequences Starting at `i` -/

section CoRank

private def coRankFun {n : ℕ} (f : Fin n → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) ↦
    i ∈ S ∧ (∀ x ∈ S, i ≤ x) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y).sup Finset.card

/-- The co-rank of entry `ω i` in a permutation `ω : Equiv.Perm (Fin n)`: the length of a longest
strictly increasing subsequence of `ω` starting at position `i`. -/
def coRank {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  coRankFun ω i

/-- Definitional unfolding of `coRank`. -/
theorem coRank_def {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin n) :
    coRank ω i = (Finset.univ.filter fun S : Finset (Fin n) ↦
      i ∈ S ∧ (∀ x ∈ S, i ≤ x) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → ω x < ω y).sup Finset.card := by
  rfl

private noncomputable def coRankLeSet {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : ℕ) :
    Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ coRank ω i ≤ k) (Classical.decPred _) Finset.univ

@[simp]
private theorem mem_coRankLeSet {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) :
    i ∈ coRankLeSet ω k ↔ coRank ω i ≤ k := by
  simp [coRankLeSet]

private theorem mem_coRankFilter_singleton {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    ({i} : Finset (Fin n)) ∈ Finset.univ.filter fun S : Finset (Fin n) ↦
      i ∈ S ∧ (∀ x ∈ S, i ≤ x) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y := by
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
  exact ⟨fun _ hx ↦ hx ▸ le_rfl, fun _ hx _ hy hlt ↦ absurd (hx.trans hy.symm) hlt.ne⟩

/-- Every entry in a permutation has `coRank ω i ≥ 1`. -/
theorem one_le_coRank {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin n) : 1 ≤ coRank ω i := by
  have hle := Finset.le_sup (f := Finset.card) (mem_coRankFilter_singleton ω i)
  simpa [coRank, coRankFun] using hle

private theorem one_le_coRankFun {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    1 ≤ coRankFun f i := by
  have hle := Finset.le_sup (f := Finset.card) (mem_coRankFilter_singleton f i)
  simpa [coRankFun] using hle

/-- Right-to-left maxima (`Equiv.Perm.IsRightToLeftMaxAt`) are precisely the entries of co-rank
`1`. -/
theorem isRightToLeftMaxAt_iff_coRank_eq_one {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin n) :
    ω.IsRightToLeftMaxAt i ↔ coRank ω i = 1 := by
  rw [Equiv.Perm.isRightToLeftMaxAt_iff]
  constructor
  · intro hrtl
    refine le_antisymm ?_ (one_le_coRank ω i)
    rw [coRank_def]
    refine Finset.sup_le fun S hS ↦ ?_
    have hS' := (Finset.mem_filter.mp hS).2
    have hsub : S ⊆ {i} := by
      intro x hx
      rw [Finset.mem_singleton]
      by_contra hne
      have hix : i < x := lt_of_le_of_ne (hS'.2.1 x hx) (Ne.symm hne)
      exact (hrtl x hix).not_gt (hS'.2.2 i hS'.1 x hx hix)
    exact (Finset.card_le_card hsub).trans (by simp)
  · intro hco j hij
    by_contra hle; rw [not_lt] at hle
    have hlt : ω i < ω j := lt_of_le_of_ne hle fun h ↦ hij.ne (ω.injective h)
    have hS : ({i, j} : Finset (Fin n)) ∈ Finset.univ.filter fun S : Finset (Fin n) ↦
        i ∈ S ∧ (∀ x ∈ S, i ≤ x) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → ω x < ω y := by
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and]
      refine ⟨Or.inl trivial, ?_, ?_⟩
      · rintro x (rfl | rfl) <;> [exact le_rfl; exact hij.le]
      · rintro x (rfl | rfl) y (rfl | rfl) hxy
        · exact absurd hxy (lt_irrefl _)
        · exact hlt
        · exact absurd hxy (not_lt_of_gt hij)
        · exact absurd hxy (lt_irrefl _)
    have hle2 := Finset.le_sup (f := Finset.card) hS
    rw [Finset.card_pair hij.ne, ← coRank_def, hco] at hle2
    omega

private theorem coRankFun_congr_ge {n : ℕ} {f g : Fin n → Fin n} {i : Fin n}
    (hfg : ∀ x : Fin n, i ≤ x → f x = g x) : coRankFun f i = coRankFun g i := by
  dsimp only [coRankFun]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun hge ↦ ?_
  constructor <;> intro h x hx y hy hxy
  · rw [← hfg x (hge x hx), ← hfg y (hge y hy)]
    exact h x hx y hy hxy
  · rw [hfg x (hge x hx), hfg y (hge y hy)]
    exact h x hx y hy hxy

private theorem le_coRankFun_of_inc {n m : ℕ} (f : Fin n → Fin n) {i : Fin n} (hm : 1 ≤ m)
    (e : Fin m ↪o Fin n) (he0 : e ⟨0, hm⟩ = i) (he_sm : StrictMono (fun r ↦ f (e r))) :
    m ≤ coRankFun f i := by
  let S : Finset (Fin n) := Finset.univ.image e
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hS_mem : S ∈ Finset.univ.filter fun T : Finset (Fin n) ↦
      i ∈ T ∧ (∀ x ∈ T, i ≤ x) ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → f x < f y := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, he0⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      rw [← he0]
      exact e.monotone (Fin.le_def.mpr (Nat.zero_le r.val))
    · intro x hx y hy hab
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      exact he_sm (e.lt_iff_lt.mp hab)
  have hsup := Finset.le_sup (f := Finset.card) hS_mem
  simpa [coRankFun, hS_card] using hsup

private theorem exists_inc_of_le_coRankFun {n : ℕ} (f : Fin n → Fin n) (i : Fin n) {m : ℕ}
    (hm : 1 ≤ m) (hle : m ≤ coRankFun f i) :
    ∃ e : Fin m ↪o Fin n, e ⟨0, hm⟩ = i ∧ StrictMono (fun r ↦ f (e r)) := by
  let F := Finset.univ.filter fun S : Finset (Fin n) ↦
    i ∈ S ∧ (∀ x ∈ S, i ≤ x) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y
  have hFne : F.Nonempty := ⟨{i}, mem_coRankFilter_singleton f i⟩
  obtain ⟨S, hSF, hScard⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  have hS := (Finset.mem_filter.mp hSF).2
  have hmS : m ≤ S.card := hle.trans_eq hScard
  have hS_pos : 0 < S.card := Finset.Nonempty.card_pos ⟨i, hS.1⟩
  let g : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  have hg_mem : ∀ j : Fin S.card, g j ∈ S := fun j ↦ Finset.orderEmbOfFin_mem S rfl j
  have hg0 : g ⟨0, hS_pos⟩ = i := by
    have hh : i ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hS.1
    obtain ⟨j, hj⟩ := hh
    rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le j.val) : ⟨0, hS_pos⟩ ≤ j) with heq | hlt
    · exact (congrArg g heq).trans hj
    · have hlt_g : g ⟨0, hS_pos⟩ < i := hj ▸ g.strictMono hlt
      exact absurd (hS.2.1 _ (hg_mem ⟨0, hS_pos⟩)) hlt_g.not_ge
  let idx : Fin m → Fin S.card := fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hmS⟩
  have hidx_sm : StrictMono idx := fun _ _ hab ↦ hab
  let e : Fin m ↪o Fin n := (OrderEmbedding.ofStrictMono idx hidx_sm).trans g
  refine ⟨e, hg0, fun a b hab ↦ hS.2.2 _ (hg_mem _) _ (hg_mem _) (e.strictMono hab)⟩

private theorem coRankFun_gt_of_lt {n : ℕ} (f : Fin n → Fin n) {i y : Fin n} (hiy : i < y)
    (hfy : f i < f y) {m : ℕ} (hm : 1 ≤ m) (hle : m ≤ coRankFun f y) :
    m + 1 ≤ coRankFun f i := by
  obtain ⟨e, he0, he_sm⟩ := exists_inc_of_le_coRankFun f y hm hle
  let ffun : Fin (m + 1) → Fin n := Fin.cases i e
  have hsm : StrictMono ffun := fun a b hab ↦ by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b' =>
        have h0 : y ≤ e b' := he0 ▸ e.monotone (Fin.le_def.mpr (Nat.zero_le b'.val))
        simpa [ffun] using hiy.trans_le h0
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b' => exact e.strictMono (Fin.succ_lt_succ_iff.mp hab)
  have hsm_f : StrictMono (fun r ↦ f (ffun r)) := fun a b hab ↦ by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b' =>
        have h0 : f y ≤ f (e b') := he0 ▸ he_sm.monotone (Fin.le_def.mpr (Nat.zero_le b'.val))
        simpa [ffun] using hfy.trans_le h0
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b' => exact he_sm (Fin.succ_lt_succ_iff.mp hab)
  exact le_coRankFun_of_inc f (Nat.succ_pos m) (OrderEmbedding.ofStrictMono ffun hsm) rfl hsm_f

private theorem exists_eq_coRankFun_of_le {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (f : Fin n → Fin n) (i : Fin n)
    (hle : ℓ - 1 ≤ coRankFun f i) :
    ∃ y : Fin n, i < y ∧ f i < f y ∧ coRankFun f y = ℓ - 2 := by
  let L := coRankFun f i
  have hL : ℓ - 1 ≤ L := hle
  obtain ⟨e, he0, he_sm⟩ := exists_inc_of_le_coRankFun f i (m := L) (by omega) le_rfl
  let r0 : Fin L := ⟨L - (ℓ - 2), by omega⟩
  let y := e r0
  have hiy : i < y := he0 ▸ e.strictMono (Fin.lt_def.mpr (by dsimp [r0]; omega))
  have hfy : f i < f y := he0 ▸ he_sm (Fin.lt_def.mpr (by dsimp [r0]; omega))
  have hy_ge : ℓ - 2 ≤ coRankFun f y := by
    let g : Fin (ℓ - 2) ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun t ↦ e ⟨L - (ℓ - 2) + t.val, by omega⟩)
        fun a b hab ↦ e.strictMono (Fin.lt_def.mpr (by
          dsimp; have : a.val < b.val := hab; omega))
    exact le_coRankFun_of_inc f (m := ℓ - 2) (by omega) g rfl fun a b hab ↦
      he_sm (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
  have hy_le : coRankFun f y ≤ ℓ - 2 := by
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨g, hg0, hg_sm⟩ := exists_inc_of_le_coRankFun f y (m := ℓ - 1) (by omega) (by omega)
    let pfun : Fin (L + 1) → Fin n := fun t ↦
      if ht : t.val < r0.val then e ⟨t.val, lt_trans ht r0.isLt⟩
      else g ⟨t.val - r0.val, by dsimp [r0] at ht ⊢; omega⟩
    have hp_sm : StrictMono pfun := fun a b hab ↦ by
      dsimp only [pfun]
      split_ifs with ha hb hb
      · exact e.strictMono hab
      · have hlt_e : e ⟨a.val, lt_trans ha r0.isLt⟩ < y := e.strictMono (Fin.lt_def.mpr ha)
        have hle_g : y ≤ g ⟨b.val - r0.val, by dsimp [r0] at hb ⊢; omega⟩ :=
          hg0 ▸ g.monotone (Fin.le_def.mpr (Nat.zero_le _))
        exact hlt_e.trans_le hle_g
      · exact absurd (Fin.lt_def.mp hab) (by omega)
      · exact g.strictMono (Fin.lt_def.mpr (by
          dsimp; have : a.val < b.val := hab; omega))
    have hp_fsm : StrictMono (fun t ↦ f (pfun t)) := fun a b hab ↦ by
      dsimp only [pfun]
      split_ifs with ha hb hb
      · exact he_sm hab
      · have hlt_e : f (e ⟨a.val, lt_trans ha r0.isLt⟩) < f y := he_sm (Fin.lt_def.mpr ha)
        have hle_g : f y ≤ f (g ⟨b.val - r0.val, by dsimp [r0] at hb ⊢; omega⟩) :=
          hg0 ▸ hg_sm.monotone (Fin.le_def.mpr (Nat.zero_le _))
        exact hlt_e.trans_le hle_g
      · exact absurd (Fin.lt_def.mp hab) (by omega)
      · exact hg_sm (Fin.lt_def.mpr (by
          dsimp; have : a.val < b.val := hab; omega))
    have hp0 : pfun ⟨0, Nat.succ_pos L⟩ = i := by
      have hr0 : 0 < r0.val := by dsimp [r0]; omega
      dsimp only [pfun]
      rw [dite_eq_left hr0]
      exact he0
    have hL1 := le_coRankFun_of_inc f (Nat.succ_pos L)
      (OrderEmbedding.ofStrictMono pfun hp_sm) hp0 hp_fsm
    omega
  exact ⟨y, hiy, hfy, le_antisymm hy_le hy_ge⟩

private theorem avoids_increasingPerm_iff_coRankFun_le {n ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (ω : Equiv.Perm (Fin n)) :
    ω ∈ Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega)) ↔
      ∀ i : Fin n, coRankFun ω i ≤ ℓ - 1 := by
  rw [Equiv.Perm.mem_avoidsFinset, Equiv.Perm.avoidsPattern_iff,
    Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  let q := PatternPerm.increasingPerm ℓ (by omega)
  have hq_sz : q.size = ℓ := PatternPerm.size_increasingPerm ℓ (by omega)
  constructor
  · intro hnav i
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨e, _, he_sm⟩ := exists_inc_of_le_coRankFun ω i (m := ℓ) (by omega) (by omega)
    let e' : Fin q.size ↪o Fin n := (Fin.castOrderIso hq_sz).toOrderEmbedding.trans e
    refine hnav ⟨e', ?_⟩
    rw [isOrderIsomorphic_def]
    intro a b
    have h1 : StrictMono (fun r ↦ ω (e' r)) :=
      fun _ _ hab ↦ he_sm ((Fin.castOrderIso hq_sz).strictMono hab)
    simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply]
    exact h1.lt_iff_lt.trans Fin.lt_def
  · rintro hle ⟨e, he_iso⟩
    let e' : Fin ℓ ↪o Fin n := (Fin.castOrderIso hq_sz.symm).toOrderEmbedding.trans e
    have hsm : StrictMono (fun r ↦ ω (e' r)) := fun a b hab ↦ by
      rw [isOrderIsomorphic_def] at he_iso
      refine (he_iso ((Fin.castOrderIso hq_sz.symm) a) ((Fin.castOrderIso hq_sz.symm) b)).mpr ?_
      simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply]
      exact (Fin.castOrderIso hq_sz.symm).strictMono hab
    have hge := le_coRankFun_of_inc ω (by omega) e' rfl hsm
    have h1 := hle (e' ⟨0, by omega⟩)
    omega

private theorem avoids_pattern213Tail_iff {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (ω : Equiv.Perm (Fin n)) :
    ω ∈ Equiv.Perm.avoidsFinset n (pattern213Tail ℓ (by omega)) ↔
      ∀ (a b : Fin n) (e : Fin (ℓ - 2) ↪o Fin n),
        a < b → b < e ⟨0, by omega⟩ →
        StrictMono (fun r ↦ ω (e r)) → ¬ (ω b < ω a ∧ ω a < ω (e ⟨0, by omega⟩)) := by
  let q' := PatternPerm.perm21.directSum (PatternPerm.increasingPerm (ℓ - 2) (by omega))
  have hq_eq : pattern213Tail ℓ (by omega) = q' := by
    change (if h2 : ℓ = 2 then _ else _) = q'
    exact dite_eq_right (by omega)
  have hq_sz : q'.size = ℓ := by
    simp only [q', PatternPerm.size_directSum, PatternPerm.size_increasingPerm]
    change 2 + (ℓ - 2) = ℓ; omega
  have hq_val : ∀ r : Fin q'.size,
      (q'.perm r).val =
        if r.val = 0 then 1 else if r.val = 1 then 0 else r.val := by
    intro r
    have hr := PatternPerm.val_perm_directSum PatternPerm.perm21
      (PatternPerm.increasingPerm (ℓ - 2) (by omega)) r
    rw [hr]
    have hsz2 : PatternPerm.perm21.size = 2 := rfl
    by_cases hlt : r.val < PatternPerm.perm21.size
    · rw [dite_eq_left hlt]
      have hlt2 : r.val < 2 := by rw [hsz2] at hlt; exact hlt
      by_cases h0 : r.val = 0
      · have hsub : (⟨r.val, hlt⟩ : Fin PatternPerm.perm21.size) = ⟨0, by decide⟩ := Fin.ext h0
        rw [hsub, h0]; decide
      · have h1 : r.val = 1 := by omega
        have hsub : (⟨r.val, hlt⟩ : Fin PatternPerm.perm21.size) = ⟨1, by decide⟩ := Fin.ext h1
        rw [hsub, h1]; decide
    · rw [dite_eq_right hlt, PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply]
      dsimp only
      have hge2 : 2 ≤ r.val := by rw [hsz2] at hlt; omega
      rw [hsz2]
      simp [show r.val ≠ 0 by omega, show r.val ≠ 1 by omega]
      omega
  rw [hq_eq, Equiv.Perm.mem_avoidsFinset, Equiv.Perm.avoidsPattern_iff,
    Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · intro hnav a b e hab hbe hsm ⟨hba, hae⟩
    let ffun : Fin ℓ → Fin n := fun r ↦
      if h0 : r.val = 0 then a
      else if h1 : r.val = 1 then b
      else e ⟨r.val - 2, by omega⟩
    have hf_sm : StrictMono ffun := fun x y hxy ↦ by
      have hxl := x.isLt; have hyl := y.isLt
      dsimp only [ffun]
      split_ifs with hx0 hy0 hy1 hx1 hy0' hy1'
      all_goals try exact absurd (Fin.lt_def.mp hxy) (by omega)
      · exact hab
      · exact hab.trans (hbe.trans_le (e.monotone (Fin.le_def.mpr (Nat.zero_le _))))
      · exact hbe.trans_le (e.monotone (Fin.le_def.mpr (Nat.zero_le _)))
      · exact e.strictMono (Fin.lt_def.mpr (by dsimp; have : x.val < y.val := hxy; omega))
    let f : Fin q'.size ↪o Fin n :=
      (Fin.castOrderIso hq_sz).toOrderEmbedding.trans (OrderEmbedding.ofStrictMono ffun hf_sm)
    refine hnav ⟨f, ?_⟩
    rw [isOrderIsomorphic_def]
    intro x y
    have hxl : x.val < ℓ := hq_sz ▸ x.isLt
    have hyl : y.val < ℓ := hq_sz ▸ y.isLt
    have hfx : ω (f x) = ω (ffun ⟨x.val, hxl⟩) := rfl
    have hfy : ω (f y) = ω (ffun ⟨y.val, hyl⟩) := rfl
    rw [hfx, hfy, show q'.perm x < q'.perm y ↔ (q'.perm x).val < (q'.perm y).val from Fin.lt_def,
      hq_val x, hq_val y]
    dsimp only [ffun]
    have hbe' : ∀ t : Fin (ℓ - 2), ω a < ω (e t) := fun t ↦
      hae.trans_le (hsm.monotone (Fin.le_def.mpr (Nat.zero_le t.val)))
    have hbe'' : ∀ t : Fin (ℓ - 2), ω b < ω (e t) := fun t ↦
      hba.trans (hbe' t)
    split_ifs with hx0 hy0 hy1 hx1 hy0' hy1'
    · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
    · exact ⟨fun h ↦ absurd hba h.not_gt, fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ hbe' _⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ hba⟩
    · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ hbe'' _⟩
    · exact ⟨fun h ↦ absurd (hbe' _) h.not_gt, fun h ↦ by omega⟩
    · exact ⟨fun h ↦ absurd (hbe'' _) h.not_gt, fun h ↦ by omega⟩
    · simp only [hsm.lt_iff_lt, Fin.lt_def]
      omega
  · rintro h ⟨f, hf⟩
    let a := f ⟨0, by rw [hq_sz]; omega⟩
    let b := f ⟨1, by rw [hq_sz]; omega⟩
    let e : Fin (ℓ - 2) ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun t ↦ f ⟨t.val + 2, by rw [hq_sz]; omega⟩)
        fun x y hxy ↦ f.strictMono (Fin.lt_def.mpr (by dsimp; have : x.val < y.val := hxy; omega))
    have hab : a < b := f.strictMono (Fin.lt_def.mpr (by simp))
    have hbe : b < e ⟨0, by omega⟩ := f.strictMono (Fin.lt_def.mpr (by simp))
    have hiso := (isOrderIsomorphic_def _ _).mp hf
    have hsm : StrictMono (fun r ↦ ω (e r)) := fun x y hxy ↦ by
      refine (hiso ⟨x.val + 2, by rw [hq_sz]; omega⟩ ⟨y.val + 2, by rw [hq_sz]; omega⟩).mpr ?_
      change ((q'.perm ⟨x.val + 2, _⟩).val) < ((q'.perm ⟨y.val + 2, _⟩).val)
      rw [hq_val, hq_val]
      simp only [show x.val + 2 ≠ 0 by omega, show x.val + 2 ≠ 1 by omega,
        show y.val + 2 ≠ 0 by omega, show y.val + 2 ≠ 1 by omega, ↓reduceIte]
      exact Nat.add_lt_add_right (Fin.lt_def.mp hxy) 2
    have hba : ω b < ω a := by
      refine (hiso ⟨1, by rw [hq_sz]; omega⟩ ⟨0, by rw [hq_sz]; omega⟩).mpr ?_
      change ((q'.perm ⟨1, _⟩).val) < ((q'.perm ⟨0, _⟩).val)
      rw [hq_val, hq_val]
      simp
    have hae : ω a < ω (e ⟨0, by omega⟩) := by
      refine (hiso ⟨0, by rw [hq_sz]; omega⟩ ⟨2, by rw [hq_sz]; omega⟩).mpr ?_
      change ((q'.perm ⟨0, _⟩).val) < ((q'.perm ⟨2, _⟩).val)
      rw [hq_val, hq_val]
      simp
    exact h a b e hab hbe hsm ⟨hba, hae⟩

end CoRank

/-! ### West's Bijection: Inverse (Decreasing Fill) and Forward (Greedy Right-to-Left Fill) -/

section FixingBijection

private noncomputable def invFixingFun {n : ℕ} (ℓ : ℕ) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  let G : Finset (Fin n) := (coRankLeSet w (ℓ - 2))ᶜ
  let V : Finset (Fin n) := G.image w
  have hGV : G.card = V.card := (Finset.card_image_of_injective G w.injective).symm
  let eG := G.orderIsoOfFin rfl
  let eV := V.orderIsoOfFin hGV.symm
  let f : Fin n → Fin n := fun x ↦
    @dite _ (x ∈ G) (Classical.decPred _ x)
      (fun hx ↦ (eV (Fin.revPerm (eG.symm ⟨x, hx⟩))).1) (fun _ ↦ w x)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ G <;> by_cases hy : y ∈ G
    · dsimp only [f] at hxy
      rw [dite_eq_left hx, dite_eq_left hy] at hxy
      have hsub := eG.symm.injective (Fin.revPerm.injective (eV.injective (Subtype.ext hxy)))
      exact congrArg Subtype.val hsub
    · have hmemV : f x ∈ V := by
        dsimp only [f]; rw [dite_eq_left hx]; exact Subtype.prop _
      have hwy : f y = w y := by dsimp only [f]; rw [dite_eq_right hy]
      rw [hxy, hwy] at hmemV
      obtain ⟨z, hzG, hzw⟩ := Finset.mem_image.mp hmemV
      exact absurd (w.injective hzw ▸ hzG) hy
    · have hmemV : f y ∈ V := by
        dsimp only [f]; rw [dite_eq_left hy]; exact Subtype.prop _
      have hwx : f x = w x := by dsimp only [f]; rw [dite_eq_right hx]
      rw [← hxy, hwx] at hmemV
      obtain ⟨z, hzG, hzw⟩ := Finset.mem_image.mp hmemV
      exact absurd (w.injective hzw ▸ hzG) hx
    · dsimp only [f] at hxy
      rw [dite_eq_right hx, dite_eq_right hy] at hxy
      exact w.injective hxy
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private theorem invFixingFun_apply_of_le {n : ℕ} (ℓ : ℕ) (w : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : coRank w x ≤ ℓ - 2) : invFixingFun ℓ w x = w x := by
  have hxG : x ∉ (coRankLeSet w (ℓ - 2))ᶜ := by simp [hx]
  change @dite _ (x ∈ (coRankLeSet w (ℓ - 2))ᶜ) (Classical.decPred _ x) _ _ = w x
  rw [dite_eq_right hxG]

private theorem invFixingFun_apply_not_le {n : ℕ} (ℓ : ℕ) (w : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : ¬ coRank w x ≤ ℓ - 2) :
    invFixingFun ℓ w x =
      (((coRankLeSet w (ℓ - 2))ᶜ.image w).orderIsoOfFin
        (Finset.card_image_of_injective _ w.injective)
        (Fin.revPerm (((coRankLeSet w (ℓ - 2))ᶜ.orderIsoOfFin rfl).symm
          ⟨x, by rw [Finset.mem_compl, mem_coRankLeSet]; exact hx⟩))).1 := by
  have hxG : x ∈ (coRankLeSet w (ℓ - 2))ᶜ := by rw [Finset.mem_compl, mem_coRankLeSet]; exact hx
  change @dite _ (x ∈ (coRankLeSet w (ℓ - 2))ᶜ) (Classical.decPred _ x) _ _ = _
  rw [dite_eq_left hxG]

private theorem image_compl_invFixingFun {n : ℕ} (ℓ : ℕ) (w : Equiv.Perm (Fin n)) :
    (coRankLeSet w (ℓ - 2))ᶜ.image (invFixingFun ℓ w) = (coRankLeSet w (ℓ - 2))ᶜ.image w := by
  refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
  · obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hv
    have hx : ¬ coRank w x ≤ ℓ - 2 := fun h ↦ absurd ((mem_coRankLeSet w (ℓ - 2) x).mpr h)
      (Finset.mem_compl.mp hxG)
    rw [invFixingFun_apply_not_le ℓ w hx]
    exact Subtype.prop _
  · rw [Finset.card_image_of_injective _ w.injective,
      Finset.card_image_of_injective _ (invFixingFun ℓ w).injective]

private theorem invFixingFun_antitone {n : ℕ} (ℓ : ℕ) (w : Equiv.Perm (Fin n)) {x y : Fin n}
    (hx : ¬ coRank w x ≤ ℓ - 2) (hy : ¬ coRank w y ≤ ℓ - 2) (hxy : x < y) :
    invFixingFun ℓ w y < invFixingFun ℓ w x := by
  let G := (coRankLeSet w (ℓ - 2))ᶜ
  have hxG : x ∈ G := by rw [Finset.mem_compl, mem_coRankLeSet]; exact hx
  have hyG : y ∈ G := by rw [Finset.mem_compl, mem_coRankLeSet]; exact hy
  rw [invFixingFun_apply_not_le ℓ w hy, invFixingFun_apply_not_le ℓ w hx]
  have h1 : (G.orderIsoOfFin rfl).symm ⟨x, hxG⟩ < (G.orderIsoOfFin rfl).symm ⟨y, hyG⟩ :=
    (G.orderIsoOfFin rfl).symm.strictMono hxy
  have h2 := Fin.rev_lt_rev.mpr h1
  exact ((G.image w).orderIsoOfFin (Finset.card_image_of_injective _ w.injective)).strictMono h2

private theorem exists_right_ge_of_invFixingFun {n : ℕ} (ℓ : ℕ) (w : Equiv.Perm (Fin n))
    {x : Fin n} (hx : ¬ coRank w x ≤ ℓ - 2) :
    ∃ z : Fin n, ¬ coRank w z ≤ ℓ - 2 ∧ x ≤ z ∧ invFixingFun ℓ w x ≤ w z := by
  let G := (coRankLeSet w (ℓ - 2))ᶜ
  let V := G.image w
  have hGV : G.card = V.card := (Finset.card_image_of_injective G w.injective).symm
  let eG := G.orderIsoOfFin rfl
  let eV := V.orderIsoOfFin hGV.symm
  have hxG : x ∈ G := by rw [Finset.mem_compl, mem_coRankLeSet]; exact hx
  let r := eG.symm ⟨x, hxG⟩
  let v := invFixingFun ℓ w x
  have hv : v = (eV (Fin.revPerm r)).1 := invFixingFun_apply_not_le ℓ w hx
  let A_idx := Finset.univ.filter fun k : Fin G.card ↦ k < r
  let B_idx := Finset.univ.filter fun k : Fin G.card ↦ k ≤ r
  let C_idx := Finset.univ.filter fun k : Fin G.card ↦ Fin.revPerm r ≤ k
  have hAB : A_idx.card < B_idx.card := by
    refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [A_idx, B_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.le
    · have hrB : r ∈ B_idx := by simp [B_idx]
      have hrA := hsub hrB
      simp [A_idx] at hrA
  have hBC : B_idx.card = C_idx.card := by
    refine Finset.card_bij (fun k _ ↦ Fin.revPerm k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.revPerm.injective h)
      (fun k hk ↦ ⟨Fin.revPerm k, ?_, Fin.rev_rev k⟩)
    · simp only [B_idx, C_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact Fin.rev_le_rev.mpr hk
    · simp only [B_idx, C_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact Fin.rev_le_rev.mp (by simpa [Fin.revPerm] using hk)
  have h_left : (G.filter fun g ↦ g < x).card = A_idx.card := by
    refine (Finset.card_bij (fun k _ ↦ (eG k).1) (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ h ↦ eG.injective (Subtype.ext h)) (fun g hg ↦ ?_)).symm
    · simp only [A_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨(eG k).2, ?_⟩
      change eG k < ⟨x, hxG⟩
      exact (eG.symm.lt_iff_lt).mp (by simpa [r] using hk)
    · simp only [Finset.mem_filter] at hg
      refine ⟨eG.symm ⟨g, hg.1⟩, ?_, by simp⟩
      simp only [A_idx, Finset.mem_filter, Finset.mem_univ, true_and, r]
      exact eG.symm.strictMono hg.2
  have h_right : (G.filter fun z ↦ v ≤ w z).card = C_idx.card := by
    refine Finset.card_bij
      (fun z hz ↦ eV.symm ⟨w z, Finset.mem_image_of_mem w (Finset.mem_filter.mp hz).1⟩)
      (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter] at hz
      simp only [C_idx, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : eV (Fin.revPerm r) ≤ ⟨w z, Finset.mem_image_of_mem w hz.1⟩ := by
        change (eV (Fin.revPerm r)).1 ≤ w z
        exact hv ▸ hz.2
      exact (eV.le_symm_apply).mpr hle
    · exact w.injective (congrArg Subtype.val (eV.symm.injective h))
    · simp only [C_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨z, hzG, hzw⟩ := Finset.mem_image.mp (eV k).2
      have hle : v ≤ w z := by
        rw [hv, hzw]
        exact eV.monotone hk
      refine ⟨z, Finset.mem_filter.mpr ⟨hzG, hle⟩, ?_⟩
      exact eV.symm_apply_eq.mpr (Subtype.ext hzw)
  have hcard_lt : (G.filter fun g ↦ g < x).card < (G.filter fun z ↦ v ≤ w z).card := by
    rw [h_left, h_right, ← hBC]
    exact hAB
  have hnsub : ¬ (G.filter fun z ↦ v ≤ w z) ⊆ (G.filter fun g ↦ g < x) := fun hsub ↦
    (Finset.card_le_card hsub).not_gt hcard_lt
  obtain ⟨z, hzR, hzL⟩ := Finset.not_subset.mp hnsub
  rw [Finset.mem_filter] at hzR
  have hz_not_lt : ¬ z < x := fun hzx ↦ hzL (Finset.mem_filter.mpr ⟨hzR.1, hzx⟩)
  exact ⟨z, fun h ↦ absurd ((mem_coRankLeSet w (ℓ - 2) z).mpr h) (Finset.mem_compl.mp hzR.1),
    not_lt.mp hz_not_lt, hzR.2⟩

private theorem invFixingFun_preserves_and_avoids {n ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (w : Equiv.Perm (Fin n)) :
    let p := invFixingFun ℓ w
    p ∈ Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega)) ∧
      ∀ i : Fin n, (coRank p i ≤ ℓ - 2 ↔ coRank w i ≤ ℓ - 2) ∧
        (coRank w i ≤ ℓ - 2 → coRank p i = coRank w i ∧ p i = w i) := by
  let p := invFixingFun ℓ w
  have h_no_w_jump : ∀ i y : Fin n, coRank w i ≤ ℓ - 2 → ¬ coRank w y ≤ ℓ - 2 →
      i < y → ¬ w i < w y := by
    intro i y hi hy hiy hwy
    have hy1 : ℓ - 1 ≤ coRankFun w y := by dsimp [coRank] at hy; omega
    have hco := coRankFun_gt_of_lt w hiy hwy (by omega) hy1
    change ℓ - 1 + 1 ≤ coRank w i at hco
    omega
  have h_no_p_jump : ∀ i y : Fin n, coRank w i ≤ ℓ - 2 → ¬ coRank w y ≤ ℓ - 2 →
      i < y → ¬ p i < p y := by
    intro i y hi hy hiy hpy
    obtain ⟨z, hz, hyz, hpz⟩ := exists_right_ge_of_invFixingFun ℓ w hy
    have hpi : p i = w i := invFixingFun_apply_of_le ℓ w hi
    exact h_no_w_jump i z hi hz (lt_of_lt_of_le hiy hyz) (hpi ▸ lt_of_lt_of_le hpy hpz)
  have h_eq_F : ∀ i : Fin n, coRank w i ≤ ℓ - 2 → coRank p i = coRank w i := by
    intro i hi
    refine le_antisymm ?_ ?_
    · have hpos := one_le_coRank p i
      obtain ⟨e, he0, he_sm⟩ :=
        exists_inc_of_le_coRankFun p i (m := coRank p i) hpos le_rfl
      have h_in_F : ∀ r : Fin (coRank p i), coRank w (e r) ≤ ℓ - 2 := fun r ↦ by
        rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le r.val) : ⟨0, hpos⟩ ≤ r) with hr0 | hr0
        · rw [← hr0, he0]; exact hi
        · by_contra hnot
          have hir : i < e r := by
            have h := e.strictMono hr0; rw [he0] at h; exact h
          have hpir : p i < p (e r) := by
            have h := he_sm hr0; dsimp only at h; rw [he0] at h; exact h
          exact h_no_p_jump i (e r) hi hnot hir hpir
      have he_wsm : StrictMono (fun r ↦ w (e r)) := fun a b hab ↦ by
        dsimp only
        rw [← invFixingFun_apply_of_le ℓ w (h_in_F a),
          ← invFixingFun_apply_of_le ℓ w (h_in_F b)]
        exact he_sm hab
      exact le_coRankFun_of_inc w hpos e he0 he_wsm
    · have hpos := one_le_coRank w i
      obtain ⟨e, he0, he_sm⟩ :=
        exists_inc_of_le_coRankFun w i (m := coRank w i) hpos le_rfl
      have h_in_F : ∀ r : Fin (coRank w i), coRank w (e r) ≤ ℓ - 2 := fun r ↦ by
        rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le r.val) : ⟨0, hpos⟩ ≤ r) with hr0 | hr0
        · rw [← hr0, he0]; exact hi
        · by_contra hnot
          have hir : i < e r := by
            have h := e.strictMono hr0; rw [he0] at h; exact h
          have hwir : w i < w (e r) := by
            have h := he_sm hr0; dsimp only at h; rw [he0] at h; exact h
          exact h_no_w_jump i (e r) hi hnot hir hwir
      have he_psm : StrictMono (fun r ↦ p (e r)) := fun a b hab ↦ by
        dsimp only
        rw [invFixingFun_apply_of_le ℓ w (h_in_F a),
          invFixingFun_apply_of_le ℓ w (h_in_F b)]
        exact he_sm hab
      exact le_coRankFun_of_inc p hpos e he0 he_psm
  have h_ge_G : ∀ x : Fin n, ¬ coRank w x ≤ ℓ - 2 → ℓ - 1 ≤ coRank p x := by
    intro x hx
    obtain ⟨z, hz, hxz, hpz⟩ := exists_right_ge_of_invFixingFun ℓ w hx
    have hz1 : ℓ - 1 ≤ coRankFun w z := by dsimp [coRank] at hz; omega
    obtain ⟨y, hzy, hwy, hy_eq⟩ := exists_eq_coRankFun_of_le hℓ w z hz1
    have hy_le : coRank w y ≤ ℓ - 2 := by dsimp [coRank]; omega
    have hpy_eq : p y = w y := invFixingFun_apply_of_le ℓ w hy_le
    have hcoy : ℓ - 2 ≤ coRankFun p y := by
      change ℓ - 2 ≤ coRank p y
      rw [h_eq_F y hy_le]
      exact hy_eq.ge
    have hco := coRankFun_gt_of_lt p (lt_of_le_of_lt hxz hzy) (hpy_eq ▸ lt_of_le_of_lt hpz hwy)
      (by omega : 1 ≤ ℓ - 2) hcoy
    change ℓ - 2 + 1 ≤ coRank p x at hco
    omega
  have h_iff : ∀ i : Fin n, coRank p i ≤ ℓ - 2 ↔ coRank w i ≤ ℓ - 2 := fun i ↦ by
    by_cases hi : coRank w i ≤ ℓ - 2
    · rw [h_eq_F i hi]
    · have := h_ge_G i hi
      exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hi⟩
  have h_av : p ∈ Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega)) := by
    rw [avoids_increasingPerm_iff_coRankFun_le (by omega)]
    intro i
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨e, _, he_sm⟩ := exists_inc_of_le_coRankFun p i (m := ℓ) (by omega) (by omega)
    let e0 := e ⟨0, by omega⟩
    let e1 := e ⟨1, by omega⟩
    have h01 : e0 < e1 := e.strictMono (Fin.lt_def.mpr Nat.zero_lt_one)
    have hp01 : p e0 < p e1 := he_sm (Fin.lt_def.mpr Nat.zero_lt_one)
    have he1_F : coRank w e1 ≤ ℓ - 2 := by
      by_cases he0_F : coRank w e0 ≤ ℓ - 2
      · by_contra he1_nF
        exact h_no_p_jump e0 e1 he0_F he1_nF h01 hp01
      · by_contra he1_nF
        exact hp01.not_gt (invFixingFun_antitone ℓ w he0_F he1_nF h01)
    let f : Fin (ℓ - 1) ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun r ↦ e ⟨r.val + 1, by omega⟩)
        fun a b hab ↦ e.strictMono (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
    have hfp : StrictMono (fun r ↦ p (f r)) := fun a b hab ↦
      he_sm (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
    have hle1 : ℓ - 1 ≤ coRankFun p e1 := le_coRankFun_of_inc p (by omega) f rfl hfp
    have hco1 : coRank p e1 ≤ ℓ - 2 := (h_iff e1).mpr he1_F
    change ℓ - 1 ≤ coRank p e1 at hle1
    omega
  exact ⟨h_av, fun i ↦ ⟨h_iff i, fun hi ↦ ⟨h_eq_F i hi, invFixingFun_apply_of_le ℓ w hi⟩⟩⟩

private theorem invFixingFun_inj_on_avoids {n ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {w₁ w₂ : Equiv.Perm (Fin n)}
    (hw₁ : w₁ ∈ Equiv.Perm.avoidsFinset n (pattern213Tail ℓ (by omega)))
    (hw₂ : w₂ ∈ Equiv.Perm.avoidsFinset n (pattern213Tail ℓ (by omega)))
    (heq : invFixingFun ℓ w₁ = invFixingFun ℓ w₂) : w₁ = w₂ := by
  by_contra hne
  let diff := Finset.univ.filter fun i : Fin n ↦ w₁ i ≠ w₂ i
  have hdiff_ne : diff.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, w₁ i ≠ w₂ i := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let g := diff.max' hdiff_ne
  have hg_ne : w₁ g ≠ w₂ g := (Finset.mem_filter.mp (diff.max'_mem hdiff_ne)).2
  have h_gt_eq : ∀ j : Fin n, g < j → w₁ j = w₂ j := fun j hgj ↦ by
    by_contra hjne
    exact hgj.not_ge (diff.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩))
  obtain ⟨_, hP₁⟩ := invFixingFun_preserves_and_avoids hℓ w₁
  obtain ⟨_, hP₂⟩ := invFixingFun_preserves_and_avoids hℓ w₂
  have hF_iff : ∀ i : Fin n, coRank w₁ i ≤ ℓ - 2 ↔ coRank w₂ i ≤ ℓ - 2 := fun i ↦ by
    rw [← (hP₁ i).1, heq, (hP₂ i).1]
  have hg_G₁ : ¬ coRank w₁ g ≤ ℓ - 2 := fun hgF ↦ by
    have h1 := (hP₁ g).2 hgF
    have h2 := (hP₂ g).2 ((hF_iff g).mp hgF)
    exact hg_ne (h1.2.symm.trans ((congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ g) heq).trans h2.2))
  have hg_G₂ : ¬ coRank w₂ g ≤ ℓ - 2 := fun hgF ↦ hg_G₁ ((hF_iff g).mpr hgF)
  let G₁ := (coRankLeSet w₁ (ℓ - 2))ᶜ
  let G₂ := (coRankLeSet w₂ (ℓ - 2))ᶜ
  have hG₁₂ : G₁ = G₂ := by ext i; simp [G₁, G₂, hF_iff i]
  have hImg_eq : G₁.image w₁ = G₂.image w₂ := by
    rw [← image_compl_invFixingFun ℓ w₁, ← image_compl_invFixingFun ℓ w₂, heq]
    exact congrArg (Finset.image (invFixingFun ℓ w₂)) hG₁₂
  have h_step : ∀ (u₁ u₂ : Equiv.Perm (Fin n)),
      u₁ ∈ Equiv.Perm.avoidsFinset n (pattern213Tail ℓ (by omega)) →
      (∀ i : Fin n, coRank u₁ i ≤ ℓ - 2 ↔ coRank u₂ i ≤ ℓ - 2) →
      (∀ j : Fin n, g < j → u₁ j = u₂ j) →
      (coRankLeSet u₁ (ℓ - 2))ᶜ.image u₁ = (coRankLeSet u₂ (ℓ - 2))ᶜ.image u₂ →
      ¬ coRank u₁ g ≤ ℓ - 2 → ¬ coRank u₂ g ≤ ℓ - 2 →
      ¬ u₁ g < u₂ g := by
    intro u₁ u₂ hu₁ _ hu_gt hImg _ hg₂ hlt
    have hg_in₂ : u₂ g ∈ (coRankLeSet u₂ (ℓ - 2))ᶜ.image u₂ :=
      Finset.mem_image_of_mem u₂ (by rw [Finset.mem_compl, mem_coRankLeSet]; exact hg₂)
    rw [← hImg, Finset.mem_image] at hg_in₂
    obtain ⟨g', _, hgg'⟩ := hg_in₂
    have hg'_lt : g' < g := by
      rcases lt_trichotomy g' g with h | rfl | h
      · exact h
      · exact absurd (hgg'.symm ▸ hlt) (lt_irrefl _)
      · have heq' := hu_gt g' h
        rw [hgg'] at heq'
        exact absurd (u₂.injective heq'.symm) h.ne'
    have hg₂_co : ℓ - 1 ≤ coRankFun u₂ g := by dsimp [coRank] at hg₂; omega
    obtain ⟨y, hgy, huy, hy_co⟩ := exists_eq_coRankFun_of_le hℓ u₂ g hg₂_co
    have hy_co₁ : ℓ - 2 ≤ coRankFun u₁ y := by
      rw [coRankFun_congr_ge fun x hxy ↦ hu_gt x (hgy.trans_le hxy)]
      exact hy_co.ge
    obtain ⟨e, he0, he_sm⟩ := exists_inc_of_le_coRankFun u₁ y (m := ℓ - 2) (by omega) hy_co₁
    have hy_eq : u₁ y = u₂ y := hu_gt y hgy
    have he_lt : g < e ⟨0, by omega⟩ := by rw [he0]; exact hgy
    have hg'_lt_e : u₁ g' < u₁ (e ⟨0, by omega⟩) := by
      rw [hgg', he0, hy_eq]; exact huy
    exact (avoids_pattern213Tail_iff hℓ u₁).mp hu₁ g' g e hg'_lt he_lt he_sm
      ⟨hgg'.symm ▸ hlt, hg'_lt_e⟩
  rcases lt_or_gt_of_ne hg_ne with hlt | hgt
  · exact h_step w₁ w₂ hw₁ hF_iff h_gt_eq hImg_eq hg_G₁ hg_G₂ hlt
  · exact h_step w₂ w₁ hw₂ (fun i ↦ (hF_iff i).symm) (fun j hj ↦ (h_gt_eq j hj).symm)
      hImg_eq.symm hg_G₂ hg_G₁ hgt

private structure FwdState (n : ℕ) where
  fn : Fin n → Fin n
  rem : Finset (Fin n)

private noncomputable def fwdStep {n : ℕ} (p : Equiv.Perm (Fin n)) (ℓ : ℕ)
    (d : ℕ) (s : FwdState n) : FwdState n :=
  if hd : d < n then
    let k : Fin n := ⟨n - 1 - d, by omega⟩
    let F := coRankLeSet p (ℓ - 2)
    if hk : k ∈ F then ⟨Function.update s.fn k (p k), s.rem⟩
    else
      let cands := s.rem.filter fun v ↦
        ∃ j : Fin n, k < j ∧ ℓ - 2 ≤ coRankFun s.fn j ∧ v < s.fn j
      if hc : cands.Nonempty then
        let v := cands.max' hc
        ⟨Function.update s.fn k v, s.rem.erase v⟩
      else s
  else s

private noncomputable def fwdRun {n : ℕ} (p : Equiv.Perm (Fin n)) (ℓ : ℕ) : ℕ → FwdState n
  | 0 => ⟨id, (coRankLeSet p (ℓ - 2))ᶜ.image p⟩
  | d + 1 => fwdStep p ℓ d (fwdRun p ℓ d)

private theorem fwdRun_fn_eq_of_ge {n : ℕ} (p : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    ∀ {d d' : ℕ}, d ≤ d' → ∀ j : Fin n, n - d ≤ j.val →
      (fwdRun p ℓ d').fn j = (fwdRun p ℓ d).fn j := by
  intro d d' hdd'
  induction hdd' with
  | refl => intro _ _; rfl
  | @step m hm ih =>
    have hdm : d ≤ m := hm
    intro j hj
    rw [← ih j hj]
    dsimp [fwdRun, fwdStep]
    by_cases hmn : m < n
    · rw [dite_eq_left hmn]
      have hne : j ≠ ⟨n - 1 - m, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      split_ifs with hk hc
      · exact Function.update_of_ne hne _ _
      · exact Function.update_of_ne hne _ _
      · rfl
    · rw [dite_eq_right hmn]

private theorem fwdRun_rem_subset {n : ℕ} (p : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    ∀ {d d' : ℕ}, d ≤ d' → (fwdRun p ℓ d').rem ⊆ (fwdRun p ℓ d).rem := by
  intro d d' hdd'
  induction hdd' with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    refine Finset.Subset.trans ?_ ih
    dsimp [fwdRun, fwdStep]
    split_ifs <;> first | exact Finset.Subset.rfl | exact Finset.erase_subset _ _

private theorem fwdRun_invariant {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (p : Equiv.Perm (Fin n))
    (hp : p ∈ Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega))) :
    ∀ d : ℕ, d ≤ n →
      let s := fwdRun p ℓ d
      let F := coRankLeSet p (ℓ - 2)
      let G := Fᶜ
      let V := G.image p
      (∀ j : Fin n, n - d ≤ j.val → j ∈ F → s.fn j = p j ∧ coRankFun s.fn j = coRank p j) ∧
      (∀ j : Fin n, n - d ≤ j.val → j ∈ G →
        s.fn j ∈ V ∧ s.fn j ∉ s.rem ∧ ℓ - 1 ≤ coRankFun s.fn j) ∧
      (∀ g₁ ∈ G, n - d ≤ g₁.val → ∀ g₂ ∈ G, n - d ≤ g₂.val → s.fn g₁ = s.fn g₂ → g₁ = g₂) ∧
      (∃ σ : Fin n → Fin n,
        (∀ g ∈ G, g.val < n - d → σ g ∈ s.rem ∧
          ∃ y : Fin n, g < y ∧ y ∈ F ∧ ℓ - 2 ≤ coRank p y ∧ σ g < p y) ∧
        (∀ v ∈ s.rem, ∃ g ∈ G, g.val < n - d ∧ σ g = v) ∧
        (∀ g₁ ∈ G, g₁.val < n - d → ∀ g₂ ∈ G, g₂.val < n - d → σ g₁ = σ g₂ → g₁ = g₂)) := by
  have hp_le := (avoids_increasingPerm_iff_coRankFun_le (by omega) p).mp hp
  intro d hd
  induction d with
  | zero =>
    dsimp only
    refine ⟨fun j hj _ ↦ by omega, fun j hj _ ↦ by omega, fun g₁ _ hg₁ _ _ _ ↦ by omega, ?_⟩
    refine ⟨p, fun g hg _ ↦ ?_, fun v hv ↦ ?_, fun _ _ _ _ _ _ h ↦ p.injective h⟩
    · refine ⟨Finset.mem_image_of_mem p hg, ?_⟩
      have hg_co : ℓ - 1 ≤ coRankFun p g := by
        have hnot : ¬ coRank p g ≤ ℓ - 2 := fun h ↦
          absurd ((mem_coRankLeSet p (ℓ - 2) g).mpr h) (Finset.mem_compl.mp hg)
        dsimp [coRank] at hnot; omega
      obtain ⟨y, hgy, hpy, hy_co⟩ := exists_eq_coRankFun_of_le hℓ p g hg_co
      exact ⟨y, hgy, by rw [mem_coRankLeSet]; dsimp [coRank]; omega,
        by dsimp [coRank]; omega, hpy⟩
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨g, hg, g.isLt, rfl⟩
  | succ d ih =>
    have hdn : d ≤ n := Nat.le_of_succ_le hd
    obtain ⟨ihF, ihG, ihInj, σ, hσ1, hσ2, hσ3⟩ := ih hdn
    let s := fwdRun p ℓ d
    let F := coRankLeSet p (ℓ - 2)
    let G := Fᶜ
    let V := G.image p
    let k : Fin n := ⟨n - 1 - d, by omega⟩
    have hnd : n - (d + 1) = k.val := by dsimp [k]; omega
    have h_gt_fn : ∀ fn' : Fin n → Fin n, (∀ j : Fin n, k < j → fn' j = s.fn j) →
        ∀ j : Fin n, k < j → coRankFun fn' j = coRankFun s.fn j := fun fn' hfn j hkj ↦
      coRankFun_congr_ge fun x hjk ↦ hfn x (hkj.trans_le hjk)
    by_cases hkF : k ∈ F
    · have hs' : fwdRun p ℓ (d + 1) = ⟨Function.update s.fn k (p k), s.rem⟩ := by
        dsimp only [fwdRun, fwdStep]
        rw [dite_eq_left (by omega : d < n), dite_eq_left hkF]
      have hfn_gt : ∀ j : Fin n, k < j → (fwdRun p ℓ (d + 1)).fn j = s.fn j := fun j hkj ↦ by
        rw [hs']; exact Function.update_of_ne hkj.ne' _ _
      have hfn_k : (fwdRun p ℓ (d + 1)).fn k = p k := by
        rw [hs']; exact Function.update_self k (p k) s.fn
      refine ⟨fun j hj hjF ↦ ?_, fun j hj hjG ↦ ?_, fun g₁ hg₁ h1 g₂ hg₂ h2 heq ↦ ?_, ?_⟩
      · rw [hnd] at hj
        rcases eq_or_lt_of_le (Fin.le_def.mpr hj) with rfl | hkj
        · refine ⟨hfn_k, le_antisymm ?_ ?_⟩
          · have hpos := one_le_coRankFun (fwdRun p ℓ (d + 1)).fn k
            obtain ⟨e, he0, he_sm⟩ :=
              exists_inc_of_le_coRankFun (fwdRun p ℓ (d + 1)).fn k (m := _) hpos le_rfl
            have h_in_F : ∀ r, e r ∈ F := fun r ↦ by
              rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le r.val) : ⟨0, hpos⟩ ≤ r) with
                hr0 | hr0
              · rw [← hr0, he0]; exact hkF
              · by_contra hrG
                have hkr : k < e r := by
                  have h := e.strictMono hr0; rw [he0] at h; exact h
                have hge_d : n - d ≤ (e r).val := by dsimp [k] at hkr; have := hkr; omega
                have hco_r : ℓ - 1 ≤ coRankFun s.fn (e r) :=
                  (ihG (e r) hge_d (Finset.mem_compl.mpr hrG)).2.2
                obtain ⟨y, hry, hsy, hy_co⟩ := exists_eq_coRankFun_of_le hℓ s.fn (e r) hco_r
                have hy_ge : n - d ≤ y.val := by have := hry; omega
                have hyF : y ∈ F := by
                  by_contra hyG
                  have hco_y := (ihG y hy_ge (Finset.mem_compl.mpr hyG)).2.2
                  change ℓ - 1 ≤ coRankFun s.fn y at hco_y
                  omega
                have hpy := (ihF y hy_ge hyF).1
                have hco_py := (ihF y hy_ge hyF).2
                have hpk_lt : p k < p y := by
                  have hkr' : (fwdRun p ℓ (d + 1)).fn k < (fwdRun p ℓ (d + 1)).fn (e r) := by
                    have h := he_sm hr0; dsimp only at h; rw [he0] at h; exact h
                  rw [hfn_k, hfn_gt (e r) hkr] at hkr'
                  exact hkr'.trans (hpy ▸ hsy)
                have hk_co := coRankFun_gt_of_lt p (hkr.trans hry) hpk_lt (by omega)
                  (hco_py ▸ hy_co.ge)
                have hk_le : coRank p k ≤ ℓ - 2 := (mem_coRankLeSet p (ℓ - 2) k).mp hkF
                change ℓ - 2 + 1 ≤ coRank p k at hk_co
                omega
            have he_psm : StrictMono (fun r ↦ p (e r)) := fun a b hab ↦ by
              have ha := e.monotone (Fin.le_def.mpr (Nat.zero_le a.val) : ⟨0, hpos⟩ ≤ a)
              have hb := e.monotone (Fin.le_def.mpr (Nat.zero_le b.val) : ⟨0, hpos⟩ ≤ b)
              rw [he0] at ha hb
              have hfa : (fwdRun p ℓ (d + 1)).fn (e a) = p (e a) := by
                rcases eq_or_lt_of_le ha with hka | hka
                · rw [← hka]; exact hfn_k
                · rw [hfn_gt _ hka]; exact (ihF _ (by dsimp [k] at hka; omega) (h_in_F a)).1
              have hfb : (fwdRun p ℓ (d + 1)).fn (e b) = p (e b) := by
                rcases eq_or_lt_of_le hb with hkb | hkb
                · rw [← hkb]; exact hfn_k
                · rw [hfn_gt _ hkb]; exact (ihF _ (by dsimp [k] at hkb; omega) (h_in_F b)).1
              dsimp only; rw [← hfa, ← hfb]; exact he_sm hab
            exact le_coRankFun_of_inc p hpos e he0 he_psm
          · have hpos := one_le_coRank p k
            obtain ⟨e, he0, he_sm⟩ := exists_inc_of_le_coRankFun p k (m := coRank p k) hpos le_rfl
            have h_in_F : ∀ r, e r ∈ F := fun r ↦ by
              rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le r.val) : ⟨0, hpos⟩ ≤ r) with
                hr0 | hr0
              · rw [← hr0, he0]; exact hkF
              · by_contra hrG
                have hkr : k < e r := by
                  have h := e.strictMono hr0; rw [he0] at h; exact h
                have hpr : p k < p (e r) := by
                  have h := he_sm hr0; dsimp only at h; rw [he0] at h; exact h
                have hco_r : ℓ - 1 ≤ coRankFun p (e r) := by
                  have hnot : ¬ coRank p (e r) ≤ ℓ - 2 := fun h ↦
                    hrG ((mem_coRankLeSet p (ℓ - 2) (e r)).mpr h)
                  dsimp [coRank] at hnot; omega
                have hk_co := coRankFun_gt_of_lt p hkr hpr (by omega) hco_r
                have := hp_le k; omega
            have he_fsm : StrictMono (fun r ↦ (fwdRun p ℓ (d + 1)).fn (e r)) := fun a b hab ↦ by
              have ha := e.monotone (Fin.le_def.mpr (Nat.zero_le a.val) : ⟨0, hpos⟩ ≤ a)
              have hb := e.monotone (Fin.le_def.mpr (Nat.zero_le b.val) : ⟨0, hpos⟩ ≤ b)
              rw [he0] at ha hb
              have hfa : (fwdRun p ℓ (d + 1)).fn (e a) = p (e a) := by
                rcases eq_or_lt_of_le ha with hka | hka
                · rw [← hka]; exact hfn_k
                · rw [hfn_gt _ hka]; exact (ihF _ (by dsimp [k] at hka; omega) (h_in_F a)).1
              have hfb : (fwdRun p ℓ (d + 1)).fn (e b) = p (e b) := by
                rcases eq_or_lt_of_le hb with hkb | hkb
                · rw [← hkb]; exact hfn_k
                · rw [hfn_gt _ hkb]; exact (ihF _ (by dsimp [k] at hkb; omega) (h_in_F b)).1
              dsimp only; rw [hfa, hfb]; exact he_sm hab
            exact le_coRankFun_of_inc (fwdRun p ℓ (d + 1)).fn hpos e he0 he_fsm
        · have hge : n - d ≤ j.val := by dsimp [k] at hkj; have := hkj; omega
          rw [hfn_gt j hkj, h_gt_fn _ hfn_gt j hkj]
          exact ihF j hge hjF
      · rw [hnd] at hj
        rcases eq_or_lt_of_le (Fin.le_def.mpr hj) with rfl | hkj
        · exact absurd hkF (Finset.mem_compl.mp hjG)
        · have hge : n - d ≤ j.val := by dsimp [k] at hkj; have := hkj; omega
          rw [hfn_gt j hkj, h_gt_fn _ hfn_gt j hkj, hs']
          exact ihG j hge hjG
      · rw [hnd] at h1 h2
        rcases eq_or_lt_of_le (Fin.le_def.mpr h1) with rfl | hkg₁
        · exact absurd hkF (Finset.mem_compl.mp hg₁)
        rcases eq_or_lt_of_le (Fin.le_def.mpr h2) with rfl | hkg₂
        · exact absurd hkF (Finset.mem_compl.mp hg₂)
        rw [hfn_gt g₁ hkg₁, hfn_gt g₂ hkg₂] at heq
        exact ihInj g₁ hg₁ (by dsimp [k] at hkg₁; have := hkg₁; omega)
          g₂ hg₂ (by dsimp [k] at hkg₂; have := hkg₂; omega) heq
      · refine ⟨σ, fun g hg hlt ↦ ?_, fun v hv ↦ ?_, fun g₁ hg₁ h1 g₂ hg₂ h2 ↦ ?_⟩
        · rw [hs']; exact hσ1 g hg (by omega)
        · rw [hs'] at hv
          obtain ⟨g, hg, hlt, rfl⟩ := hσ2 v hv
          have hne_k : g ≠ k := fun h ↦ absurd (h ▸ hkF) (Finset.mem_compl.mp hg)
          have hval : g.val ≠ k.val := fun h ↦ hne_k (Fin.ext h)
          have hlt' : g.val < n - (d + 1) := by dsimp [k] at hval; omega
          exact ⟨g, hg, hlt', rfl⟩
        · exact hσ3 g₁ hg₁ (by omega) g₂ hg₂ (by omega)
    · have hkG : k ∈ G := Finset.mem_compl.mpr hkF
      obtain ⟨hk_rem, y₀, hky₀, hy₀F, hy₀_co, hk_lt⟩ := hσ1 k hkG (by dsimp [k]; omega)
      have hy₀_ge : n - d ≤ y₀.val := by dsimp [k] at hky₀; have := hky₀; omega
      have hy₀_fn := (ihF y₀ hy₀_ge hy₀F).1
      have hy₀_co_fn := (ihF y₀ hy₀_ge hy₀F).2
      let cands := s.rem.filter fun v ↦
        ∃ j : Fin n, k < j ∧ ℓ - 2 ≤ coRankFun s.fn j ∧ v < s.fn j
      have hc : cands.Nonempty := by
        refine ⟨σ k, Finset.mem_filter.mpr ⟨hk_rem, y₀, hky₀, ?_, ?_⟩⟩
        · rw [hy₀_co_fn]; exact hy₀_co
        · rw [hy₀_fn]; exact hk_lt
      let v := cands.max' hc
      have hs' : fwdRun p ℓ (d + 1) = ⟨Function.update s.fn k v, s.rem.erase v⟩ := by
        dsimp only [fwdRun, fwdStep]
        rw [dite_eq_left (by omega : d < n), dite_eq_right hkF]
        change (if hc' : _ then _ else _) = _
        rw [dite_eq_left hc]
      have hv_mem : v ∈ cands := cands.max'_mem hc
      have hv_rem : v ∈ s.rem := (Finset.mem_filter.mp hv_mem).1
      obtain ⟨j₀, hkj₀, hj₀_co, hvj₀⟩ := (Finset.mem_filter.mp hv_mem).2
      have hfn_gt : ∀ j : Fin n, k < j → (fwdRun p ℓ (d + 1)).fn j = s.fn j := fun j hkj ↦ by
        rw [hs']; exact Function.update_of_ne hkj.ne' _ _
      have hfn_k : (fwdRun p ℓ (d + 1)).fn k = v := by
        rw [hs']; exact Function.update_self k v s.fn
      obtain ⟨g_star, hg_star_G, hg_star_lt, hσg_star⟩ := hσ2 v hv_rem
      have hv_V : v ∈ V := fwdRun_rem_subset p ℓ (Nat.zero_le d) hv_rem
      let σ' : Fin n → Fin n :=
        if g_star = k then σ else Function.update σ g_star (σ k)
      refine ⟨fun j hj hjF ↦ ?_, fun j hj hjG ↦ ?_, fun g₁ hg₁ h1 g₂ hg₂ h2 heq ↦ ?_, ?_⟩
      · rw [hnd] at hj
        rcases eq_or_lt_of_le (Fin.le_def.mpr hj) with rfl | hkj
        · exact absurd hjF hkF
        · have hge : n - d ≤ j.val := by dsimp [k] at hkj; have := hkj; omega
          rw [hfn_gt j hkj, h_gt_fn _ hfn_gt j hkj]
          exact ihF j hge hjF
      · rw [hnd] at hj
        rcases eq_or_lt_of_le (Fin.le_def.mpr hj) with rfl | hkj
        · refine ⟨?_, ?_, ?_⟩
          · rw [hfn_k]; exact hv_V
          · rw [hfn_k, hs']; exact Finset.notMem_erase v s.rem
          · have hj₀_co' : ℓ - 2 ≤ coRankFun (fwdRun p ℓ (d + 1)).fn j₀ := by
              rw [h_gt_fn _ hfn_gt j₀ hkj₀]; exact hj₀_co
            have hco := coRankFun_gt_of_lt (fwdRun p ℓ (d + 1)).fn hkj₀
              (by rw [hfn_k, hfn_gt j₀ hkj₀]; exact hvj₀) (by omega) hj₀_co'
            omega
        · have hge : n - d ≤ j.val := by dsimp [k] at hkj; have := hkj; omega
          obtain ⟨h1, h2, h3⟩ := ihG j hge hjG
          refine ⟨?_, ?_, ?_⟩
          · rw [hfn_gt j hkj]; exact h1
          · rw [hfn_gt j hkj, hs']; exact fun hm ↦ h2 (Finset.mem_erase.mp hm).2
          · rw [h_gt_fn _ hfn_gt j hkj]; exact h3
      · rw [hnd] at h1 h2
        rcases eq_or_lt_of_le (Fin.le_def.mpr h1) with rfl | hkg₁ <;>
          rcases eq_or_lt_of_le (Fin.le_def.mpr h2) with rfl | hkg₂
        · rfl
        · exfalso
          have hmem : (fwdRun p ℓ (d + 1)).fn g₂ ∈ s.rem := by rw [← heq, hfn_k]; exact hv_rem
          rw [hfn_gt g₂ hkg₂] at hmem
          exact (ihG g₂ (by dsimp [k] at hkg₂; have := hkg₂; omega) hg₂).2.1 hmem
        · exfalso
          have hmem : (fwdRun p ℓ (d + 1)).fn g₁ ∈ s.rem := by rw [heq, hfn_k]; exact hv_rem
          rw [hfn_gt g₁ hkg₁] at hmem
          exact (ihG g₁ (by dsimp [k] at hkg₁; have := hkg₁; omega) hg₁).2.1 hmem
        · rw [hfn_gt g₁ hkg₁, hfn_gt g₂ hkg₂] at heq
          exact ihInj g₁ hg₁ (by dsimp [k] at hkg₁; have := hkg₁; omega)
            g₂ hg₂ (by dsimp [k] at hkg₂; have := hkg₂; omega) heq
      · refine ⟨σ', fun g hg hlt ↦ ?_, fun u hu ↦ ?_, fun g₁ hg₁ h1 g₂ hg₂ h2 heq ↦ ?_⟩
        · have hne_k : g ≠ k := fun h ↦ by rw [h] at hlt; omega
          have hlt_d : g.val < n - d := by omega
          by_cases hgk : g_star = k
          · have hσ'_eq : σ' g = σ g := by simp [σ', hgk]
            rw [hσ'_eq]
            obtain ⟨hrem, y, hgy, hyF, hyco, hltp⟩ := hσ1 g hg hlt_d
            have hne_v : σ g ≠ v := fun heqv ↦
              hne_k (hσ3 g hg hlt_d k hkG (by dsimp [k]; omega) (heqv.trans hσg_star.symm |>.trans
                (congrArg σ hgk)))
            rw [hs']
            exact ⟨Finset.mem_erase.mpr ⟨hne_v, hrem⟩, y, hgy, hyF, hyco, hltp⟩
          · by_cases hgg : g = g_star
            · have hσ'_eq : σ' g = σ k := by simp [σ', hgk, hgg]
              rw [hσ'_eq]
              have hne_v : σ k ≠ v := fun heqv ↦
                hgk (hσ3 k hkG (by dsimp [k]; omega) g_star hg_star_G hg_star_lt
                  (heqv.trans hσg_star.symm)).symm
              obtain ⟨_, y, hgy, hyF, hyco, hltp⟩ := hσ1 g_star hg_star_G hg_star_lt
              have hle_v : σ k ≤ v := cands.le_max' (σ k) (Finset.mem_filter.mpr ⟨hk_rem, y₀, hky₀,
                by rw [hy₀_co_fn]; exact hy₀_co, by rw [hy₀_fn]; exact hk_lt⟩)
              rw [hs', hgg]
              exact ⟨Finset.mem_erase.mpr ⟨hne_v, hk_rem⟩, y, hgy, hyF, hyco,
                lt_of_le_of_lt (hle_v.trans_eq hσg_star.symm) hltp⟩
            · have hσ'_eq : σ' g = σ g := by simp [σ', hgk, Function.update_of_ne hgg]
              rw [hσ'_eq]
              obtain ⟨hrem, y, hgy, hyF, hyco, hltp⟩ := hσ1 g hg hlt_d
              have hne_v : σ g ≠ v := fun heqv ↦
                hgg (hσ3 g hg hlt_d g_star hg_star_G hg_star_lt (heqv.trans hσg_star.symm))
              rw [hs']
              exact ⟨Finset.mem_erase.mpr ⟨hne_v, hrem⟩, y, hgy, hyF, hyco, hltp⟩
        · rw [hs'] at hu
          obtain ⟨hu_ne, hu_rem⟩ := Finset.mem_erase.mp hu
          obtain ⟨g, hg, hlt, rfl⟩ := hσ2 u hu_rem
          have hne_g : g ≠ g_star := fun h ↦ hu_ne (h ▸ hσg_star)
          by_cases hgk : g_star = k
          · have hne_k : g ≠ k := hgk ▸ hne_g
            have hval : g.val ≠ k.val := fun h ↦ hne_k (Fin.ext h)
            exact ⟨g, hg, by dsimp [k] at hval ⊢; omega, by simp [σ', hgk]⟩
          · by_cases hgk' : g = k
            · have hval : g_star.val ≠ k.val := fun h ↦ hgk (Fin.ext h)
              have hlt' : g_star.val < n - (d + 1) := by dsimp [k] at hval ⊢; omega
              exact ⟨g_star, hg_star_G, hlt', by simp [σ', hgk, hgk']⟩
            · have hval : g.val ≠ k.val := fun h ↦ hgk' (Fin.ext h)
              exact ⟨g, hg, by dsimp [k] at hval ⊢; omega,
                by simp [σ', hgk, Function.update_of_ne hne_g]⟩
        · by_cases hgk : g_star = k
          · have hσ'_eq : ∀ g, σ' g = σ g := fun g ↦ by simp [σ', hgk]
            rw [hσ'_eq g₁, hσ'_eq g₂] at heq
            exact hσ3 g₁ hg₁ (by omega) g₂ hg₂ (by omega) heq
          · have hne1 : g₁ ≠ k := fun h ↦ by rw [h] at h1; omega
            have hne2 : g₂ ≠ k := fun h ↦ by rw [h] at h2; omega
            by_cases hg1 : g₁ = g_star <;> by_cases hg2 : g₂ = g_star
            · exact hg1.trans hg2.symm
            · have heq' : σ k = σ g₂ := by
                simpa [σ', hgk, hg1, Function.update_of_ne hg2] using heq
              exact absurd (hσ3 k hkG (by dsimp [k]; omega) g₂ hg₂ (by omega) heq') hne2.symm
            · have heq' : σ g₁ = σ k := by
                simpa [σ', hgk, hg2, Function.update_of_ne hg1] using heq
              exact absurd (hσ3 g₁ hg₁ (by omega) k hkG (by dsimp [k]; omega) heq') hne1
            · have heq' : σ g₁ = σ g₂ := by
                simpa [σ', hgk, Function.update_of_ne hg1, Function.update_of_ne hg2] using heq
              exact hσ3 g₁ hg₁ (by omega) g₂ hg₂ (by omega) heq'

private noncomputable def fwdFixingPerm {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (p : Equiv.Perm (Fin n))
    (hp : p ∈ Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega))) :
    Equiv.Perm (Fin n) :=
  let hinv := fwdRun_invariant hℓ p hp n le_rfl
  let F := coRankLeSet p (ℓ - 2)
  have hF := hinv.1
  have hG := hinv.2.1
  have hInj := hinv.2.2.1
  have hinj : Function.Injective (fwdRun p ℓ n).fn := fun i j hij ↦ by
    have h0i : n - n ≤ i.val := Nat.sub_self n ▸ Nat.zero_le _
    have h0j : n - n ≤ j.val := Nat.sub_self n ▸ Nat.zero_le _
    by_cases hi : i ∈ F <;> by_cases hj : j ∈ F
    · rw [(hF i h0i hi).1, (hF j h0j hj).1] at hij
      exact p.injective hij
    · have hjG : j ∈ Fᶜ := Finset.mem_compl.mpr hj
      have hjV : (fwdRun p ℓ n).fn j ∈ Fᶜ.image p := (hG j h0j hjG).1
      rw [← hij, (hF i h0i hi).1] at hjV
      obtain ⟨z, hzG, hzp⟩ := Finset.mem_image.mp hjV
      exact absurd (p.injective hzp ▸ hi) (Finset.mem_compl.mp hzG)
    · have hiG : i ∈ Fᶜ := Finset.mem_compl.mpr hi
      have hiV : (fwdRun p ℓ n).fn i ∈ Fᶜ.image p := (hG i h0i hiG).1
      rw [hij, (hF j h0j hj).1] at hiV
      obtain ⟨z, hzG, hzp⟩ := Finset.mem_image.mp hiV
      exact absurd (p.injective hzp ▸ hj) (Finset.mem_compl.mp hzG)
    · exact hInj i (Finset.mem_compl.mpr hi) h0i j (Finset.mem_compl.mpr hj) h0j hij
  Equiv.ofBijective (fwdRun p ℓ n).fn (Finite.injective_iff_bijective.mp hinj)

private theorem fwdFixingPerm_avoids {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (p : Equiv.Perm (Fin n))
    (hp : p ∈ Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega))) :
    fwdFixingPerm hℓ p hp ∈ Equiv.Perm.avoidsFinset n (pattern213Tail ℓ (by omega)) := by
  let w := fwdFixingPerm hℓ p hp
  have hw_fn : ∀ x : Fin n, w x = (fwdRun p ℓ n).fn x := fun _ ↦ rfl
  have hinv := fwdRun_invariant hℓ p hp n le_rfl
  rw [avoids_pattern213Tail_iff hℓ]
  intro a b e hab hbe hsm ⟨hba, hae⟩
  let d := n - 1 - b.val
  have hdn : d < n := by omega
  have hb_eq : b = ⟨n - 1 - d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
  have hnd : n - d = b.val + 1 := by dsimp [d]; omega
  have hbG : ¬ coRank p b ≤ ℓ - 2 := by
    intro hbF
    have hco_e : ℓ - 2 ≤ coRankFun w (e ⟨0, by omega⟩) :=
      le_coRankFun_of_inc w (by omega) e rfl hsm
    have hco_b := coRankFun_gt_of_lt w hbe (hba.trans hae) (by omega) hco_e
    have hco_eq := (hinv.1 b (Nat.sub_self n ▸ Nat.zero_le _)
      ((mem_coRankLeSet p (ℓ - 2) b).mpr hbF)).2
    change coRankFun w b = coRank p b at hco_eq
    change ℓ - 2 + 1 ≤ coRankFun w b at hco_b
    omega
  have haG : ¬ coRank p a ≤ ℓ - 2 := by
    intro haF
    have hco_e : ℓ - 2 ≤ coRankFun w (e ⟨0, by omega⟩) :=
      le_coRankFun_of_inc w (by omega) e rfl hsm
    have hco_a := coRankFun_gt_of_lt w (hab.trans hbe) hae (by omega) hco_e
    have hco_eq := (hinv.1 a (Nat.sub_self n ▸ Nat.zero_le _)
      ((mem_coRankLeSet p (ℓ - 2) a).mpr haF)).2
    change coRankFun w a = coRank p a at hco_eq
    change ℓ - 2 + 1 ≤ coRankFun w a at hco_a
    omega
  let d' := n - 1 - a.val
  have hdd' : d ≤ d' := by dsimp [d, d']; have := Fin.lt_def.mp hab; omega
  have hwa_rem' : w a ∈ (fwdRun p ℓ d').rem := by
    have hinv_d' := fwdRun_invariant hℓ p hp d' (by dsimp [d']; omega)
    have h_step : w a = (fwdRun p ℓ (d' + 1)).fn a := by
      rw [hw_fn a]
      exact fwdRun_fn_eq_of_ge p ℓ (by omega : d' + 1 ≤ n) a (by dsimp [d']; omega)
    have ha_eq : a = ⟨n - 1 - d', by omega⟩ := Fin.ext (by dsimp [d']; omega)
    have hrun : fwdRun p ℓ (d' + 1) = fwdStep p ℓ d' (fwdRun p ℓ d') := rfl
    have haF : a ∉ coRankLeSet p (ℓ - 2) := fun h ↦ haG ((mem_coRankLeSet p (ℓ - 2) a).mp h)
    have hrem_a := (hinv_d'.2.2.2.choose_spec.1 a (Finset.mem_compl.mpr haF)
      (by dsimp [d']; omega)).1
    dsimp only [fwdStep] at hrun
    rw [dite_eq_left (by dsimp [d']; omega : d' < n),
      dite_eq_right (by rw [← ha_eq]; exact haF)] at hrun
    split_ifs at hrun with hc
    · rw [h_step, hrun]
      dsimp only
      rw [Function.update_apply, ite_eq_left ha_eq]
      exact (Finset.mem_filter.mp (Finset.max'_mem _ hc)).1
    · exfalso
      obtain ⟨_, y, hay, hyF, hyco, hlt⟩ :=
        hinv_d'.2.2.2.choose_spec.1 a (Finset.mem_compl.mpr haF) (by dsimp [d']; omega)
      have hiy := hinv_d'.1 y (by dsimp [d'] at hay ⊢; have := Fin.lt_def.mp hay; omega) hyF
      exact hc ⟨_, Finset.mem_filter.mpr ⟨hrem_a, y, ha_eq ▸ hay, by rw [hiy.2]; exact hyco,
        by rw [hiy.1]; exact hlt⟩⟩
  have hwa_rem : w a ∈ (fwdRun p ℓ d).rem := fwdRun_rem_subset p ℓ hdd' hwa_rem'
  have he0_ge : n - d ≤ (e ⟨0, by omega⟩).val := by
    rw [hnd]; have := Fin.lt_def.mp hbe; omega
  have he0_fn : (fwdRun p ℓ d).fn (e ⟨0, by omega⟩) = w (e ⟨0, by omega⟩) :=
    (fwdRun_fn_eq_of_ge p ℓ hdn.le (e ⟨0, by omega⟩) he0_ge).symm
  have he0_co : coRankFun (fwdRun p ℓ d).fn (e ⟨0, by omega⟩) = coRankFun w (e ⟨0, by omega⟩) :=
    coRankFun_congr_ge fun x hx ↦
      (fwdRun_fn_eq_of_ge p ℓ hdn.le x (he0_ge.trans (Fin.le_def.mp hx))).symm
  have hco_e : ℓ - 2 ≤ coRankFun w (e ⟨0, by omega⟩) :=
    le_coRankFun_of_inc w (by omega) e rfl hsm
  have hb_step : w b = (fwdRun p ℓ (d + 1)).fn b := by
    rw [hw_fn b]
    exact fwdRun_fn_eq_of_ge p ℓ (by omega : d + 1 ≤ n) b (by omega)
  have hrun_b : fwdRun p ℓ (d + 1) = fwdStep p ℓ d (fwdRun p ℓ d) := rfl
  have hbF : b ∉ coRankLeSet p (ℓ - 2) := fun h ↦ hbG ((mem_coRankLeSet p (ℓ - 2) b).mp h)
  dsimp only [fwdStep] at hrun_b
  rw [dite_eq_left hdn, dite_eq_right (by rw [← hb_eq]; exact hbF)] at hrun_b
  have hae' : w a < w (e ⟨0, by omega⟩) := hae
  split_ifs at hrun_b with hcb
  · have hmem : w a ∈ (fwdRun p ℓ d).rem.filter fun v ↦
        ∃ j : Fin n, ⟨n - 1 - d, by omega⟩ < j ∧ ℓ - 2 ≤ coRankFun (fwdRun p ℓ d).fn j ∧
          v < (fwdRun p ℓ d).fn j :=
      Finset.mem_filter.mpr ⟨hwa_rem, e ⟨0, by omega⟩, hb_eq ▸ hbe,
        by rw [he0_co]; exact hco_e, by rw [he0_fn]; exact hae'⟩
    have hle : w a ≤ w b := by
      rw [hb_step, hrun_b]
      dsimp only
      rw [Function.update_apply, ite_eq_left hb_eq]
      exact Finset.le_max' _ _ hmem
    exact hba.not_ge hle
  · exact absurd ⟨e ⟨0, by omega⟩, hb_eq ▸ hbe, by rw [he0_co]; exact hco_e,
      by rw [he0_fn]; exact hae'⟩ (fun h ↦ hcb ⟨w a, Finset.mem_filter.mpr ⟨hwa_rem, h⟩⟩)

private theorem invFixingFun_fwdFixingPerm {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (p : Equiv.Perm (Fin n))
    (hp : p ∈ Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega))) :
    invFixingFun ℓ (fwdFixingPerm hℓ p hp) = p := by
  let w := fwdFixingPerm hℓ p hp
  have hinv := fwdRun_invariant hℓ p hp n le_rfl
  have hp_le := (avoids_increasingPerm_iff_coRankFun_le (by omega) p).mp hp
  have hco_iff : ∀ i : Fin n, coRank w i ≤ ℓ - 2 ↔ coRank p i ≤ ℓ - 2 := fun i ↦ by
    have h0i : n - n ≤ i.val := Nat.sub_self n ▸ Nat.zero_le _
    by_cases hi : coRank p i ≤ ℓ - 2
    · have hiF : i ∈ coRankLeSet p (ℓ - 2) := (mem_coRankLeSet p (ℓ - 2) i).mpr hi
      have heq := (hinv.1 i h0i hiF).2
      change coRank w i = coRank p i at heq
      rw [heq]
    · have hiG : i ∈ (coRankLeSet p (ℓ - 2))ᶜ :=
        Finset.mem_compl.mpr fun h ↦ hi ((mem_coRankLeSet p (ℓ - 2) i).mp h)
      have hge := (hinv.2.1 i h0i hiG).2.2
      change ℓ - 1 ≤ coRank w i at hge
      exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hi⟩
  have hwG_eq : (coRankLeSet w (ℓ - 2))ᶜ = (coRankLeSet p (ℓ - 2))ᶜ := by
    ext i; simp [hco_iff i]
  have hImg_eq : (coRankLeSet w (ℓ - 2))ᶜ.image (invFixingFun ℓ w) =
      (coRankLeSet p (ℓ - 2))ᶜ.image p := by
    rw [image_compl_invFixingFun ℓ w, hwG_eq]
    refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
    · obtain ⟨j, hjG, rfl⟩ := Finset.mem_image.mp hv
      exact (hinv.2.1 j (Nat.sub_self n ▸ Nat.zero_le _) hjG).1
    · rw [Finset.card_image_of_injective _ w.injective,
        Finset.card_image_of_injective _ p.injective]
  have hp_anti : ∀ x y : Fin n, x ∈ (coRankLeSet p (ℓ - 2))ᶜ → y ∈ (coRankLeSet p (ℓ - 2))ᶜ →
      x < y → p y < p x := by
    intro x y hx hy hxy
    by_contra hle; rw [not_lt] at hle
    have hlt : p x < p y := lt_of_le_of_ne hle fun h ↦ hxy.ne (p.injective h)
    have hy1 : ℓ - 1 ≤ coRankFun p y := by
      have : ¬ coRank p y ≤ ℓ - 2 := fun h ↦
        absurd ((mem_coRankLeSet p (ℓ - 2) y).mpr h) (Finset.mem_compl.mp hy)
      dsimp [coRank] at this; omega
    have hco := coRankFun_gt_of_lt p hxy hlt (by omega) hy1
    have := hp_le x
    omega
  apply Equiv.ext
  intro i
  by_cases hi : coRank p i ≤ ℓ - 2
  · rw [invFixingFun_apply_of_le ℓ w ((hco_iff i).mpr hi)]
    exact (hinv.1 i (Nat.sub_self n ▸ Nat.zero_le _) ((mem_coRankLeSet p (ℓ - 2) i).mpr hi)).1
  · by_contra hne
    let S := (coRankLeSet p (ℓ - 2))ᶜ.filter fun x ↦ invFixingFun ℓ w x ≠ p x
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨by simp [hi], hne⟩⟩
    let x := S.min' hSne
    have hxS := S.min'_mem hSne
    have hxG : x ∈ (coRankLeSet p (ℓ - 2))ᶜ := (Finset.mem_filter.mp hxS).1
    have hxne : invFixingFun ℓ w x ≠ p x := (Finset.mem_filter.mp hxS).2
    have h_lt_eq : ∀ y ∈ (coRankLeSet p (ℓ - 2))ᶜ, y < x → invFixingFun ℓ w y = p y :=
      fun y hy hyx ↦ by
        by_contra hyne
        exact hyx.not_ge (S.min'_le y (Finset.mem_filter.mpr ⟨hy, hyne⟩))
    have hstep : ∀ (f₁ f₂ : Equiv.Perm (Fin n)),
        Function.Injective f₁ →
        (∀ a b, a ∈ (coRankLeSet p (ℓ - 2))ᶜ → b ∈ (coRankLeSet p (ℓ - 2))ᶜ →
          a < b → f₁ b < f₁ a) →
        (coRankLeSet p (ℓ - 2))ᶜ.image f₁ = (coRankLeSet p (ℓ - 2))ᶜ.image f₂ →
        (∀ y ∈ (coRankLeSet p (ℓ - 2))ᶜ, y < x → f₁ y = f₂ y) →
        ¬ f₁ x < f₂ x := by
      intro f₁ f₂ _ hf₁_anti hImg hmin hlt
      have hx_in : f₂ x ∈ (coRankLeSet p (ℓ - 2))ᶜ.image f₂ :=
        Finset.mem_image_of_mem f₂ hxG
      rw [← hImg, Finset.mem_image] at hx_in
      obtain ⟨y, hyG, hy_eq⟩ := hx_in
      have hyx : y < x := by
        rcases lt_trichotomy y x with h | rfl | h
        · exact h
        · exact absurd (hy_eq ▸ hlt) (lt_irrefl _)
        · exact absurd (hy_eq ▸ hf₁_anti x y hxG hyG h) hlt.asymm
      have h12 := hmin y hyG hyx
      rw [hy_eq] at h12
      exact hyx.ne (f₂.injective h12.symm)
    have hImg_eq' : (coRankLeSet p (ℓ - 2))ᶜ.image (invFixingFun ℓ w) =
        (coRankLeSet p (ℓ - 2))ᶜ.image p := by
      simpa only [hwG_eq] using hImg_eq
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · refine hstep (invFixingFun ℓ w) p (invFixingFun ℓ w).injective ?_ hImg_eq' h_lt_eq hlt
      intro a b ha hb hab
      have ha' : ¬ coRank w a ≤ ℓ - 2 := fun h ↦
        absurd ((mem_coRankLeSet p (ℓ - 2) a).mpr ((hco_iff a).mp h)) (Finset.mem_compl.mp ha)
      have hb' : ¬ coRank w b ≤ ℓ - 2 := fun h ↦
        absurd ((mem_coRankLeSet p (ℓ - 2) b).mpr ((hco_iff b).mp h)) (Finset.mem_compl.mp hb)
      exact invFixingFun_antitone ℓ w ha' hb' hab
    · refine hstep p (invFixingFun ℓ w) p.injective hp_anti hImg_eq'.symm
        (fun y hy hyx ↦ (h_lt_eq y hy hyx).symm) hgt

/-- **Lemma (`\label{fixing}`)** (`ℓ ≥ 3`): for every `n : ℕ`, there exists a bijection
`g : Av_n(12...ℓ) ≃ Av_n(213...ℓ)` leaving every entry of co-rank `m ≤ ℓ - 2` fixed in both
position and value (preserving the exact set of positions of co-rank `m` and their entries). -/
theorem fixing_lemma (n ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    ∃ g :
        Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega)) ≃
          Equiv.Perm.avoidsFinset n (pattern213Tail ℓ (by omega)),
      ∀ (p : Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega)))
        (m : ℕ), m ≤ ℓ - 2 → ∀ (i : Fin n),
        (coRank (g p).1 i = m ↔ coRank p.1 i = m) ∧ (coRank p.1 i = m → (g p).1 i = p.1 i) := by
  let toFun :
      Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega)) →
        Equiv.Perm.avoidsFinset n (pattern213Tail ℓ (by omega)) :=
    fun p ↦ ⟨fwdFixingPerm hℓ p.1 p.2, fwdFixingPerm_avoids hℓ p.1 p.2⟩
  let invFun :
      Equiv.Perm.avoidsFinset n (pattern213Tail ℓ (by omega)) →
        Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm ℓ (by omega)) :=
    fun w ↦ ⟨invFixingFun ℓ w.1, (invFixingFun_preserves_and_avoids hℓ w.1).1⟩
  have hleft : ∀ p, invFun (toFun p) = p := fun p ↦
    Subtype.ext (invFixingFun_fwdFixingPerm hℓ p.1 p.2)
  have hright : ∀ w, toFun (invFun w) = w := fun w ↦
    Subtype.ext (invFixingFun_inj_on_avoids hℓ
      (fwdFixingPerm_avoids hℓ _ (invFixingFun_preserves_and_avoids hℓ w.1).1) w.2
      (invFixingFun_fwdFixingPerm hℓ _ (invFixingFun_preserves_and_avoids hℓ w.1).1))
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun p m hm i ↦ ?_⟩
  have hinv := fwdRun_invariant hℓ p.1 p.2 n le_rfl
  change (coRank (fwdFixingPerm hℓ p.1 p.2) i = m ↔ coRank p.1 i = m) ∧
    (coRank p.1 i = m → fwdFixingPerm hℓ p.1 p.2 i = p.1 i)
  have h0i : n - n ≤ i.val := Nat.sub_self n ▸ Nat.zero_le _
  by_cases hi : coRank p.1 i ≤ ℓ - 2
  · have hiF : i ∈ coRankLeSet p.1 (ℓ - 2) := (mem_coRankLeSet p.1 (ℓ - 2) i).mpr hi
    have h1 := hinv.1 i h0i hiF
    have hco : coRank (fwdFixingPerm hℓ p.1 p.2) i = coRank p.1 i := h1.2
    rw [hco]
    exact ⟨Iff.rfl, fun _ ↦ h1.1⟩
  · have hiG : i ∈ (coRankLeSet p.1 (ℓ - 2))ᶜ :=
      Finset.mem_compl.mpr fun h ↦ hi ((mem_coRankLeSet p.1 (ℓ - 2) i).mp h)
    have hge : ℓ - 1 ≤ coRank (fwdFixingPerm hℓ p.1 p.2) i :=
      (hinv.2.1 i h0i hiG).2.2
    have hne1 : coRank (fwdFixingPerm hℓ p.1 p.2) i ≠ m := by omega
    have hne2 : coRank p.1 i ≠ m := by omega
    exact ⟨⟨fun h ↦ absurd h hne1, fun h ↦ absurd h hne2⟩, fun h ↦ absurd h hne2⟩

end FixingBijection

end Papers.arxiv_2310_13649
