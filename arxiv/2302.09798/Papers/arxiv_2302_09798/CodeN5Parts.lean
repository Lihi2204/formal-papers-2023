module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge,
   "Reconstruction of Sequences Distorted by Two Insertions", arXiv:2302.09798v1,
   https://arxiv.org/abs/2302.09798v1, DOI: https://doi.org/10.1109/tit.2023.3260872. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09798.Confusability

/-!
# Section 5 Structural Decomposition and Difference-Window Bounds (`N ∈ {5, 6}`)

This module formalizes the Section 5 structural reduction (`\label{eq:I2}`, `\label{eq_S}`,
`\label{lem_part1}`, `\label{lem_part2}`, `\label{eq:7p}`), the Appendix E claims
`\label{clm_part1}`–`\label{clm_part7}` (`\label{appendix5}`), and the `5 * P + 1` window
bound for `N = 6` (`R(n, 2, P)`) of Ye, Liu, Zhang, and Ge (`arXiv:2302.09798`), all proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.09798».HasPeriodLe`: Bounded-period predicate allowing the empty word.
* `Papers.«arxiv-2302.09798».inter_insertionBall_two_wrap`,
  `inter_insertionBall_one_eq_empty_of_diff_ends`, `inter_insertionBall_two_wrap_diff_ends`,
  `card_inter_insertionBall_two_wrap_diff_ends`: Equation `(\ref{eq:I2})` (`L899–902`).
* `Papers.«arxiv-2302.09798».partition_inter_two_diff_ends`, `eq_S_of_five_le_card`,
  `eq_S_of_six_le_card`: Partition of `I₂(a d b) ∩ I₂(ā e b̄)` and `(\ref{eq_S})` (`L964–978`).
* `Papers.«arxiv-2302.09798».clm_part1`, `clm_part2`, `clm_part3`, `clm_part4`, `clm_part5`,
  `clm_part6`, `clm_part7`: Appendix E Claims (`L1926–1994`).
* `Papers.«arxiv-2302.09798».lem_part1`, `lem_part2`, `lem_part1_symm`, `lem_part2_symm`:
  Lemmas `\ref{lem_part1}`, `\ref{lem_part2}`, and the symmetric `|S^{ā}_b| = 2` dual
  (`L985–995`).
* `Papers.«arxiv-2302.09798».diff_window_length_le_seven_P_add_one`,
  `exists_diff_window_le_seven_P_add_one`, `diff_window_length_le_five_P_add_one`,
  `exists_diff_window_le_five_P_add_one`: Window length bounds `(\ref{eq:7p})` (`L997–999`)
  and `5 * P + 1` for `N = 6` (`L1050–1052`).

## Source correspondence

* `RC_2insertion.tex`: L894–1000 (Section 5), L1050–1052 (`N = 6`
  remark), L1909–1994 (Appendix E `\label{appendix5}`).
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Bounded-period-at-most-`l` predicate and length bounds -/

/-- A finite word `w` has period at most `l` if it is empty or admits a bounded period
`1 ≤ p ≤ l`. -/
def HasPeriodLe {α : Type*} (l : ℕ) (w : List α) : Prop :=
  w = [] ∨ ∃ p : ℕ, 1 ≤ p ∧ p ≤ l ∧ w.HasBoundedPeriod p

theorem hasPeriodLe_def {α : Type*} (l : ℕ) (w : List α) :
    HasPeriodLe l w ↔ w = [] ∨ ∃ p : ℕ, 1 ≤ p ∧ p ≤ l ∧ w.HasBoundedPeriod p := by rfl

@[simp]
theorem hasPeriodLe_nil {α : Type*} (l : ℕ) : HasPeriodLe l ([] : List α) := Or.inl rfl

@[simp]
theorem hasPeriodLe_singleton {α : Type*} {l : ℕ} (hl : 1 ≤ l) (a : α) : HasPeriodLe l [a] :=
  Or.inr ⟨1, le_rfl, hl, List.hasBoundedPeriod_length (by simp)⟩

theorem hasPeriodLe_of_length_le {α : Type*} {l : ℕ} {w : List α} (hl : w.length ≤ l) :
    HasPeriodLe l w := by
  rcases w with _ | ⟨c, cs⟩
  · exact hasPeriodLe_nil l
  · exact Or.inr ⟨(c :: cs).length, by simp, hl, List.hasBoundedPeriod_length (by simp)⟩

theorem HasPeriodLe.mono {α : Type*} {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) {w : List α}
    (h : HasPeriodLe l₁ w) : HasPeriodLe l₂ w :=
  h.elim (fun e ↦ e ▸ hasPeriodLe_nil l₂) fun ⟨p, hp1, hpl, hp⟩ ↦
    Or.inr ⟨p, hp1, hpl.trans hl, hp⟩

theorem HasPeriodLe.length_le_of_isBoundedPeriodFree {α : Type*} {l P : ℕ} {w full : List α}
    (hw : HasPeriodLe l w) (hinf : w <:+: full) (hfree : full.IsBoundedPeriodFree l P) :
    w.length ≤ P :=
  hw.elim (fun e ↦ by simp [e]) fun ⟨p, hp1, hpl, hp⟩ ↦
    (List.isBoundedPeriodFree_iff l P full).mp hfree w hinf p hp1 hpl hp

theorem HasPeriodLe.reverse {α : Type*} {l : ℕ} {w : List α} (hw : HasPeriodLe l w) :
    HasPeriodLe l w.reverse :=
  hw.elim (fun e ↦ by simp [e]) fun ⟨p, hp1, hpl, hp⟩ ↦ Or.inr ⟨p, hp1, hpl, hp.reverse⟩

theorem HasPeriodLe.compWord {l : ℕ} {w : List (ZMod 2)} (hw : HasPeriodLe l w) :
    HasPeriodLe l (compWord w) := by
  rcases hw with rfl | ⟨p, hp1, hpl, hper⟩
  · simp
  · refine Or.inr ⟨p, hp1, hpl, List.hasBoundedPeriod_iff_getElem.mpr
      ⟨hper.pos, by simpa [length_compWord] using hper.le_length, fun i hi ↦ ?_⟩⟩
    rw [length_compWord] at hi
    simpa [compWord_def] using congrArg compBit (hper.getElem_eq_add hi)

private lemma isAlternating_getElem_eq {w : List (ZMod 2)} (hw : IsAlternating w) :
    ∃ a : ZMod 2, ∀ k (hk : k < w.length), w[k]'hk = if k % 2 = 0 then a else compBit a := by
  rcases (isAlternating_def w).mp hw with ⟨a, ha⟩
  exact ⟨a, fun k hk ↦ by
    have h := congrArg (·[k]?) ha
    rwa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simp; omega),
      List.getElem_altWord _ _ _ k (by simp; omega), Option.some_inj] at h⟩

theorem IsAlternating.hasPeriodLe_two {w : List (ZMod 2)} (hw : IsAlternating w) :
    HasPeriodLe 2 w := by
  by_cases hle : w.length ≤ 2
  · exact hasPeriodLe_of_length_le hle
  · rcases isAlternating_getElem_eq hw with ⟨a, hget⟩
    refine Or.inr ⟨2, by omega, le_rfl, List.hasBoundedPeriod_iff_getElem.mpr
      ⟨by omega, by omega, fun i hi ↦ ?_⟩⟩
    rw [hget i (by omega), hget (i + 2) hi]; simp

private lemma hasPeriodLe_of_getElem_eq_add {α : Type*} {l p : ℕ} (hp1 : 1 ≤ p) (hpl : p ≤ l)
    {w : List α} (h : ∀ (i : ℕ) (hi : i + p < w.length), w[i] = w[i + p]) :
    HasPeriodLe l w := by
  by_cases hle : w.length ≤ l
  · exact hasPeriodLe_of_length_le hle
  · exact Or.inr ⟨p, hp1, hpl, List.hasBoundedPeriod_iff_getElem.mpr ⟨hp1, by omega, h⟩⟩

private lemma hasPeriodLe_drop_take_of_getElem_eq_add {α : Type*} (l p a b : ℕ)
    (hp1 : 1 ≤ p) (hpl : p ≤ l) {u : List α} (hb : b ≤ u.length)
    (h : ∀ r, a ≤ r → ∀ (hr2 : r + p < b), u[r]'(by omega) = u[r + p]'(by omega)) :
    HasPeriodLe l ((u.drop a).take (b - a)) :=
  hasPeriodLe_of_getElem_eq_add hp1 hpl fun v hv ↦ by
    simp only [List.length_take, List.length_drop] at hv
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
    simpa [Nat.add_assoc] using h (a + v) (by omega) (by omega)

/-! ### 2. Equation `(\ref{eq:I2})`: two-insertion ball prefix/suffix stripping -/

private lemma ne_of_inter_insertionBall_one_empty {α : Type*} [Fintype α] [DecidableEq α]
    (c : α) {x y : List α} (h1 : List.insertionBall x 1 ∩ List.insertionBall y 1 = ∅) :
    x ≠ y := by
  rintro rfl
  have hc : c :: x ∈ List.insertionBall x 1 ∩ List.insertionBall x 1 := by
    simp [List.mem_insertionBall_iff]
  rw [h1] at hc; simp at hc

private lemma inter_insertionBall_two_cons {α : Type*} [Fintype α] [DecidableEq α]
    (c : α) {x y : List α} (hlen : x.length = y.length)
    (h1 : List.insertionBall x 1 ∩ List.insertionBall y 1 = ∅) :
    List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2 =
      consSet c (List.insertionBall x 2 ∩ List.insertionBall y 2) := by
  have h1c : List.insertionBall (c :: x) 1 ∩ List.insertionBall (c :: y) 1 = ∅ := by
    rw [show c :: x = [c] ++ x from rfl, show c :: y = [c] ++ y from rfl,
      inter_insertionBall_one_append_left [c] hlen (ne_of_inter_insertionBall_one_empty c h1),
      h1, Finset.image_empty]
  ext z; simp only [Finset.mem_inter, mem_consSet]
  refine ⟨?_, fun ⟨w, ⟨hx, hy⟩, h⟩ ↦ h ▸ ⟨insertionBall_cons_sub c x 2 (mem_consSet_cons.mpr hx),
    insertionBall_cons_sub c y 2 (mem_consSet_cons.mpr hy)⟩⟩
  rintro ⟨hzx, hzy⟩
  rcases z with _ | ⟨d, zs⟩
  · exact absurd (List.mem_insertionBall_iff.mp hzx).1 (by simp)
  rcases eq_or_ne d c with rfl | hdc
  · exact ⟨zs, ⟨mem_consSet_cons.mp (startsWithSet_insertionBall_same d x 2 ▸
        mem_startsWithSet.mpr ⟨hzx, rfl⟩), mem_consSet_cons.mp
      (startsWithSet_insertionBall_same d y 2 ▸ mem_startsWithSet.mpr ⟨hzy, rfl⟩)⟩, rfl⟩
  · exact absurd (h1c ▸ Finset.mem_inter.mpr
      ⟨mem_consSet_cons.mp (startsWithSet_insertionBall_ne_succ hdc x 1 ▸
          mem_startsWithSet.mpr ⟨hzx, rfl⟩), mem_consSet_cons.mp
        (startsWithSet_insertionBall_ne_succ hdc y 1 ▸ mem_startsWithSet.mpr ⟨hzy, rfl⟩)⟩)
      (Finset.notMem_empty zs)

theorem inter_insertionBall_two_append_left {α : Type*} [Fintype α] [DecidableEq α]
    (u : List α) {x y : List α} (hlen : x.length = y.length)
    (h1 : List.insertionBall x 1 ∩ List.insertionBall y 1 = ∅) :
    List.insertionBall (u ++ x) 2 ∩ List.insertionBall (u ++ y) 2 =
      (List.insertionBall x 2 ∩ List.insertionBall y 2).image (u ++ ·) := by
  induction u with
  | nil => simp
  | cons c u' ih =>
    have h1' : List.insertionBall (u' ++ x) 1 ∩ List.insertionBall (u' ++ y) 1 = ∅ := by
      rw [inter_insertionBall_one_append_left u' hlen (ne_of_inter_insertionBall_one_empty c h1),
        h1, Finset.image_empty]
    rw [List.cons_append, List.cons_append, inter_insertionBall_two_cons c (by simp [hlen]) h1',
      ih, consSet_eq_image, Finset.image_image]; rfl

theorem inter_insertionBall_two_append_right {α : Type*} [Fintype α] [DecidableEq α]
    (w : List α) {x y : List α} (hlen : x.length = y.length)
    (h1 : List.insertionBall x 1 ∩ List.insertionBall y 1 = ∅) :
    List.insertionBall (x ++ w) 2 ∩ List.insertionBall (y ++ w) 2 =
      (List.insertionBall x 2 ∩ List.insertionBall y 2).image (· ++ w) := by
  have h1r : List.insertionBall x.reverse 1 ∩ List.insertionBall y.reverse 1 = ∅ := by
    rw [insertionBall_reverse, insertionBall_reverse,
      ← Finset.image_inter _ _ List.reverse_injective, h1, Finset.image_empty]
  have hrev := inter_insertionBall_two_append_left w.reverse (by simpa using hlen) h1r
  have hball : ∀ s : List α,
      List.insertionBall s 2 = (List.insertionBall s.reverse 2).image List.reverse := fun s ↦ by
    rw [insertionBall_reverse, Finset.image_image]; simp
  rw [hball (x ++ w), hball (y ++ w), List.reverse_append, List.reverse_append,
    ← Finset.image_inter _ _ List.reverse_injective, hrev, Finset.image_image,
    hball x, hball y, ← Finset.image_inter _ _ List.reverse_injective, Finset.image_image]
  ext z; simp [Finset.mem_image]

/-- Equation `(\ref{eq:I2})` (`L899–902`): wrapping disjoint-`I₁` equal-length words on both
sides preserves `I₂(x) ∩ I₂(y)` up to the injective embedding `s ↦ u ++ s ++ w`. -/
theorem inter_insertionBall_two_wrap {α : Type*} [Fintype α] [DecidableEq α]
    (u w : List α) {x₀ y₀ : List α} (hlen : x₀.length = y₀.length)
    (h1 : List.insertionBall x₀ 1 ∩ List.insertionBall y₀ 1 = ∅) :
    List.insertionBall (u ++ x₀ ++ w) 2 ∩ List.insertionBall (u ++ y₀ ++ w) 2 =
      (List.insertionBall x₀ 2 ∩ List.insertionBall y₀ 2).image (fun s ↦ u ++ s ++ w) := by
  have h1w : List.insertionBall (x₀ ++ w) 1 ∩ List.insertionBall (y₀ ++ w) 1 = ∅ := by
    rcases w with _ | ⟨c, w'⟩
    · simpa using h1
    · rw [inter_insertionBall_one_append_right (c :: w') hlen
        (ne_of_inter_insertionBall_one_empty c h1), h1, Finset.image_empty]
  rw [List.append_assoc u x₀ w, List.append_assoc u y₀ w,
    inter_insertionBall_two_append_left u (by simp [hlen]) h1w,
    inter_insertionBall_two_append_right w hlen h1]
  ext z; simp [Finset.mem_image, List.append_assoc]

private lemma diff_ends_head_eq {a b : ZMod 2} {d e zs : List (ZMod 2)}
    (hzx : a :: zs ∈ List.insertionBall (([a] ++ d) ++ [b]) 1)
    (hzy : a :: zs ∈ List.insertionBall ([compBit a] ++ e ++ [compBit b]) 1) :
    d ++ [b] = [compBit a] ++ e := by
  have hy := startsWithSet_insertionBall_ne_succ (ne_compBit a) (e ++ [compBit b]) 0 ▸
    mem_startsWithSet.mpr ⟨by simpa only [List.append_assoc, List.cons_append, List.nil_append]
      using hzy, rfl⟩
  simp only [List.insertionBall_zero, consSet_eq_image, Finset.image_singleton,
    Finset.mem_singleton, List.cons.injEq] at hy
  obtain ⟨_, rfl⟩ := hy
  have hx := endsWithSet_insertionBall_ne_succ ([a] ++ d) (ne_compBit b).symm 0 ▸
    mem_endsWithSet.mpr ⟨hzx, List.getLast?_append_of_ne_nil (a :: compBit a :: e) (by simp)⟩
  simp only [List.insertionBall_zero, snocSet_eq_image, Finset.image_singleton,
    Finset.mem_singleton] at hx
  exact (List.append_cancel_right (by simpa [List.append_assoc] using hx :
    ([compBit a] ++ e) ++ [compBit b] = (d ++ [b]) ++ [compBit b])).symm

/-- Distinct `1`-shifted endpoints `a d ≠ e b̄` and `d b ≠ ā e` imply `I₁(a d b) ∩ I₁(ā e b̄) = ∅`
(`L898`). -/
theorem inter_insertionBall_one_eq_empty_of_diff_ends {a b : ZMod 2} {d e : List (ZMod 2)}
    (h1 : [a] ++ d ≠ e ++ [compBit b]) (h2 : d ++ [b] ≠ [compBit a] ++ e) :
    List.insertionBall ([a] ++ d ++ [b]) 1 ∩
      List.insertionBall ([compBit a] ++ e ++ [compBit b]) 1 = ∅ := by
  ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
  rintro ⟨hzx, hzy⟩
  rcases z with _ | ⟨c, zs⟩
  · exact absurd (List.mem_insertionBall_iff.mp hzx).1 (by simp)
  rcases zmod2_eq_or_eq_compBit a c with rfl | rfl
  · exact h2 (diff_ends_head_eq (by simpa [List.append_assoc] using hzx) hzy)
  · have h := diff_ends_head_eq (a := compBit a) (b := compBit b) (d := e) (e := d)
      (by simpa [List.append_assoc] using hzy)
      (by simpa [compBit_compBit, List.append_assoc] using hzx)
    exact h1 (by simpa [compBit_compBit] using h.symm)

/-- Equation `(\ref{eq:I2})` specialized to `x = u a d b w`, `y = u ā e b̄ w` (`L899–902`). -/
theorem inter_insertionBall_two_wrap_diff_ends (u w : List (ZMod 2)) {a b : ZMod 2}
    {d e : List (ZMod 2)} (hde : d.length = e.length) (h1 : [a] ++ d ≠ e ++ [compBit b])
    (h2 : d ++ [b] ≠ [compBit a] ++ e) :
    List.insertionBall (u ++ [a] ++ d ++ [b] ++ w) 2 ∩
        List.insertionBall (u ++ [compBit a] ++ e ++ [compBit b] ++ w) 2 =
      (List.insertionBall ([a] ++ d ++ [b]) 2 ∩
          List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2).image
        (fun s ↦ u ++ s ++ w) := by
  simpa [List.append_assoc] using inter_insertionBall_two_wrap u w (by simp [hde])
    (inter_insertionBall_one_eq_empty_of_diff_ends h1 h2)

/-- Cardinality form of `(\ref{eq:I2})` (`L902`). -/
theorem card_inter_insertionBall_two_wrap_diff_ends (u w : List (ZMod 2)) {a b : ZMod 2}
    {d e : List (ZMod 2)} (hde : d.length = e.length) (h1 : [a] ++ d ≠ e ++ [compBit b])
    (h2 : d ++ [b] ≠ [compBit a] ++ e) :
    (List.insertionBall (u ++ [a] ++ d ++ [b] ++ w) 2 ∩
        List.insertionBall (u ++ [compBit a] ++ e ++ [compBit b] ++ w) 2).card =
      (List.insertionBall ([a] ++ d ++ [b]) 2 ∩
          List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2).card := by
  rw [inter_insertionBall_two_wrap_diff_ends u w hde h1 h2,
    Finset.card_image_of_injective _ (injection_wrap_injective u w)]

/-! ### 3. Partition of `S = I₂(a d b) ∩ I₂(ā e b̄)` and `(\ref{eq_S})` -/

private lemma card_startsEndsWithSet_diff_ends_le_one (a b c d : ZMod 2)
    (hc : c ≠ a) (hd : d ≠ b) (v : List (ZMod 2)) (T : Finset (List (ZMod 2))) :
    (startsEndsWithSet (T ∩ List.insertionBall ([a] ++ v ++ [b]) 2) c d).card ≤ 1 := by
  have hsub : startsEndsWithSet (T ∩ List.insertionBall ([a] ++ v ++ [b]) 2) c d ⊆
      startsEndsWithSet (List.insertionBall ([a] ++ v ++ [b]) 2) c d := fun z hz ↦ by
    simp only [mem_startsEndsWithSet, Finset.mem_inter] at hz ⊢; exact ⟨hz.1.2, hz.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [startsEndsWithSet_insertionBall_ne_ne hc hd v 0]; exact Finset.card_image_le.trans (by simp)

private lemma startsEndsWithSet_inter_diff_ends_ab (a b : ZMod 2) (d e : List (ZMod 2)) :
    startsEndsWithSet
        (List.insertionBall ([a] ++ d ++ [b]) 2 ∩
          List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2) a (compBit b) =
      (List.insertionBall (d ++ [b]) 1 ∩ List.insertionBall ([compBit a] ++ e) 1).image
        (fun w ↦ [a] ++ w ++ [compBit b]) := by
  ext z; simp only [mem_startsEndsWithSet, Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨⟨hzx, hzy⟩, hhead, hlast⟩
    rcases mem_consSet.mp (startsWithSet_insertionBall_same a (d ++ [b]) 2 ▸
        mem_startsWithSet.mpr ⟨by simpa [List.append_assoc] using hzx, hhead⟩) with
      ⟨z₁, hz₁, rfl⟩
    have hz₁_last : z₁.getLast? = some (compBit b) := by
      rcases z₁ with _ | ⟨c, cs⟩
      · exact absurd (List.mem_insertionBall_iff.mp hz₁).1 (by simp)
      · simpa using hlast
    rcases mem_snocSet.mp (endsWithSet_insertionBall_ne_succ d (ne_compBit b).symm 1 ▸
        mem_endsWithSet.mpr ⟨hz₁, hz₁_last⟩) with ⟨w, hwd, rfl⟩
    have hzy1 : a :: w ∈ List.insertionBall (compBit a :: e) 2 := mem_snocSet_snoc.mp
      (endsWithSet_insertionBall_same ([compBit a] ++ e) (compBit b) 2 ▸
        mem_endsWithSet.mpr ⟨by simpa [List.append_assoc] using hzy, hlast⟩)
    exact ⟨w, ⟨hwd, mem_consSet_cons.mp (startsWithSet_insertionBall_ne_succ (ne_compBit a) e 1 ▸
      mem_startsWithSet.mpr ⟨hzy1, rfl⟩)⟩, by simp⟩
  · rintro ⟨w, ⟨hwd, hwe⟩, rfl⟩
    have h1' : a :: (w ++ [compBit b]) ∈ List.insertionBall (a :: (d ++ [b])) 2 :=
      insertionBall_cons_sub a (d ++ [b]) 2
        (mem_consSet_cons.mpr (insertionBall_snoc_ne_sub (d ++ [b]) (compBit b) 1
          (mem_snocSet_snoc.mpr hwd)))
    have h2' : (a :: w) ++ [compBit b] ∈
        List.insertionBall (([compBit a] ++ e) ++ [compBit b]) 2 :=
      insertionBall_snoc_sub ([compBit a] ++ e) (compBit b) 2
        (mem_snocSet_snoc.mpr (insertionBall_cons_ne_sub a ([compBit a] ++ e) 1
          (mem_consSet_cons.mpr hwe)))
    refine ⟨⟨by simpa [List.append_assoc] using h1', by simpa [List.append_assoc] using h2'⟩,
      rfl, by rw [List.getLast?_append_of_ne_nil ([a] ++ w) (by simp)]; rfl⟩

private lemma startsEndsWithSet_inter_diff_ends_ba (a b : ZMod 2) (d e : List (ZMod 2)) :
    startsEndsWithSet
        (List.insertionBall ([a] ++ d ++ [b]) 2 ∩
          List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2) (compBit a) b =
      (List.insertionBall ([a] ++ d) 1 ∩ List.insertionBall (e ++ [compBit b]) 1).image
        (fun w ↦ [compBit a] ++ w ++ [b]) := by
  have h := startsEndsWithSet_inter_diff_ends_ab (compBit a) (compBit b) e d
  simp only [compBit_compBit] at h
  rw [Finset.inter_comm (List.insertionBall ([a] ++ d ++ [b]) 2), h, Finset.inter_comm]

/-- Exact four-part disjoint partition of `S = I₂(a d b) ∩ I₂(ā e b̄)` (`L964–973`). -/
theorem partition_inter_two_diff_ends (a b : ZMod 2) {d e : List (ZMod 2)}
    (hde : d.length = e.length) (h1 : [a] ++ d ≠ e ++ [compBit b])
    (h2 : d ++ [b] ≠ [compBit a] ++ e) :
    let S := List.insertionBall ([a] ++ d ++ [b]) 2 ∩
      List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2
    let Sab := startsEndsWithSet S a b
    let Sab' := startsEndsWithSet S a (compBit b)
    let Sa'b := startsEndsWithSet S (compBit a) b
    let Sa'b' := startsEndsWithSet S (compBit a) (compBit b)
    S = Sab ∪ Sab' ∪ Sa'b ∪ Sa'b' ∧
      Sab.card ≤ 1 ∧ Sa'b'.card ≤ 1 ∧ Sab'.card ≤ 2 ∧ Sa'b.card ≤ 2 ∧
      S.card = Sab.card + Sab'.card + Sa'b.card + Sa'b'.card ∧
      Sab'.card = (List.insertionBall (d ++ [b]) 1 ∩
        List.insertionBall ([compBit a] ++ e) 1).card ∧
      Sa'b.card = (List.insertionBall ([a] ++ d) 1 ∩
        List.insertionBall (e ++ [compBit b]) 1).card := by
  intro S Sab Sab' Sa'b Sa'b'
  have hpart : S = Sab ∪ Sab' ∪ Sa'b ∪ Sa'b' := by
    ext z; simp only [Sab, Sab', Sa'b, Sa'b', Finset.mem_union, mem_startsEndsWithSet]
    refine ⟨fun hz ↦ ?_, by tauto⟩
    rcases z with _ | ⟨c, cs⟩
    · exact absurd (List.mem_insertionBall_iff.mp (Finset.mem_inter.mp hz).1).1 (by simp)
    cases hrev : (c :: cs).reverse with
    | nil => simp at hrev
    | cons d' _ =>
      have hd' : (c :: cs).getLast? = some d' := by
        rw [← List.head?_reverse, hrev, List.head?_cons]
      rcases zmod2_eq_or_eq_compBit a c with rfl | rfl <;>
        rcases zmod2_eq_or_eq_compBit b d' with rfl | rfl <;> simp [hz, hd']
  have hda x y : Disjoint (startsEndsWithSet S a x) (startsEndsWithSet S (compBit a) y) :=
    disjoint_startsEndsWithSet S (Or.inl (ne_compBit a))
  have hdb x : Disjoint (startsEndsWithSet S x b) (startsEndsWithSet S x (compBit b)) :=
    disjoint_startsEndsWithSet S (Or.inr (ne_compBit b))
  have hcard_sum : S.card = Sab.card + Sab'.card + Sa'b.card + Sa'b'.card := by
    rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hda _ _, hda _ _⟩, hdb _⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hda _ _, hda _ _⟩),
      Finset.card_union_of_disjoint (hdb _)]
  have hSab'_eq : Sab'.card = (List.insertionBall (d ++ [b]) 1 ∩
      List.insertionBall ([compBit a] ++ e) 1).card := by
    dsimp only [Sab']
    rw [startsEndsWithSet_inter_diff_ends_ab,
      Finset.card_image_of_injective _ (injection_wrap_injective [a] [compBit b])]
  have hSa'b_eq : Sa'b.card = (List.insertionBall ([a] ++ d) 1 ∩
      List.insertionBall (e ++ [compBit b]) 1).card := by
    dsimp only [Sa'b]
    rw [startsEndsWithSet_inter_diff_ends_ba,
      Finset.card_image_of_injective _ (injection_wrap_injective [compBit a] [b])]
  exact ⟨hpart,
    card_startsEndsWithSet_diff_ends_le_one (compBit a) (compBit b) a b
      (ne_compBit a) (ne_compBit b) e _,
    (by simp [Sa'b', S, Finset.inter_comm] : Sa'b' = startsEndsWithSet
        (List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2 ∩
          List.insertionBall ([a] ++ d ++ [b]) 2) (compBit a) (compBit b)) ▸
      card_startsEndsWithSet_diff_ends_le_one a b (compBit a) (compBit b)
        (compBit_ne a) (compBit_ne b) d _,
    hSab'_eq ▸ List.card_inter_insertionBall_one_le_two (by simp [hde]) h2,
    hSa'b_eq ▸ List.card_inter_insertionBall_one_le_two (by simp [hde]) h1,
    hcard_sum, hSab'_eq, hSa'b_eq⟩

/-- Equation `(\ref{eq_S})` (`L974–977`): if `5 ≤ |I₂(a d b) ∩ I₂(ā e b̄)|`, then either
`|S^a_{b̄}| = 2 ∧ 1 ≤ |S^{ā}_b|` or `|S^{ā}_b| = 2 ∧ 1 ≤ |S^a_{b̄}|`. -/
theorem eq_S_of_five_le_card {a b : ZMod 2} {d e : List (ZMod 2)} (hde : d.length = e.length)
    (h1 : [a] ++ d ≠ e ++ [compBit b]) (h2 : d ++ [b] ≠ [compBit a] ++ e)
    (h5 : 5 ≤ (List.insertionBall ([a] ++ d ++ [b]) 2 ∩
      List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2).card) :
    ((List.insertionBall (d ++ [b]) 1 ∩ List.insertionBall ([compBit a] ++ e) 1).card = 2 ∧
      1 ≤ (List.insertionBall ([a] ++ d) 1 ∩
        List.insertionBall (e ++ [compBit b]) 1).card) ∨
    ((List.insertionBall ([a] ++ d) 1 ∩ List.insertionBall (e ++ [compBit b]) 1).card = 2 ∧
      1 ≤ (List.insertionBall (d ++ [b]) 1 ∩
        List.insertionBall ([compBit a] ++ e) 1).card) := by
  obtain ⟨_, hSab, hSa'b', hSab', hSa'b, hsum, hSab'_eq, hSa'b_eq⟩ :=
    partition_inter_two_diff_ends a b hde h1 h2
  omega

/-- `N = 6` specialization of `(\ref{eq_S})` (`L1050–1052`): if `6 ≤ |I₂(a d b) ∩ I₂(ā e b̄)|`,
then both `|S^a_{b̄}| = 2` and `|S^{ā}_b| = 2`. -/
theorem eq_S_of_six_le_card {a b : ZMod 2} {d e : List (ZMod 2)} (hde : d.length = e.length)
    (h1 : [a] ++ d ≠ e ++ [compBit b]) (h2 : d ++ [b] ≠ [compBit a] ++ e)
    (h6 : 6 ≤ (List.insertionBall ([a] ++ d ++ [b]) 2 ∩
      List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2).card) :
    (List.insertionBall (d ++ [b]) 1 ∩ List.insertionBall ([compBit a] ++ e) 1).card = 2 ∧
      (List.insertionBall ([a] ++ d) 1 ∩ List.insertionBall (e ++ [compBit b]) 1).card = 2 := by
  obtain ⟨_, hSab, hSa'b', hSab', hSa'b, hsum, hSab'_eq, hSa'b_eq⟩ :=
    partition_inter_two_diff_ends a b hde h1 h2
  omega

/-! ### 4. Appendix E (`\label{appendix5}`): Claims `\ref{clm_part1}`–`\ref{clm_part7}` -/

private lemma length_xtilde_ytilde {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β) :
    ([a] ++ d).length = α.length + w.length + β.length ∧
      (e ++ [compBit b]).length = α.length + w.length + β.length := by
  have h1 := congrArg List.length hdb; have h2 := congrArg List.length hae
  simp only [List.length_append, List.length_cons, List.length_nil, length_compWord] at h1 h2 ⊢
  omega

private lemma getElem?_xtilde_alpha {a b : ZMod 2} {d α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) {r : ℕ} (hr : r < α.length)
    (hr' : r + 1 < ([a] ++ d).length) : ([a] ++ d)[r + 1]? = α[r]? := by
  rw [← List.getElem?_append_left (l₂ := [b]) hr', List.append_assoc [a] d [b], hdb,
    List.singleton_append, List.getElem?_cons_succ, List.append_assoc, List.getElem?_append_left hr]

private lemma getElem?_xtilde_beta {a b : ZMod 2} {d α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) {r : ℕ}
    (hr' : 1 + α.length + w.length + r < ([a] ++ d).length) :
    ([a] ++ d)[1 + α.length + w.length + r]? = β[r]? := by
  rw [← List.getElem?_append_left (l₂ := [b]) hr', List.append_assoc [a] d [b], hdb,
    List.singleton_append, show 1 + α.length + w.length + r = α.length + w.length + r + 1
      by omega, List.getElem?_cons_succ, List.getElem?_append_right (l₁ := α ++ w) (by simp)]
  simp

private lemma getElem?_ytilde_alpha {a b : ZMod 2} {e α w β : List (ZMod 2)}
    (hae : [compBit a] ++ e = α ++ compWord w ++ β) {r : ℕ} (hr : r + 1 < α.length) :
    (e ++ [compBit b])[r]? = α[r + 1]? := by
  rw [show (e ++ [compBit b])[r]? = ([compBit a] ++ (e ++ [compBit b]))[r + 1]? by simp,
    ← List.append_assoc, hae, List.append_assoc α (compWord w) β,
    List.append_assoc α _ [compBit b], List.getElem?_append_left hr]

private lemma getElem?_ytilde_beta {a b : ZMod 2} {e α w β : List (ZMod 2)}
    (hae : [compBit a] ++ e = α ++ compWord w ++ β) {r : ℕ} (hr : r + 1 < β.length) :
    (e ++ [compBit b])[α.length + w.length + r]? = β[r + 1]? := by
  rw [show (e ++ [compBit b])[α.length + w.length + r]? =
      ([compBit a] ++ (e ++ [compBit b]))[α.length + w.length + r + 1]? by simp,
    ← List.append_assoc, hae, List.append_assoc (α ++ compWord w) β [compBit b],
    List.getElem?_append_right (by simp [length_compWord]; omega),
    show α.length + w.length + r + 1 - (α ++ compWord w).length = r + 1 by
      simp [length_compWord]; omega, List.getElem?_append_left hr]

private lemma beta_add_of_getElem_eq {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {r k : ℕ} (hk : 1 ≤ k) (hr : r + k < β.length)
    (heq : ([a] ++ d)[1 + α.length + w.length + r]? =
      (e ++ [compBit b])[α.length + w.length + (r + k - 1)]?) :
    β[r]'(by omega) = β[r + k]'hr := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega), ← List.getElem?_eq_getElem hr,
    ← getElem?_xtilde_beta (a := a) hdb (by omega), heq, getElem?_ytilde_beta hae (by omega),
    show r + k - 1 + 1 = r + k by omega]

private lemma alpha_add_of_getElem_eq {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {r k : ℕ} (hk : 1 ≤ k) (hr : r + k < α.length)
    (heq : ([a] ++ d)[r + 1]? = (e ++ [compBit b])[r + k - 1]?) :
    α[r]'(by omega) = α[r + k]'hr := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega), ← List.getElem?_eq_getElem hr,
    ← getElem?_xtilde_alpha (a := a) hdb (by omega) (by omega), heq,
    getElem?_ytilde_alpha hae (by omega), show r + k - 1 + 1 = r + k by omega]

private lemma beta_slice_period_of_eq_out {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ l m₁ m₂ : ℕ} (hl : 2 ≤ l) (hm₂ : m₂ ≤ β.length)
    (hout : j₀ ≤ α.length + w.length + m₁ ∨ α.length + w.length + m₂ ≤ i₀ + 1)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?) :
    HasPeriodLe l ((β.drop m₁).take (m₂ - m₁)) := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  refine hasPeriodLe_drop_take_of_getElem_eq_add l 2 m₁ m₂ (by omega) hl hm₂ fun r hr1 hr2 ↦
    beta_add_of_getElem_eq hdb hae (by omega) (by omega) (by
      rw [show α.length + w.length + (r + 2 - 1) = 1 + α.length + w.length + r by omega]
      exact heq_out _ (by omega) (by rcases hout with h | h <;> [right; left] <;> omega))

private lemma beta_drop_period_of_eq_out {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ l m : ℕ} (hl : 2 ≤ l) (hm : j₀ ≤ α.length + w.length + m)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?) :
    HasPeriodLe l (β.drop m) := by
  simpa [List.take_of_length_le (by simp : (β.drop m).length ≤ β.length - m)] using
    beta_slice_period_of_eq_out hdb hae (m₁ := m) (m₂ := β.length) hl le_rfl (Or.inl hm) heq_out

private lemma alpha_slice_period_of_eq_out {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ l m₁ m₂ : ℕ} (hl : 2 ≤ l) (hm₂ : m₂ ≤ α.length) (hout : j₀ ≤ m₁ ∨ m₂ ≤ i₀ + 1)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?) :
    HasPeriodLe l ((α.drop m₁).take (m₂ - m₁)) := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  refine hasPeriodLe_drop_take_of_getElem_eq_add l 2 m₁ m₂ (by omega) hl hm₂ fun r hr1 hr2 ↦
    alpha_add_of_getElem_eq hdb hae (by omega) (by omega)
      (heq_out (r + 1) (by omega) (by rcases hout with h | h <;> [right; left] <;> omega))

private lemma alpha_take_period_of_eq_out {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ l m : ℕ} (hl : 2 ≤ l) (hm : m ≤ i₀ + 1) (hml : m ≤ α.length)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?) :
    HasPeriodLe l (α.take m) := by
  simpa using alpha_slice_period_of_eq_out hdb hae (m₁ := 0) (m₂ := m) hl hml (Or.inr hm) heq_out

private lemma beta_mid_shift1 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ l m₁ m₂ : ℕ} (hl : 1 ≤ l) (hm₂ : m₂ ≤ β.length)
    (hi : i₀ ≤ α.length + w.length + m₁) (hj : α.length + w.length + m₂ ≤ j₀ + 1)
    (hB1 : ∀ q, i₀ ≤ q → q < j₀ → ([a] ++ d)[q + 1]? = (e ++ [compBit b])[q]?) :
    HasPeriodLe l ((β.drop m₁).take (m₂ - m₁)) :=
  hasPeriodLe_drop_take_of_getElem_eq_add l 1 m₁ m₂ le_rfl hl hm₂ fun r hr1 hr2 ↦
    beta_add_of_getElem_eq hdb hae le_rfl (by omega) (by
      simpa [show 1 + α.length + w.length + r = α.length + w.length + r + 1 by omega] using
        hB1 (α.length + w.length + r) (by omega) (by omega))

private lemma beta_mid_shift3 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ m₁ m₂ : ℕ} (hm₂ : m₂ ≤ β.length)
    (hi : i₀ ≤ 1 + α.length + w.length + m₁) (hj : 1 + α.length + w.length + m₂ ≤ j₀ + 2)
    (hB2 : ∀ q, i₀ ≤ q → q < j₀ → ([a] ++ d)[q]? = (e ++ [compBit b])[q + 1]?) :
    HasPeriodLe 3 ((β.drop m₁).take (m₂ - m₁)) :=
  hasPeriodLe_drop_take_of_getElem_eq_add 3 3 m₁ m₂ (by omega) le_rfl hm₂ fun r hr1 hr2 ↦
    beta_add_of_getElem_eq hdb hae (by omega) (by omega) (by
      have h := hB2 (1 + α.length + w.length + r) (by omega) (by omega)
      rw [show 1 + α.length + w.length + r = α.length + w.length + r + 1 by omega] at h ⊢
      rwa [show α.length + w.length + r + 1 + 1 = α.length + w.length + (r + 3 - 1) by omega] at h)

private lemma alpha_mid_shift1 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ l m₁ m₂ : ℕ} (hl : 1 ≤ l) (hm₂ : m₂ ≤ α.length) (hi : i₀ ≤ m₁) (hj : m₂ ≤ j₀ + 1)
    (hB1 : ∀ q, i₀ ≤ q → q < j₀ → ([a] ++ d)[q + 1]? = (e ++ [compBit b])[q]?) :
    HasPeriodLe l ((α.drop m₁).take (m₂ - m₁)) :=
  hasPeriodLe_drop_take_of_getElem_eq_add l 1 m₁ m₂ le_rfl hl hm₂ fun r hr1 hr2 ↦
    alpha_add_of_getElem_eq hdb hae le_rfl (by omega) (by simpa using hB1 r (by omega) (by omega))

private lemma alpha_mid_shift3 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ m₁ m₂ : ℕ} (hm₂ : m₂ ≤ α.length) (hi : i₀ ≤ m₁ + 1) (hj : m₂ ≤ j₀ + 2)
    (hB2 : ∀ q, i₀ ≤ q → q < j₀ → ([a] ++ d)[q]? = (e ++ [compBit b])[q + 1]?) :
    HasPeriodLe 3 ((α.drop m₁).take (m₂ - m₁)) :=
  hasPeriodLe_drop_take_of_getElem_eq_add 3 3 m₁ m₂ (by omega) le_rfl hm₂ fun r hr1 hr2 ↦
    alpha_add_of_getElem_eq hdb hae (by omega) (by omega)
      (by simpa [show r + 3 - 1 = r + 1 + 1 by omega] using hB2 (r + 1) (by omega) (by omega))

private lemma unique_diff_interval {x y : List (ZMod 2)} {i₀ j₀ i₁ j₁ : ℕ}
    (hi₀ : i₀ < x.length) (hj₀ : j₀ < x.length) (hi₁ : i₁ < x.length) (hj₁ : j₁ < x.length)
    (hd0i : x[i₀]? ≠ y[i₀]?) (hd0j : x[j₀]? ≠ y[j₀]?)
    (heq0 : ∀ p, p < x.length → (p < i₀ ∨ j₀ < p) → x[p]? = y[p]?)
    (hd1i : x[i₁]? ≠ y[i₁]?) (hd1j : x[j₁]? ≠ y[j₁]?)
    (heq1 : ∀ p, p < x.length → (p < i₁ ∨ j₁ < p) → x[p]? = y[p]?) :
    i₀ = i₁ ∧ j₀ = j₁ := by
  have h1 : i₁ ≤ i₀ := not_lt.mp fun h ↦ hd0i (heq1 i₀ hi₀ (Or.inl h))
  have h2 : i₀ ≤ i₁ := not_lt.mp fun h ↦ hd1i (heq0 i₁ hi₁ (Or.inl h))
  have h3 : j₀ ≤ j₁ := not_lt.mp fun h ↦ hd0j (heq1 j₀ hj₀ (Or.inr h))
  have h4 : j₁ ≤ j₀ := not_lt.mp fun h ↦ hd1j (heq0 j₁ hj₁ (Or.inr h))
  omega

private lemma typeAConfusable_interval_alt {x y : List (ZMod 2)}
    (hA : List.TypeAConfusable x y) :
    ∃ i₀ j₀ : ℕ, i₀ ≤ j₀ ∧ j₀ < x.length ∧ x.length = y.length ∧
      x[i₀]? ≠ y[i₀]? ∧ x[j₀]? ≠ y[j₀]? ∧
      (∀ p, i₀ ≤ p → p ≤ j₀ → x[p]? ≠ y[p]?) ∧
      (∀ p, p < x.length → (p < i₀ ∨ j₀ < p) → x[p]? = y[p]?) ∧
      (∀ p, i₀ ≤ p → p + 2 ≤ j₀ → x[p]? = x[p + 2]?) := by
  rw [typeAConfusable_iff_isAlternating] at hA
  rcases hA with ⟨u, v, w, hwk, hw_alt, rfl, rfl⟩
  have hdiff : ∀ p, u.length ≤ p → p ≤ u.length + w.length - 1 →
      (u ++ w ++ v)[p]? ≠ (u ++ compWord w ++ v)[p]? := fun p hp1 hp2 ↦ by
    have hp' : p - u.length < w.length := by omega
    rw [List.append_assoc u w v, List.append_assoc u (compWord w) v,
      List.getElem?_append_right (l₁ := u) hp1, List.getElem?_append_right (l₁ := u) hp1,
      List.getElem?_append_left hp', List.getElem?_append_left (by simp [hp'])]
    simp [compWord_def, hp', ne_compBit]
  refine ⟨u.length, u.length + w.length - 1, by omega, by simp; omega, by simp [length_compWord],
    hdiff _ le_rfl (by omega), hdiff _ (by omega) le_rfl, hdiff, ?_, fun p hpi hpj ↦ ?_⟩
  · rintro p hp (hlt | hgt)
    · rw [List.append_assoc u w v, List.append_assoc u (compWord w) v,
        List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.append_assoc u w v, List.append_assoc u (compWord w) v,
        List.getElem?_append_right (l₁ := u) (by omega),
        List.getElem?_append_right (l₁ := u) (by omega),
        List.getElem?_append_right (l₁ := w) (by omega),
        List.getElem?_append_right (l₁ := compWord w) (by simp; omega), length_compWord]
  · have hr2 : p + 2 - u.length < w.length := by omega
    rcases isAlternating_getElem_eq hw_alt with ⟨a, hget⟩
    rw [List.append_assoc u w v, List.getElem?_append_right (l₁ := u) hpi,
      List.getElem?_append_right (l₁ := u) (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left hr2, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem hr2, Option.some_inj, hget _ (by omega), hget _ hr2]
    simp [show (p + 2 - u.length) % 2 = (p - u.length) % 2 by omega]

private lemma typeBConfusable_interval_shift_left (u v w : List (ZMod 2)) (c d' : ZMod 2) :
    let x := u ++ [c, compBit c] ++ v ++ [d'] ++ w
    let y := u ++ [compBit c] ++ v ++ [d', compBit d'] ++ w
    let i₀ := u.length; let j₀ := u.length + v.length + 2
    i₀ + 2 ≤ j₀ ∧ j₀ < x.length ∧ x.length = y.length ∧
      x[i₀]? ≠ y[i₀]? ∧ x[j₀]? ≠ y[j₀]? ∧
      (∀ p, p < x.length → (p < i₀ ∨ j₀ < p) → x[p]? = y[p]?) ∧
      (∀ q, i₀ ≤ q → q < j₀ → x[q + 1]? = y[q]?) := by
  intro x y i₀ j₀
  refine ⟨by omega, by simp [x]; omega, by simp [x, y]; omega, ?_, ?_, ?_, ?_⟩
  · simp only [x, y, i₀, List.append_assoc]
    rw [List.getElem?_append_right (l₁ := u) le_rfl, List.getElem?_append_right (l₁ := u) le_rfl]
    simp [ne_compBit c]
  · rw [show x = (u ++ [c, compBit c] ++ v) ++ ([d'] ++ w) by simp [x, List.append_assoc],
      show y = (u ++ [compBit c] ++ v) ++ ([d', compBit d'] ++ w) by simp [y, List.append_assoc],
      List.getElem?_append_right (l₁ := u ++ [c, compBit c] ++ v) (by simp [j₀]; omega),
      List.getElem?_append_right (l₁ := u ++ [compBit c] ++ v) (by simp [j₀]; omega),
      show j₀ - (u ++ [c, compBit c] ++ v).length = 0 by simp [j₀]; omega,
      show j₀ - (u ++ [compBit c] ++ v).length = 1 by simp [j₀]; omega]
    simp [ne_compBit d']
  · rintro p hp (hlt | hgt)
    · simp only [x, y, List.append_assoc]
      rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [show x = (u ++ [c, compBit c] ++ v ++ [d']) ++ w from rfl,
        show y = (u ++ [compBit c] ++ v ++ [d', compBit d']) ++ w from rfl,
        List.getElem?_append_right (l₁ := u ++ [c, compBit c] ++ v ++ [d'])
          (by simp [j₀] at hgt ⊢; omega),
        List.getElem?_append_right (l₁ := u ++ [compBit c] ++ v ++ [d', compBit d'])
          (by simp [j₀] at hgt ⊢; omega)]
      congr 1; simp
  · intro q hq hqj
    let mid := [compBit c] ++ v ++ [d']
    rw [show x = (u ++ [c]) ++ (mid ++ w) by simp [x, mid, List.append_assoc],
      show y = u ++ (mid ++ ([compBit d'] ++ w)) by simp [y, mid, List.append_assoc],
      List.getElem?_append_right (l₁ := u ++ [c]) (by simp [i₀] at hq ⊢; omega),
      List.getElem?_append_right (l₁ := u) hq,
      List.getElem?_append_left (l₁ := mid) (by simp [mid, j₀] at hqj ⊢; omega),
      List.getElem?_append_left (l₁ := mid) (by simp [mid, j₀] at hqj ⊢; omega)]
    congr 1; simp

private lemma typeBConfusable_interval_shift {x y : List (ZMod 2)} (hB : TypeBConfusable x y) :
    ∃ i₀ j₀ : ℕ, i₀ + 2 ≤ j₀ ∧ j₀ < x.length ∧ x.length = y.length ∧
      x[i₀]? ≠ y[i₀]? ∧ x[j₀]? ≠ y[j₀]? ∧
      (∀ p, p < x.length → (p < i₀ ∨ j₀ < p) → x[p]? = y[p]?) ∧
      ((∀ q, i₀ ≤ q → q < j₀ → x[q + 1]? = y[q]?) ∨
        (∀ q, i₀ ≤ q → q < j₀ → x[q]? = y[q + 1]?)) := by
  rw [typeBConfusable_def] at hB
  rcases hB with ⟨_, _, _, u, v, w, c, d', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := typeBConfusable_interval_shift_left u v w c d'
  · exact ⟨_, _, h1, h2, h3, h4, h5, h6, Or.inl h7⟩
  · exact ⟨_, _, h1, by omega, h3.symm, h4.symm, h5.symm,
      fun p hp ho ↦ (h6 p (by omega) ho).symm, Or.inr fun q hq hqj ↦ (h7 q hq hqj).symm⟩

private lemma split_three_take_drop {α : Type*} (l : List α) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    l = l.take m₁ ++ (l.drop m₁).take (m₂ - m₁) ++ l.drop m₂ := by
  have ht := List.take_append_drop m₁ (l.take m₂)
  rw [List.take_take, Nat.min_eq_left hm, List.drop_take] at ht; rw [ht, List.take_append_drop]

private lemma typeA_interval_of_diff {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < ([a] ++ d).length) (hj₀ : j₀ < ([a] ++ d).length)
    (hdiff_i : ([a] ++ d)[i₀]? ≠ (e ++ [compBit b])[i₀]?)
    (hdiff_j : ([a] ++ d)[j₀]? ≠ (e ++ [compBit b])[j₀]?)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?)
    (hA : List.TypeAConfusable ([a] ++ d) (e ++ [compBit b])) :
    i₀ ≤ j₀ ∧ ([a] ++ d).length = α.length + w.length + β.length ∧
      (∀ p, i₀ ≤ p → p ≤ j₀ → ([a] ++ d)[p]? ≠ (e ++ [compBit b])[p]?) ∧
      (∀ p, i₀ ≤ p → p + 2 ≤ j₀ → ([a] ++ d)[p]? = ([a] ++ d)[p + 2]?) := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  obtain ⟨iA, jA, hij, hjA, _, hdAi, hdAj, hdiff_in, heqA, halt⟩ :=
    typeAConfusable_interval_alt hA
  obtain ⟨rfl, rfl⟩ :=
    unique_diff_interval hi₀ hj₀ (by omega) hjA hdiff_i hdiff_j heq_out hdAi hdAj heqA
  exact ⟨hij, hxlen, hdiff_in, halt⟩

private lemma typeB_interval_of_diff {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < ([a] ++ d).length) (hj₀ : j₀ < ([a] ++ d).length)
    (hdiff_i : ([a] ++ d)[i₀]? ≠ (e ++ [compBit b])[i₀]?)
    (hdiff_j : ([a] ++ d)[j₀]? ≠ (e ++ [compBit b])[j₀]?)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?)
    (hB : TypeBConfusable ([a] ++ d) (e ++ [compBit b])) :
    i₀ + 2 ≤ j₀ ∧ ([a] ++ d).length = α.length + w.length + β.length ∧
      ((∀ q, i₀ ≤ q → q < j₀ → ([a] ++ d)[q + 1]? = (e ++ [compBit b])[q]?) ∨
        (∀ q, i₀ ≤ q → q < j₀ → ([a] ++ d)[q]? = (e ++ [compBit b])[q + 1]?)) := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  obtain ⟨iB, jB, hij, hjB, _, hdBi, hdBj, heqB, hshift⟩ := typeBConfusable_interval_shift hB
  obtain ⟨rfl, rfl⟩ :=
    unique_diff_interval hi₀ hj₀ (by omega) hjB hdiff_i hdiff_j heq_out hdBi hdBj heqB
  exact ⟨hij, hxlen, hshift⟩

/-- Appendix E Claim `\ref{clm_part1}` (`L1926–1934`). -/
theorem clm_part1 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ : ℕ}
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?) :
    (j₀ ≤ α.length + w.length → HasPeriodLe 2 β) ∧
      (α.length ≤ i₀ + 1 → HasPeriodLe 2 α) :=
  ⟨fun hj ↦ by simpa using beta_drop_period_of_eq_out hdb hae le_rfl (m := 0) (by omega) heq_out,
   fun hi ↦ by simpa using alpha_take_period_of_eq_out hdb hae le_rfl (by omega) le_rfl heq_out⟩

private lemma typeA_tail_alt_absurd {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ r : ℕ} (hr3 : r + 3 < β.length)
    (hdiff : ([a] ++ d)[1 + α.length + w.length + r]? ≠
      (e ++ [compBit b])[1 + α.length + w.length + r]?)
    (halt : ∀ p, i₀ ≤ p → p + 2 ≤ j₀ → ([a] ++ d)[p]? = ([a] ++ d)[p + 2]?)
    (hpi : i₀ ≤ 1 + α.length + w.length + r) (hpj : 1 + α.length + w.length + r + 2 ≤ j₀) :
    False := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  exact hdiff (by
    rw [halt _ hpi hpj, show 1 + α.length + w.length + r + 2 = 1 + α.length + w.length + (r + 2)
        by omega, getElem?_xtilde_beta hdb (by omega), ← getElem?_ytilde_beta hae (by omega),
      show α.length + w.length + (r + 1) = 1 + α.length + w.length + r by omega])

private lemma typeA_head_alt_absurd {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ p : ℕ} (hp_ub : p + 1 < α.length) (hj₀ : j₀ < ([a] ++ d).length)
    (hdiff : ([a] ++ d)[p]? ≠ (e ++ [compBit b])[p]?)
    (halt : ∀ q, i₀ ≤ q → q + 2 ≤ j₀ → ([a] ++ d)[q]? = ([a] ++ d)[q + 2]?)
    (hpi : i₀ ≤ p) (hpj : p + 2 ≤ j₀) : False := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  exact hdiff (by
    rw [halt p hpi hpj, show p + 2 = (p + 1) + 1 by omega,
      getElem?_xtilde_alpha hdb hp_ub (by omega), ← getElem?_ytilde_alpha hae hp_ub])

/-- Appendix E Claim `\ref{clm_part2}` (`L1936–1942`). -/
theorem clm_part2 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < ([a] ++ d).length) (hj₀ : j₀ < ([a] ++ d).length)
    (hdiff_i : ([a] ++ d)[i₀]? ≠ (e ++ [compBit b])[i₀]?)
    (hdiff_j : ([a] ++ d)[j₀]? ≠ (e ++ [compBit b])[j₀]?)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?)
    (hA : List.TypeAConfusable ([a] ++ d) (e ++ [compBit b]))
    (hi_ge : 1 + α.length + w.length ≤ i₀) :
    ∃ p₁ p₂ : List (ZMod 2), β = p₁ ++ p₂ ∧ HasPeriodLe 2 p₁ ∧ HasPeriodLe 2 p₂ := by
  obtain ⟨hij, hxlen, _, halt⟩ :=
    typeA_interval_of_diff hdb hae hi₀ hj₀ hdiff_i hdiff_j heq_out hA
  have hj_le : j₀ ≤ i₀ + 1 := by_contra fun hgt ↦
    typeA_tail_alt_absurd hdb hae (r := i₀ - (1 + α.length + w.length)) (by omega)
      (by simpa [show 1 + α.length + w.length + (i₀ - (1 + α.length + w.length)) = i₀ by omega]
        using hdiff_i) halt (by omega) (by omega)
  let m := j₀ - (α.length + w.length)
  have hm_per : HasPeriodLe 2 (β.take m) := by
    simpa using beta_slice_period_of_eq_out hdb hae (l := 2) (m₁ := 0) (m₂ := m) le_rfl
      (by omega) (Or.inr (by omega)) heq_out
  exact ⟨β.take m, β.drop m, (List.take_append_drop m β).symm, hm_per,
    beta_drop_period_of_eq_out hdb hae le_rfl (by omega) heq_out⟩

/-- Appendix E Claim `\ref{clm_part3}` (`L1944–1950`). -/
theorem clm_part3 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < ([a] ++ d).length) (hj₀ : j₀ < ([a] ++ d).length)
    (hdiff_i : ([a] ++ d)[i₀]? ≠ (e ++ [compBit b])[i₀]?)
    (hdiff_j : ([a] ++ d)[j₀]? ≠ (e ++ [compBit b])[j₀]?)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?)
    (hA : List.TypeAConfusable ([a] ++ d) (e ++ [compBit b]))
    (hi_le : i₀ ≤ α.length + w.length) (hj_ge : 1 + α.length + w.length ≤ j₀) :
    ∃ p₁ p₂ : List (ZMod 2), β = p₁ ++ p₂ ∧ HasPeriodLe 2 p₁ ∧ HasPeriodLe 2 p₂ := by
  obtain ⟨hij, hxlen, hdiff_in, halt⟩ :=
    typeA_interval_of_diff hdb hae hi₀ hj₀ hdiff_i hdiff_j heq_out hA
  have hj_ub : j₀ ≤ 1 + α.length + w.length + 1 := by_contra fun hgt ↦
    typeA_tail_alt_absurd hdb hae (r := 0) (by omega)
      (hdiff_in (1 + α.length + w.length) (by omega) (by omega)) halt (by omega) (by omega)
  exact ⟨β.take 2, β.drop 2, (List.take_append_drop 2 β).symm,
    hasPeriodLe_of_length_le (by simp),
    beta_drop_period_of_eq_out hdb hae le_rfl (by omega) heq_out⟩

/-- Appendix E Claim `\ref{clm_part4}` (`L1953–1956`). -/
theorem clm_part4 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < ([a] ++ d).length) (hj₀ : j₀ < ([a] ++ d).length)
    (hdiff_i : ([a] ++ d)[i₀]? ≠ (e ++ [compBit b])[i₀]?)
    (hdiff_j : ([a] ++ d)[j₀]? ≠ (e ++ [compBit b])[j₀]?)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?)
    (hA : List.TypeAConfusable ([a] ++ d) (e ++ [compBit b]))
    (hs3 : 3 ≤ α.length)
    (hcase : j₀ ≤ α.length - 2 ∨ (i₀ ≤ α.length - 2 ∧ α.length - 1 ≤ j₀)) :
    ∃ p₁ p₂ : List (ZMod 2), α = p₁ ++ p₂ ∧ HasPeriodLe 2 p₁ ∧ HasPeriodLe 2 p₂ := by
  obtain ⟨hij, hxlen, hdiff_in, halt⟩ :=
    typeA_interval_of_diff hdb hae hi₀ hj₀ hdiff_i hdiff_j heq_out hA
  rcases hcase with hj_le | ⟨hi_le, hj_ge⟩
  · have hj_ub : j₀ ≤ i₀ + 1 := by_contra fun hgt ↦
      typeA_head_alt_absurd hdb hae (by omega) hj₀ hdiff_i halt le_rfl (by omega)
    exact ⟨α.take (i₀ + 1), α.drop (i₀ + 1), (List.take_append_drop (i₀ + 1) α).symm,
      alpha_take_period_of_eq_out hdb hae le_rfl le_rfl (by omega) heq_out,
      by have h := alpha_slice_period_of_eq_out hdb hae (m₁ := i₀ + 1) (m₂ := α.length) le_rfl
           le_rfl (Or.inl (by omega)) heq_out
         rwa [List.take_of_length_le (by simp)] at h⟩
  · have hi_lb : α.length - 2 ≤ i₀ := by_contra fun hlt ↦
      typeA_head_alt_absurd hdb hae (by omega) hj₀
        (hdiff_in (α.length - 3) (by omega) (by omega)) halt (by omega) (by omega)
    exact ⟨α.take (α.length - 2), α.drop (α.length - 2),
      (List.take_append_drop (α.length - 2) α).symm,
      alpha_take_period_of_eq_out hdb hae le_rfl (by omega) (by omega) heq_out,
      hasPeriodLe_of_length_le (by simp; omega)⟩

/-- Appendix E Claim `\ref{clm_part5}` (`L1958–1971`). -/
theorem clm_part5 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < ([a] ++ d).length) (hj₀ : j₀ < ([a] ++ d).length)
    (hdiff_i : ([a] ++ d)[i₀]? ≠ (e ++ [compBit b])[i₀]?)
    (hdiff_j : ([a] ++ d)[j₀]? ≠ (e ++ [compBit b])[j₀]?)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?)
    (hB : TypeBConfusable ([a] ++ d) (e ++ [compBit b]))
    (hi_le : i₀ ≤ α.length + w.length) (hj_ge : 1 + α.length + w.length ≤ j₀) :
    (∃ (b₀ : ZMod 2) (p₁ p₂ : List (ZMod 2)),
      β = [b₀] ++ p₁ ++ p₂ ∧ HasPeriodLe 2 p₁ ∧ HasPeriodLe 2 p₂) ∨
    (∃ p₁ p₂ : List (ZMod 2), β = p₁ ++ p₂ ∧ HasPeriodLe 3 p₁ ∧ HasPeriodLe 3 p₂) := by
  obtain ⟨hij, hxlen, hshift⟩ :=
    typeB_interval_of_diff hdb hae hi₀ hj₀ hdiff_i hdiff_j heq_out hB
  let m := j₀ - (α.length + w.length)
  have hm_lt : m < β.length := by omega
  have hp3 := beta_drop_period_of_eq_out hdb hae le_rfl (m := m) (by omega) heq_out
  rcases hshift with hB1 | hB2
  · left
    have h1 : β.take m = [β[0]'(by omega)] ++ (β.drop 1).take (m - 1) := by
      rcases β with _ | ⟨b₀, bs⟩
      · simp at hm_lt
      · rw [show m = (m - 1) + 1 by omega, List.take_succ_cons]; simp
    exact ⟨β[0]'(by omega), (β.drop 1).take (m - 1), β.drop m,
      by rw [← h1, List.take_append_drop],
      beta_mid_shift1 hdb hae (by omega) (by omega) (by omega) (by omega) hB1, hp3⟩
  · right
    have hm3 := beta_mid_shift3 hdb hae (m₁ := 0) (m₂ := m) (by omega) (by omega) (by omega) hB2
    rw [List.drop_zero, Nat.sub_zero] at hm3
    exact ⟨β.take m, β.drop m, (List.take_append_drop m β).symm, hm3, hp3.mono (by omega)⟩

/-- Appendix E Claim `\ref{clm_part6}` (`L1973–1981`). -/
theorem clm_part6 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < ([a] ++ d).length) (hj₀ : j₀ < ([a] ++ d).length)
    (hdiff_i : ([a] ++ d)[i₀]? ≠ (e ++ [compBit b])[i₀]?)
    (hdiff_j : ([a] ++ d)[j₀]? ≠ (e ++ [compBit b])[j₀]?)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?)
    (hB : TypeBConfusable ([a] ++ d) (e ++ [compBit b]))
    (hi_ge : 1 + α.length + w.length ≤ i₀) :
    ∃ p₁ p₂ p₃ : List (ZMod 2),
      β = p₁ ++ p₂ ++ p₃ ∧ HasPeriodLe 3 p₁ ∧ HasPeriodLe 3 p₂ ∧ HasPeriodLe 3 p₃ := by
  obtain ⟨hij, hxlen, hshift⟩ :=
    typeB_interval_of_diff hdb hae hi₀ hj₀ hdiff_i hdiff_j heq_out hB
  let m₁ := i₀ - (α.length + w.length) + 1; let m₂ := j₀ - (α.length + w.length)
  have hm₁ : HasPeriodLe 3 (β.take m₁) := by
    simpa using beta_slice_period_of_eq_out hdb hae (l := 3) (m₁ := 0) (m₂ := m₁) (by omega)
      (by omega) (Or.inr (by omega)) heq_out
  refine ⟨β.take m₁, (β.drop m₁).take (m₂ - m₁), β.drop m₂, split_three_take_drop β (by omega),
    hm₁, ?_, beta_drop_period_of_eq_out hdb hae (by omega) (by omega) heq_out⟩
  rcases hshift with hB1 | hB2
  · exact beta_mid_shift1 hdb hae (by omega) (by omega) (by omega) (by omega) hB1
  · exact beta_mid_shift3 hdb hae (by omega) (by omega) (by omega) hB2

/-- Appendix E Claim `\ref{clm_part7}` (`L1984–1994`). -/
theorem clm_part7 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    {i₀ j₀ : ℕ} (hi₀ : i₀ < ([a] ++ d).length) (hj₀ : j₀ < ([a] ++ d).length)
    (hdiff_i : ([a] ++ d)[i₀]? ≠ (e ++ [compBit b])[i₀]?)
    (hdiff_j : ([a] ++ d)[j₀]? ≠ (e ++ [compBit b])[j₀]?)
    (heq_out : ∀ p, p < ([a] ++ d).length → (p < i₀ ∨ j₀ < p) →
      ([a] ++ d)[p]? = (e ++ [compBit b])[p]?)
    (hB : TypeBConfusable ([a] ++ d) (e ++ [compBit b]))
    (hs4 : 4 ≤ α.length) :
    ((i₀ ≤ α.length - 2 ∧ α.length - 1 ≤ j₀) →
      (∃ (p₁ p₂ : List (ZMod 2)) (c : ZMod 2),
        α = p₁ ++ p₂ ++ [c] ∧ HasPeriodLe 2 p₁ ∧ HasPeriodLe 2 p₂) ∨
      (∃ p₁ p₂ : List (ZMod 2), α = p₁ ++ p₂ ∧ HasPeriodLe 3 p₁ ∧ HasPeriodLe 3 p₂)) ∧
    (j₀ ≤ α.length - 2 →
      ∃ p₁ p₂ p₃ : List (ZMod 2),
        α = p₁ ++ p₂ ++ p₃ ∧ HasPeriodLe 3 p₁ ∧ HasPeriodLe 3 p₂ ∧ HasPeriodLe 3 p₃) := by
  obtain ⟨hij, hxlen, hshift⟩ :=
    typeB_interval_of_diff hdb hae hi₀ hj₀ hdiff_i hdiff_j heq_out hB
  constructor
  · rintro ⟨hi_le, hj_ge⟩
    let m := i₀ + 1
    have hp1 := alpha_take_period_of_eq_out hdb hae le_rfl le_rfl (by omega) heq_out
    rcases hshift with hB1 | hB2
    · left
      have hα_eq : α = α.take m ++ (α.drop m).take (α.length - 1 - m) ++
          [α[α.length - 1]'(by omega)] := by
        have h := List.getElem_cons_drop (as := α) (i := α.length - 1) (by omega)
        rw [List.drop_eq_nil_iff.mpr (by omega)] at h
        rw [h]; exact split_three_take_drop α (by omega)
      exact ⟨α.take m, (α.drop m).take (α.length - 1 - m), α[α.length - 1]'(by omega),
        hα_eq, hp1, alpha_mid_shift1 hdb hae (by omega) (by omega) (by omega) (by omega) hB1⟩
    · right
      have hm3 := alpha_mid_shift3 hdb hae (m₁ := m) (m₂ := α.length)
        le_rfl (by omega) (by omega) hB2
      rw [List.take_of_length_le (by simp)] at hm3
      exact ⟨α.take m, α.drop m, (List.take_append_drop m α).symm, hp1.mono (by omega), hm3⟩
  · intro hj_le
    let m₁ := i₀ + 1; let m₂ := j₀
    have hm₂ : HasPeriodLe 3 (α.drop m₂) := by
      have h := alpha_slice_period_of_eq_out hdb hae (l := 3) (m₁ := m₂) (m₂ := α.length)
        (by omega) le_rfl (Or.inl le_rfl) heq_out
      rwa [List.take_of_length_le (by simp)] at h
    refine ⟨α.take m₁, (α.drop m₁).take (m₂ - m₁), α.drop m₂, split_three_take_drop α (by omega),
      alpha_take_period_of_eq_out hdb hae (by omega) le_rfl (by omega) heq_out, ?_, hm₂⟩
    rcases hshift with hB1 | hB2
    · exact alpha_mid_shift1 hdb hae (by omega) (by omega) (by omega) (by omega) hB1
    · exact alpha_mid_shift3 hdb hae (by omega) (by omega) (by omega) hB2

/-! ### 5. Lemmas `\ref{lem_part1}` and `\ref{lem_part2}` and symmetric duals -/

/-- Lemma `\ref{lem_part1}` (`L985`): if `d b = α w β` and `ā e = α w̄ β` and `a d` and
`e b̄` are Type-A confusable, then `α = p₁' p₂'` and `β = p₁ p₂` where all four sequences have
period at most `2`. -/
theorem lem_part1 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    (hA2 : List.TypeAConfusable ([a] ++ d) (e ++ [compBit b])) :
    (∃ p₁' p₂' : List (ZMod 2), α = p₁' ++ p₂' ∧ HasPeriodLe 2 p₁' ∧ HasPeriodLe 2 p₂') ∧
      (∃ p₁ p₂ : List (ZMod 2), β = p₁ ++ p₂ ∧ HasPeriodLe 2 p₁ ∧ HasPeriodLe 2 p₂) := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  obtain ⟨i₀, j₀, hij, hj₀, _, hdi, hdj, _, heq_out, _⟩ := typeAConfusable_interval_alt hA2
  refine ⟨?_, ?_⟩
  · by_cases hs3 : α.length < 3
    · exact ⟨α, [], by simp, hasPeriodLe_of_length_le (by omega), hasPeriodLe_nil 2⟩
    · by_cases hi : α.length ≤ i₀ + 1
      · exact ⟨α, [], by simp, (clm_part1 hdb hae heq_out).2 hi, hasPeriodLe_nil 2⟩
      · exact clm_part4 hdb hae (by omega) hj₀ hdi hdj heq_out hA2 (by omega) (by omega)
  · by_cases hj : j₀ ≤ α.length + w.length
    · exact ⟨β, [], by simp, (clm_part1 hdb hae heq_out).1 hj, hasPeriodLe_nil 2⟩
    · by_cases hi : 1 + α.length + w.length ≤ i₀
      · exact clm_part2 hdb hae (by omega) hj₀ hdi hdj heq_out hA2 hi
      · exact clm_part3 hdb hae (by omega) hj₀ hdi hdj heq_out hA2 (by omega) (by omega)

/-- Lemma `\ref{lem_part2}` (`L989`): if `d b = α w β` and `ā e = α w̄ β` and `a d` and
`e b̄` are Type-B confusable, then `α = p₁' p₂' p₃'` and `β = p₁ p₂ p₃` where all six sequences
have period at most `3`. -/
theorem lem_part2 {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (hdb : d ++ [b] = α ++ w ++ β) (hae : [compBit a] ++ e = α ++ compWord w ++ β)
    (hB2 : TypeBConfusable ([a] ++ d) (e ++ [compBit b])) :
    (∃ p₁' p₂' p₃' : List (ZMod 2),
      α = p₁' ++ p₂' ++ p₃' ∧ HasPeriodLe 3 p₁' ∧ HasPeriodLe 3 p₂' ∧ HasPeriodLe 3 p₃') ∧
    (∃ p₁ p₂ p₃ : List (ZMod 2),
      β = p₁ ++ p₂ ++ p₃ ∧ HasPeriodLe 3 p₁ ∧ HasPeriodLe 3 p₂ ∧ HasPeriodLe 3 p₃) := by
  obtain ⟨hxlen, _⟩ := length_xtilde_ytilde hdb hae
  obtain ⟨i₀, j₀, hij, hj₀, _, hdi, hdj, heq_out, _⟩ := typeBConfusable_interval_shift hB2
  refine ⟨?_, ?_⟩
  · by_cases hs4 : α.length < 4
    · exact ⟨α, [], [], by simp, hasPeriodLe_of_length_le (by omega),
        hasPeriodLe_nil 3, hasPeriodLe_nil 3⟩
    · by_cases hi : α.length ≤ i₀ + 1
      · exact ⟨α, [], [], by simp, ((clm_part1 hdb hae heq_out).2 hi).mono (by omega),
          hasPeriodLe_nil 3, hasPeriodLe_nil 3⟩
      · have h7 := clm_part7 hdb hae (by omega) hj₀ hdi hdj heq_out hB2 (by omega)
        by_cases hj : α.length - 1 ≤ j₀
        · rcases h7.1 ⟨by omega, hj⟩ with ⟨p₁, p₂, c, rfl, hp1, hp2⟩ | ⟨p₁, p₂, rfl, hp1, hp2⟩
          · exact ⟨p₁, p₂, [c], rfl, hp1.mono (by omega), hp2.mono (by omega),
              hasPeriodLe_singleton (by omega) c⟩
          · exact ⟨p₁, p₂, [], by simp, hp1, hp2, hasPeriodLe_nil 3⟩
        · exact h7.2 (by omega)
  · by_cases hj : j₀ ≤ α.length + w.length
    · exact ⟨β, [], [], by simp, ((clm_part1 hdb hae heq_out).1 hj).mono (by omega),
        hasPeriodLe_nil 3, hasPeriodLe_nil 3⟩
    · by_cases hi : 1 + α.length + w.length ≤ i₀
      · exact clm_part6 hdb hae (by omega) hj₀ hdi hdj heq_out hB2 hi
      · rcases clm_part5 hdb hae (by omega) hj₀ hdi hdj heq_out hB2 (by omega) (by omega) with
          ⟨b₀, p₁, p₂, rfl, hp1, hp2⟩ | ⟨p₁, p₂, rfl, hp1, hp2⟩
        · exact ⟨[b₀], p₁, p₂, by simp, hasPeriodLe_singleton (by omega) b₀,
            hp1.mono (by omega), hp2.mono (by omega)⟩
        · exact ⟨p₁, p₂, [], by simp, hp1, hp2, hasPeriodLe_nil 3⟩

private lemma isAlternating_reverse {w : List (ZMod 2)} (hw : IsAlternating w) :
    IsAlternating w.reverse := by
  rw [isAlternating_def]
  rcases isAlternating_getElem_eq hw with ⟨a, hget⟩
  refine ⟨if w.length % 2 = 0 then compBit a else a,
    List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_⟩
  rw [List.getElem_altWord _ _ _ i (by simpa using hi1),
    List.getElem_reverse (by simpa using hi1), hget _ (by simp at hi1; omega)]
  simp only [List.length_reverse] at hi1
  rcases Nat.mod_two_eq_zero_or_one w.length with hw2 | hw2 <;>
    rcases Nat.mod_two_eq_zero_or_one i with hi2' | hi2' <;>
    simp [show (w.length - 1 - i) % 2 = (w.length + 1 + i) % 2 by omega, hw2, hi2',
      Nat.add_mod, compBit_compBit]

private lemma compWord_reverse (w : List (ZMod 2)) :
    (compWord w).reverse = compWord w.reverse := by simp [compWord_def, List.map_reverse]

private lemma typeAConfusable_reverse {x y : List (ZMod 2)} :
    List.TypeAConfusable x.reverse y.reverse ↔ List.TypeAConfusable x y := by
  have fwd : ∀ {s t : List (ZMod 2)}, List.TypeAConfusable s t →
      List.TypeAConfusable s.reverse t.reverse := fun h ↦ by
    rw [typeAConfusable_iff_isAlternating] at h ⊢
    rcases h with ⟨u, v, w, hwk, hw, rfl, rfl⟩
    exact ⟨v.reverse, u.reverse, w.reverse, by simpa using hwk, isAlternating_reverse hw,
      by simp [List.append_assoc], by simp [compWord_reverse, List.append_assoc]⟩
  exact ⟨fun h ↦ by simpa using fwd h, fwd⟩

private lemma typeBConfusable_reverse {x y : List (ZMod 2)} :
    TypeBConfusable x.reverse y.reverse ↔ TypeBConfusable x y := by
  have fwd : ∀ {s t : List (ZMod 2)}, TypeBConfusable s t →
      TypeBConfusable s.reverse t.reverse := fun h ↦ by
    rw [typeBConfusable_def] at h ⊢
    rcases h with ⟨hne, hlen, h3, u, v, w, c, d', hcases⟩
    refine ⟨fun heq ↦ hne (List.reverse_injective heq), by simp at hlen ⊢; omega,
      by simp at h3 ⊢; omega, w.reverse, v.reverse, u.reverse, compBit d', compBit c, ?_⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨by simp [compBit_compBit, List.append_assoc],
        by simp [compBit_compBit, List.append_assoc]⟩
    · exact Or.inl ⟨by simp [compBit_compBit, List.append_assoc],
        by simp [compBit_compBit, List.append_assoc]⟩
  exact ⟨fun h ↦ by simpa using fwd h, fwd⟩

/-- Symmetric dual of `\ref{lem_part1}` (`L994`): if `a d = α w β` and `e b̄ = α w̄ β` and
`d b` and `ā e` are Type-A confusable, then `α = p₁' p₂'` and `β = p₁ p₂` where all four
sequences have period at most `2`. -/
theorem lem_part1_symm {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (had : [a] ++ d = α ++ w ++ β) (heb : e ++ [compBit b] = α ++ compWord w ++ β)
    (hA1 : List.TypeAConfusable (d ++ [b]) ([compBit a] ++ e)) :
    (∃ p₁' p₂' : List (ZMod 2), α = p₁' ++ p₂' ∧ HasPeriodLe 2 p₁' ∧ HasPeriodLe 2 p₂') ∧
      (∃ p₁ p₂ : List (ZMod 2), β = p₁ ++ p₂ ∧ HasPeriodLe 2 p₁ ∧ HasPeriodLe 2 p₂) := by
  obtain ⟨⟨q₁, q₂, hβr, hq1, hq2⟩, ⟨q₁', q₂', hαr, hq1', hq2'⟩⟩ := lem_part1
    (by simpa [List.append_assoc] using congrArg List.reverse had)
    (by simpa [compWord_reverse, List.append_assoc] using congrArg List.reverse heb)
    (by simpa using typeAConfusable_reverse.mpr hA1)
  exact ⟨⟨q₂'.reverse, q₁'.reverse, by simpa using congrArg List.reverse hαr,
      hq2'.reverse, hq1'.reverse⟩,
    ⟨q₂.reverse, q₁.reverse, by simpa using congrArg List.reverse hβr, hq2.reverse, hq1.reverse⟩⟩

/-- Symmetric dual of `\ref{lem_part2}` (`L994`): if `a d = α w β` and `e b̄ = α w̄ β` and
`d b` and `ā e` are Type-B confusable, then `α = p₁' p₂' p₃'` and `β = p₁ p₂ p₃` where all six
sequences have period at most `3`. -/
theorem lem_part2_symm {a b : ZMod 2} {d e α w β : List (ZMod 2)}
    (had : [a] ++ d = α ++ w ++ β) (heb : e ++ [compBit b] = α ++ compWord w ++ β)
    (hB1 : TypeBConfusable (d ++ [b]) ([compBit a] ++ e)) :
    (∃ p₁' p₂' p₃' : List (ZMod 2),
      α = p₁' ++ p₂' ++ p₃' ∧ HasPeriodLe 3 p₁' ∧ HasPeriodLe 3 p₂' ∧ HasPeriodLe 3 p₃') ∧
    (∃ p₁ p₂ p₃ : List (ZMod 2),
      β = p₁ ++ p₂ ++ p₃ ∧ HasPeriodLe 3 p₁ ∧ HasPeriodLe 3 p₂ ∧ HasPeriodLe 3 p₃) := by
  obtain ⟨⟨q₁, q₂, q₃, hβr, hq1, hq2, hq3⟩, ⟨q₁', q₂', q₃', hαr, hq1', hq2', hq3'⟩⟩ := lem_part2
    (by simpa [List.append_assoc] using congrArg List.reverse had)
    (by simpa [compWord_reverse, List.append_assoc] using congrArg List.reverse heb)
    (by simpa using typeBConfusable_reverse.mpr hB1)
  exact ⟨⟨q₃'.reverse, q₂'.reverse, q₁'.reverse,
      by simpa [List.append_assoc] using congrArg List.reverse hαr,
      hq3'.reverse, hq2'.reverse, hq1'.reverse⟩,
    ⟨q₃.reverse, q₂.reverse, q₁.reverse,
      by simpa [List.append_assoc] using congrArg List.reverse hβr,
      hq3.reverse, hq2.reverse, hq1.reverse⟩⟩

/-! ### 6. Window-length bounds `(\ref{eq:7p})` (`7P + 1`) and `N = 6` (`5P + 1`) -/

private lemma length_le_two_mul_of_parts {l P : ℕ} {full t : List (ZMod 2)}
    (hfree : full.IsBoundedPeriodFree l P) (ht : t <:+: full)
    (hp : ∃ p₁ p₂ : List (ZMod 2), t = p₁ ++ p₂ ∧ HasPeriodLe l p₁ ∧ HasPeriodLe l p₂) :
    t.length ≤ 2 * P := by
  rcases hp with ⟨p₁, p₂, rfl, hp1, hp2⟩
  have h1 := hp1.length_le_of_isBoundedPeriodFree (List.IsInfix.trans ⟨[], p₂, by simp⟩ ht) hfree
  have h2 := hp2.length_le_of_isBoundedPeriodFree (List.IsInfix.trans ⟨p₁, [], by simp⟩ ht) hfree
  simp only [List.length_append]; omega

private lemma length_le_three_mul_of_parts {l P : ℕ} {full t : List (ZMod 2)}
    (hfree : full.IsBoundedPeriodFree l P) (ht : t <:+: full)
    (hp : ∃ p₁ p₂ p₃ : List (ZMod 2),
      t = p₁ ++ p₂ ++ p₃ ∧ HasPeriodLe l p₁ ∧ HasPeriodLe l p₂ ∧ HasPeriodLe l p₃) :
    t.length ≤ 3 * P := by
  rcases hp with ⟨p₁, p₂, p₃, rfl, hp1, hp2, hp3⟩
  have h1 := hp1.length_le_of_isBoundedPeriodFree
    (List.IsInfix.trans ⟨[], p₂ ++ p₃, by simp⟩ ht) hfree
  have h2 := hp2.length_le_of_isBoundedPeriodFree
    (List.IsInfix.trans ⟨p₁, p₃, by simp⟩ ht) hfree
  have h3 := hp3.length_le_of_isBoundedPeriodFree
    (List.IsInfix.trans ⟨p₁ ++ p₂, [], by simp⟩ ht) hfree
  simp only [List.length_append]; omega

private lemma parts2_to_parts3 {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) {u : List (ZMod 2)}
    (h : ∃ p₁ p₂ : List (ZMod 2), u = p₁ ++ p₂ ∧ HasPeriodLe l₁ p₁ ∧ HasPeriodLe l₁ p₂) :
    ∃ p₁ p₂ p₃ : List (ZMod 2),
      u = p₁ ++ p₂ ++ p₃ ∧ HasPeriodLe l₂ p₁ ∧ HasPeriodLe l₂ p₂ ∧ HasPeriodLe l₂ p₃ := by
  rcases h with ⟨p₁, p₂, rfl, hp1, hp2⟩
  exact ⟨p₁, p₂, [], by simp, hp1.mono hl, hp2.mono hl, hasPeriodLe_nil l₂⟩

private lemma mid_le_mul_of_decomps {n l k P : ℕ} (hl : 2 ≤ l) {x y : Fin n → ZMod 2}
    (hx : x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P)
    (hy : y ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P)
    {midx midy : List (ZMod 2)} (hmx : midx <:+: List.ofFn x) (hmy : midy <:+: List.ofFn y)
    (hA : List.TypeAConfusable midx midy)
    (hparts : ∀ {α w β : List (ZMod 2)}, midx = α ++ w ++ β → midy = α ++ compWord w ++ β →
      ((List.ofFn x).IsBoundedPeriodFree l P → α <:+: List.ofFn x → α.length ≤ k * P) ∧
      ((List.ofFn x).IsBoundedPeriodFree l P → β <:+: List.ofFn x → β.length ≤ k * P)) :
    midx.length ≤ (2 * k + 1) * P := by
  rw [typeAConfusable_iff_isAlternating] at hA
  rcases hA with ⟨α, β, w, _, hw_alt, hdx, hdy⟩
  obtain ⟨hα, hβ⟩ := hparts hdx hdy
  rw [Set.mem_boundedPeriodFreeSet_iff] at hx hy
  have hα_len := hα hx (List.IsInfix.trans ⟨[], w ++ β, by simp [hdx]⟩ hmx)
  have hβ_len := hβ hx (List.IsInfix.trans ⟨α ++ w, [], by simp [hdx]⟩ hmx)
  have hwin : compWord w <:+: List.ofFn y :=
    List.IsInfix.trans ⟨α, β, by simp [hdy, List.append_assoc]⟩ hmy
  have hlw : w.length ≤ P := by
    simpa [length_compWord] using
      ((IsAlternating.hasPeriodLe_two hw_alt).compWord.mono hl).length_le_of_isBoundedPeriodFree
        hwin hy
  rw [hdx]; simp only [List.length_append]
  rw [Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.one_mul]; omega

private lemma typeA_or_typeB_of_one_le_inter {x y : List (ZMod 2)} (hlen : x.length = y.length)
    (hne : x ≠ y) (h1 : 1 ≤ (List.insertionBall x 1 ∩ List.insertionBall y 1).card) :
    List.TypeAConfusable x y ∨ TypeBConfusable x y := by
  have hle := List.card_inter_insertionBall_one_le_two hlen hne
  rcases show (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 2 ∨
      (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 by omega with h2 | h1'
  · exact Or.inl ((lem_typA rfl hlen.symm hne).mp h2)
  · exact Or.inr (lem_typB rfl hlen.symm h1')

/-- Equation `(\ref{eq:7p})` (`L997–999`): for `x, y ∈ R(n, 3, P)` decomposing as
`x = u a d b v`, `y = u ā e b̄ v` with distinct `1`-shifted endpoints and
`5 ≤ |I₂(x) ∩ I₂(y)|`, the differing window satisfies `|a d b| = |ā e b̄| ≤ 7 * P + 1`. -/
theorem diff_window_length_le_seven_P_add_one {n P : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 3 P)
    (hy : y ∈ Set.boundedPeriodFreeSet (ZMod 2) n 3 P)
    {u d e v : List (ZMod 2)} {a b : ZMod 2} (hde : d.length = e.length)
    (hx_eq : List.ofFn x = u ++ [a] ++ d ++ [b] ++ v)
    (hy_eq : List.ofFn y = u ++ [compBit a] ++ e ++ [compBit b] ++ v)
    (h1 : [a] ++ d ≠ e ++ [compBit b]) (h2 : d ++ [b] ≠ [compBit a] ++ e)
    (h5 : 5 ≤ (List.insertionBall (List.ofFn x) 2 ∩
      List.insertionBall (List.ofFn y) 2).card) :
    ([a] ++ d ++ [b]).length = ([compBit a] ++ e ++ [compBit b]).length ∧
      ([a] ++ d ++ [b]).length ≤ 7 * P + 1 := by
  refine ⟨by simp [hde], ?_⟩
  have hS5 : 5 ≤ (List.insertionBall ([a] ++ d ++ [b]) 2 ∩
      List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2).card := by
    rwa [hx_eq, hy_eq, card_inter_insertionBall_two_wrap_diff_ends u v hde h1 h2] at h5
  rcases eq_S_of_five_le_card hde h1 h2 hS5 with ⟨hA1_c, hAB2_c⟩ | ⟨hA2_c, hAB1_c⟩
  · have hmid := mid_le_mul_of_decomps (k := 3) (by omega) hx hy
      ⟨u ++ [a], v, by rw [hx_eq]; simp [List.append_assoc]⟩
      ⟨u, [compBit b] ++ v, by rw [hy_eq]; simp [List.append_assoc]⟩
      ((lem_typA rfl (by simp [hde]) h2).mp hA1_c) fun hdb hae ↦ by
      rcases typeA_or_typeB_of_one_le_inter (by simp [hde]) h1 hAB2_c with hA2 | hB2
      · have hp := lem_part1 hdb hae hA2
        exact ⟨fun hf hi ↦ length_le_three_mul_of_parts hf hi (parts2_to_parts3 (by omega) hp.1),
          fun hf hi ↦ length_le_three_mul_of_parts hf hi (parts2_to_parts3 (by omega) hp.2)⟩
      · have hp := lem_part2 hdb hae hB2
        exact ⟨fun hf hi ↦ length_le_three_mul_of_parts hf hi hp.1,
          fun hf hi ↦ length_le_three_mul_of_parts hf hi hp.2⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hmid ⊢; omega
  · have hmid := mid_le_mul_of_decomps (k := 3) (by omega) hx hy
      ⟨u, [b] ++ v, by rw [hx_eq]; simp [List.append_assoc]⟩
      ⟨u ++ [compBit a], v, by rw [hy_eq]; simp [List.append_assoc]⟩
      ((lem_typA rfl (by simp [hde]) h1).mp hA2_c) fun had heb ↦ by
      rcases typeA_or_typeB_of_one_le_inter (by simp [hde]) h2 hAB1_c with hA1 | hB1
      · have hp := lem_part1_symm had heb hA1
        exact ⟨fun hf hi ↦ length_le_three_mul_of_parts hf hi (parts2_to_parts3 (by omega) hp.1),
          fun hf hi ↦ length_le_three_mul_of_parts hf hi (parts2_to_parts3 (by omega) hp.2)⟩
      · have hp := lem_part2_symm had heb hB1
        exact ⟨fun hf hi ↦ length_le_three_mul_of_parts hf hi hp.1,
          fun hf hi ↦ length_le_three_mul_of_parts hf hi hp.2⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hmid ⊢; omega

private lemma decompose_diff_window_of_inter_one_empty {n : ℕ} {x y : Fin n → ZMod 2}
    (hne : x ≠ y)
    (h1 : List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1 = ∅) :
    ∃ (u d e v : List (ZMod 2)) (a b : ZMod 2), d.length = e.length ∧
      [a] ++ d ≠ e ++ [compBit b] ∧ d ++ [b] ≠ [compBit a] ++ e ∧
      List.ofFn x = u ++ [a] ++ d ++ [b] ++ v ∧
      List.ofFn y = u ++ [compBit a] ++ e ++ [compBit b] ++ v := by
  have hne_list : List.ofFn x ≠ List.ofFn y := fun h ↦ hne (List.ofFn_injective h)
  have not_inter : ∀ z, z ∈ List.insertionBall (List.ofFn x) 1 →
      z ∈ List.insertionBall (List.ofFn y) 1 → False := fun z hzx hzy ↦ by
    have hm := Finset.mem_inter.mpr ⟨hzx, hzy⟩; rw [h1] at hm; simp at hm
  rcases binary_two_sided_diff (by simp : (List.ofFn x).length = (List.ofFn y).length) hne_list
    with hA | ⟨u, d, e, v, a, b, hde, hxeq, hyeq⟩
  · have h2 := (lem_typA (List.length_ofFn : (List.ofFn x).length = n)
      (List.length_ofFn : (List.ofFn y).length = n) hne_list).mpr hA
    rw [h1] at h2; simp at h2
  · refine ⟨u, d, e, v, a, b, hde, ?_, ?_, hxeq, hyeq⟩ <;> intro heq
    · refine not_inter (u ++ [compBit a] ++ ([a] ++ d) ++ [b] ++ v) ?_ ?_
      · rw [List.mem_insertionBall_iff, hxeq]; exact ⟨by simp; omega, by simp [List.append_assoc]⟩
      · rw [List.mem_insertionBall_iff, hyeq, heq]
        exact ⟨by simp; omega, by simp [List.append_assoc]⟩
    · refine not_inter (u ++ [a] ++ (d ++ [b]) ++ [compBit b] ++ v) ?_ ?_
      · rw [List.mem_insertionBall_iff, hxeq]; exact ⟨by simp; omega, by simp [List.append_assoc]⟩
      · rw [List.mem_insertionBall_iff, hyeq, heq]
        exact ⟨by simp; omega, by simp [List.append_assoc]⟩

/-- Existence form of `(\ref{eq:7p})`: any distinct `x, y ∈ R(n, 3, P)` with
`I₁(x) ∩ I₁(y) = ∅` and `5 ≤ |I₂(x) ∩ I₂(y)|` admit a decomposition `x = u a d b v`,
`y = u ā e b̄ v` with distinct `1`-shifted endpoints and `|a d b| = |ā e b̄| ≤ 7 * P + 1`. -/
theorem exists_diff_window_le_seven_P_add_one {n P : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 3 P)
    (hy : y ∈ Set.boundedPeriodFreeSet (ZMod 2) n 3 P) (hne : x ≠ y)
    (h1 : List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1 = ∅)
    (h5 : 5 ≤ (List.insertionBall (List.ofFn x) 2 ∩
      List.insertionBall (List.ofFn y) 2).card) :
    ∃ (u d e v : List (ZMod 2)) (a b : ZMod 2), d.length = e.length ∧
      [a] ++ d ≠ e ++ [compBit b] ∧ d ++ [b] ≠ [compBit a] ++ e ∧
      List.ofFn x = u ++ [a] ++ d ++ [b] ++ v ∧
      List.ofFn y = u ++ [compBit a] ++ e ++ [compBit b] ++ v ∧
      ([a] ++ d ++ [b]).length = ([compBit a] ++ e ++ [compBit b]).length ∧
      ([a] ++ d ++ [b]).length ≤ 7 * P + 1 := by
  obtain ⟨u, d, e, v, a, b, hde, hne1, hne2, hxeq, hyeq⟩ :=
    decompose_diff_window_of_inter_one_empty hne h1
  obtain ⟨hlen, hle⟩ := diff_window_length_le_seven_P_add_one hx hy hde hxeq hyeq hne1 hne2 h5
  exact ⟨u, d, e, v, a, b, hde, hne1, hne2, hxeq, hyeq, hlen, hle⟩

/-- `N = 6` remark bound (`L1050–1052`): for `x, y ∈ R(n, 2, P)` decomposing as
`x = u a d b v`, `y = u ā e b̄ v` with distinct `1`-shifted endpoints and
`6 ≤ |I₂(x) ∩ I₂(y)|`, the differing window satisfies `|a d b| = |ā e b̄| ≤ 5 * P + 1`. -/
theorem diff_window_length_le_five_P_add_one {n P : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 2 P)
    (hy : y ∈ Set.boundedPeriodFreeSet (ZMod 2) n 2 P)
    {u d e v : List (ZMod 2)} {a b : ZMod 2} (hde : d.length = e.length)
    (hx_eq : List.ofFn x = u ++ [a] ++ d ++ [b] ++ v)
    (hy_eq : List.ofFn y = u ++ [compBit a] ++ e ++ [compBit b] ++ v)
    (h1 : [a] ++ d ≠ e ++ [compBit b]) (h2 : d ++ [b] ≠ [compBit a] ++ e)
    (h6 : 6 ≤ (List.insertionBall (List.ofFn x) 2 ∩
      List.insertionBall (List.ofFn y) 2).card) :
    ([a] ++ d ++ [b]).length = ([compBit a] ++ e ++ [compBit b]).length ∧
      ([a] ++ d ++ [b]).length ≤ 5 * P + 1 := by
  refine ⟨by simp [hde], ?_⟩
  have hS6 : 6 ≤ (List.insertionBall ([a] ++ d ++ [b]) 2 ∩
      List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2).card := by
    rwa [hx_eq, hy_eq, card_inter_insertionBall_two_wrap_diff_ends u v hde h1 h2] at h6
  obtain ⟨hA1_card, hA2_card⟩ := eq_S_of_six_le_card hde h1 h2 hS6
  have hmid := mid_le_mul_of_decomps (k := 2) le_rfl hx hy
    ⟨u ++ [a], v, by rw [hx_eq]; simp [List.append_assoc]⟩
    ⟨u, [compBit b] ++ v, by rw [hy_eq]; simp [List.append_assoc]⟩
    ((lem_typA rfl (by simp [hde]) h2).mp hA1_card) fun hdb hae ↦ by
    have hp := lem_part1 hdb hae ((lem_typA rfl (by simp [hde]) h1).mp hA2_card)
    exact ⟨fun hf hi ↦ length_le_two_mul_of_parts hf hi hp.1,
      fun hf hi ↦ length_le_two_mul_of_parts hf hi hp.2⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hmid ⊢; omega

/-- Existence form of the `N = 6` remark bound (`L1050–1052`): any distinct `x, y ∈ R(n, 2, P)`
with `I₁(x) ∩ I₁(y) = ∅` and `6 ≤ |I₂(x) ∩ I₂(y)|` admit `x = u a d b v`, `y = u ā e b̄ v`
with distinct `1`-shifted endpoints and `|a d b| = |ā e b̄| ≤ 5 * P + 1`. -/
theorem exists_diff_window_le_five_P_add_one {n P : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 2 P)
    (hy : y ∈ Set.boundedPeriodFreeSet (ZMod 2) n 2 P) (hne : x ≠ y)
    (h1 : List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1 = ∅)
    (h6 : 6 ≤ (List.insertionBall (List.ofFn x) 2 ∩
      List.insertionBall (List.ofFn y) 2).card) :
    ∃ (u d e v : List (ZMod 2)) (a b : ZMod 2), d.length = e.length ∧
      [a] ++ d ≠ e ++ [compBit b] ∧ d ++ [b] ≠ [compBit a] ++ e ∧
      List.ofFn x = u ++ [a] ++ d ++ [b] ++ v ∧
      List.ofFn y = u ++ [compBit a] ++ e ++ [compBit b] ++ v ∧
      ([a] ++ d ++ [b]).length = ([compBit a] ++ e ++ [compBit b]).length ∧
      ([a] ++ d ++ [b]).length ≤ 5 * P + 1 := by
  obtain ⟨u, d, e, v, a, b, hde, hne1, hne2, hxeq, hyeq⟩ :=
    decompose_diff_window_of_inter_one_empty hne h1
  obtain ⟨hlen, hle⟩ := diff_window_length_le_five_P_add_one hx hy hde hxeq hyeq hne1 hne2 h6
  exact ⟨u, d, e, v, a, b, hde, hne1, hne2, hxeq, hyeq, hlen, hle⟩

end Papers.arxiv_2302_09798

