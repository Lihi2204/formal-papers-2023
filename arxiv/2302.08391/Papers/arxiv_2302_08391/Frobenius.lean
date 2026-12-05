module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah E. Burson, Hayan Nam, Simone
   Sisneros-Thiry, "On integer partitions corresponding to numerical semigroups",
   arXiv:2302.08391, https://arxiv.org/abs/2302.08391. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08391.Defs

/-!
# Semigroup Partitions with Fixed Frobenius Number

This module formalizes Section 4 (`sec:Frobenius`) of `main.tex`,
enumerating numerical semigroup partitions of `n` with prescribed Frobenius number `f`.

## Main declarations

- `Papers.arxiv_2302_08391.pf_self_eq`: `PF n n = (n + 1) / 2` for `0 < n`.
- `Papers.arxiv_2302_08391.pf_two_mul_sub_one`, `Papers.arxiv_2302_08391.pf_two_mul_add_one`,
  `Papers.arxiv_2302_08391.pf_two_mul_sub_two`,
  `Papers.arxiv_2302_08391.pf_two_mul_sub_one_sub_three`,
  `Papers.arxiv_2302_08391.pf_two_mul_sub_three`,
  `Papers.arxiv_2302_08391.pf_two_mul_sub_four`: exact values for `n - f ∈ {1, 2, 3}` (with
  sharp thresholds `5 ≤ n` for difference `2` and `7 ≤ n` for difference `3`).
- `Papers.arxiv_2302_08391.pf_le_bound`, `Papers.arxiv_2302_08391.pf_le_mul`,
  `Papers.arxiv_2302_08391.pf_lt_of_pos`: upper bounds on `PF (2 * n) (2 * n - j)`.
- `Papers.arxiv_2302_08391.pf_recurrence`, `Papers.arxiv_2302_08391.pf_eq_add_partCount`:
  recurrence `PF n (n - k) - PF (n - 2) (n - k - 2) = partCount k` for `4 * k + 3 ≤ n`.

## Source correspondence

- `main.tex` (`sec:Frobenius`): `prop:PNf_onehook`, the
  fixed-difference Frobenius formulas (repaired thresholds `5 ≤ n` and `7 ≤ n` for differences
  `2` and `3`), `remark:Frob`, and `thm:PNf_large`.

## Formalization Notes

- In `main.tex` (`arXiv:2302.08391v1`, `sec:Frobenius`), the
  fixed-difference Frobenius theorem states `n > 2` for all five parts, whereas part 3 requires
  `n ≥ 5` (failing at `n = 3, 4`) and parts 4–5 require `n ≥ 7` (failing at `n = 3, 4, 5, 6`).
-/

@[expose] public section

namespace Papers.arxiv_2302_08391

/-! ### Common Young-diagram and partition helpers -/

private theorem card_parts_pos_of_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    0 < p.parts.card := by
  by_contra! h0; have hsum := p.parts_sum
  rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp h0), Multiset.sum_zero] at hsum; omega

private theorem count_eq_card_filter_rowLen {n : ℕ} (p : n.Partition) (k : ℕ) :
    p.parts.count k = ((Finset.range p.parts.card).filter
      fun i ↦ (YoungDiagram.ofPartition p).rowLen i = k).card := by
  have hfilt : p.parts.count k = (p.parts.filter (· = k)).card := by
    rw [Multiset.count_eq_card_filter_eq]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  conv_lhs => rw [hfilt, ← Multiset.sort_eq p.parts (· ≥ ·),
    ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, YoungDiagram.card_filter_coe_rowLens,
    YoungDiagram.colLen_zero_ofPartition]

private theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter fun x ↦ ¬ P x).card = s.card := by
  classical
  rw [show (s.filter fun x ↦ ¬ P x) = s \ s.filter P from by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset P s)

private theorem half_frob_add_one_le_card_parts {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hp : IsNumSemigroupPartition p) : frob p / 2 + 1 ≤ p.parts.card := by
  set f := frob p; have hfpos := frob_pos hn p; have hfb := frob_mem_betaSet hn p
  let S : Finset ℕ := p.betaSet.filter fun x ↦ 1 ≤ x ∧ x ≤ f - 1
  have hsub : Finset.Icc 1 (f - 1) ⊆ S ∪ S.image (f - ·) := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx; by_cases hxb : x ∈ p.betaSet
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxb, hx⟩)
    · have hfx_mem : f - x ∈ p.betaSet := by
        by_contra hfx_not
        have hsum := hp x (mem_numSet_iff.mpr hxb) (f - x) (mem_numSet_iff.mpr hfx_not)
        rw [Nat.add_sub_cancel' (by omega : x ≤ f), mem_numSet_iff] at hsum; exact hsum hfb
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f - x,
        Finset.mem_filter.mpr ⟨hfx_mem, by omega, by omega⟩, by omega⟩)
  have hcard : f - 1 ≤ 2 * S.card := by
    calc f - 1 = (Finset.Icc 1 (f - 1)).card := by rw [Nat.card_Icc]; omega
      _ ≤ (S ∪ S.image (f - ·)).card := Finset.card_le_card hsub
      _ ≤ S.card + (S.image (f - ·)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * S.card := by omega
  have hf_notS : f ∉ S := by simp only [S, Finset.mem_filter, not_and]; intro _ _ hle; omega
  have hleB : S.card + 1 ≤ p.parts.card := by
    rw [← Nat.Partition.card_betaSet p, ← Finset.card_insert_of_notMem hf_notS]
    exact Finset.card_le_card fun x hx ↦
      Or.elim (Finset.mem_insert.mp hx) (fun h ↦ h ▸ hfb) fun h ↦ (Finset.mem_filter.mp h).1
  omega

/-! ### Hook-stripping and hook-adding correspondence -/

private theorem antitone_innerRow (μ : YoungDiagram) :
    Antitone (fun i : Fin (μ.colLen 0) ↦ μ.rowLen (i + 1) - 1) :=
  fun _ _ h ↦ Nat.sub_le_sub_right (μ.rowLen_anti _ _ (Nat.add_le_add_right h 1)) 1

private def innerDiagram (μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin _ (antitone_innerRow μ)

private theorem rowLen_innerDiagram (μ : YoungDiagram) (i : ℕ) :
    (innerDiagram μ).rowLen i = μ.rowLen (i + 1) - 1 := by
  rw [innerDiagram]; by_cases hi : i < μ.colLen 0
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]

private theorem card_innerDiagram {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (innerDiagram (YoungDiagram.ofPartition p)).card = n - frob p := by
  have hcol : (YoungDiagram.ofPartition p).colLen 0 = p.parts.card :=
    YoungDiagram.colLen_zero_ofPartition p
  have hcolpos : 0 < (YoungDiagram.ofPartition p).colLen 0 := by
    rw [hcol]; exact card_parts_pos_of_pos hn p
  have hcard_eq : (innerDiagram (YoungDiagram.ofPartition p)).card =
      ∑ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0 - 1),
        ((YoungDiagram.ofPartition p).rowLen (i + 1) - 1) := by
    rw [innerDiagram, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_eq_sum_range
      (fun i ↦ (YoungDiagram.ofPartition p).rowLen (i + 1) - 1) _,
      show (YoungDiagram.ofPartition p).colLen 0 = ((YoungDiagram.ofPartition p).colLen 0 - 1) + 1
        from by omega, Finset.sum_range_succ, Nat.sub_add_cancel hcolpos,
      YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl, Nat.zero_sub, add_zero]
  have hsum_add : (innerDiagram (YoungDiagram.ofPartition p)).card +
      ((YoungDiagram.ofPartition p).colLen 0 - 1) =
      ∑ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0 - 1),
        (YoungDiagram.ofPartition p).rowLen (i + 1) := by
    rw [hcard_eq]; conv_lhs => rhs; rw [show (YoungDiagram.ofPartition p).colLen 0 - 1 =
      ∑ _i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0 - 1), 1 by simp]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [Finset.mem_range] at hi; omega)))
  have hfull : (YoungDiagram.ofPartition p).rowLen 0 +
      ∑ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0 - 1),
        (YoungDiagram.ofPartition p).rowLen (i + 1) = n := by
    rw [add_comm ((YoungDiagram.ofPartition p).rowLen 0), ← Finset.sum_range_succ',
      ← show (YoungDiagram.ofPartition p).colLen 0 = ((YoungDiagram.ofPartition p).colLen 0 - 1) + 1
        from by omega,
      ← YoungDiagram.card_eq_sum_range_rowLen _ le_rfl, YoungDiagram.card_ofPartition]
  have : frob p = (YoungDiagram.ofPartition p).rowLen 0 +
      ((YoungDiagram.ofPartition p).colLen 0 - 1) := by
    rw [frob_eq_rowLen_zero_add_card_sub_one hn p, ← hcol]
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcolpos); omega
  omega

private def stripHook {f j : ℕ} (hf : 0 < f) (p : (f + j).Partition) (hfrob : frob p = f) :
    j.Partition :=
  (innerDiagram (YoungDiagram.ofPartition p)).toPartition <| by
    rw [card_innerDiagram (by omega) p, hfrob, Nat.add_sub_cancel_left]

private theorem rowLen_stripHook {f j : ℕ} (hf : 0 < f) (p : (f + j).Partition)
    (hfrob : frob p = f) (i : ℕ) :
    (YoungDiagram.ofPartition (stripHook hf p hfrob)).rowLen i =
      (YoungDiagram.ofPartition p).rowLen (i + 1) - 1 := by
  rw [stripHook, YoungDiagram.ofPartition_toPartition, rowLen_innerDiagram]

private theorem card_parts_le_of_frob_eq {n f : ℕ} (hn : 0 < n) {p : n.Partition}
    (hfrob : frob p = f) : p.parts.card ≤ f := by
  have := Nat.Partition.largestPart_pos hn p
  have := frob_eq_largestPart_add_card_sub_one hn p; omega

private theorem largestPart_stripHook_le {f j : ℕ} (hf : 0 < f) (p : (f + j).Partition)
    (hfrob : frob p = f) : (stripHook hf p hfrob).largestPart ≤ f - p.parts.card := by
  rw [Nat.Partition.largestPart_eq_rowLen_zero, rowLen_stripHook, Nat.zero_add]
  have := (YoungDiagram.ofPartition p).rowLen_anti 0 1 (Nat.zero_le 1)
  have := frob_eq_rowLen_zero_add_card_sub_one (by omega) p
  have := card_parts_pos_of_pos (by omega) p; omega

private theorem card_parts_stripHook_add_one_le {f j : ℕ} (hf : 0 < f) (p : (f + j).Partition)
    (hfrob : frob p = f) : (stripHook hf p hfrob).parts.card + 1 ≤ p.parts.card := by
  have hcard_pos := card_parts_pos_of_pos (by omega) p
  have hrow0 : (YoungDiagram.ofPartition (stripHook hf p hfrob)).rowLen (p.parts.card - 1) = 0 := by
    rw [rowLen_stripHook, Nat.sub_add_cancel hcard_pos,
      YoungDiagram.rowLen_eq_zero_of_colLen_le (YoungDiagram.colLen_zero_ofPartition p).le]
  have hcol_le : (YoungDiagram.ofPartition (stripHook hf p hfrob)).colLen 0 ≤ p.parts.card - 1 := by
    by_contra! hlt
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt); omega
  rw [YoungDiagram.colLen_zero_ofPartition] at hcol_le; omega

private def hookRowFun (f g : ℕ) (π : YoungDiagram) (i : Fin g) : ℕ :=
  if (i : ℕ) = 0 then f + 1 - g else π.rowLen (i - 1) + 1

private theorem antitone_hookRowFun {f g : ℕ} {π : YoungDiagram} (hgf : g ≤ f)
    (hle : π.rowLen 0 ≤ f - g) : Antitone (hookRowFun f g π) := by
  intro i j hij; have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  rcases eq_or_ne (i : ℕ) 0 with hi | hi <;> rcases eq_or_ne (j : ℕ) 0 with hj | hj
  · simp only [hookRowFun, hi, hj, ↓reduceIte, le_rfl]
  · simp only [hookRowFun, hi, hj, ↓reduceIte]
    have := π.rowLen_anti 0 ((j : ℕ) - 1) (Nat.zero_le _); omega
  · omega
  · simp only [hookRowFun, hi, hj, ↓reduceIte]
    exact Nat.add_le_add_right (π.rowLen_anti _ _ (Nat.sub_le_sub_right hij' 1)) 1

private def outerDiagram (f g : ℕ) (π : YoungDiagram) (hgf : g ≤ f)
    (hle : π.rowLen 0 ≤ f - g) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (hookRowFun f g π) (antitone_hookRowFun hgf hle)

private theorem colLen_zero_outerDiagram {f g : ℕ} {π : YoungDiagram} (hgf : g ≤ f)
    (hle : π.rowLen 0 ≤ f - g) : (outerDiagram f g π hgf hle).colLen 0 = g := by
  apply le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
  by_contra! hlt; set c := (outerDiagram f g π hgf hle).colLen 0
  have hzero : (outerDiagram f g π hgf hle).rowLen c = 0 :=
    YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl
  rw [outerDiagram, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨c, hlt⟩] at hzero
  simp only [hookRowFun] at hzero; split_ifs at hzero; omega

private theorem card_outerDiagram {f g : ℕ} (hg1 : 1 ≤ g) (hgf : g ≤ f) (π : YoungDiagram)
    (hle : π.rowLen 0 ≤ f - g) (hcol : π.colLen 0 + 1 ≤ g) :
    (outerDiagram f g π hgf hle).card = f + π.card := by
  rw [outerDiagram, YoungDiagram.card_ofRowLensFin]; simp only [hookRowFun]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i = 0 then f + 1 - g else π.rowLen (i - 1) + 1) g,
    show g = (g - 1) + 1 from by omega, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    ← YoungDiagram.card_eq_sum_range_rowLen π (by omega)]; omega

private def addOuterHook (f j g : ℕ) (hg1 : 1 ≤ g) (hgf : g ≤ f) (π : j.Partition)
    (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g) : (f + j).Partition :=
  have hle' : (YoungDiagram.ofPartition π).rowLen 0 ≤ f - g := by
    rwa [← Nat.Partition.largestPart_eq_rowLen_zero]
  have hcol' : (YoungDiagram.ofPartition π).colLen 0 + 1 ≤ g := by
    rwa [YoungDiagram.colLen_zero_ofPartition]
  (outerDiagram f g (YoungDiagram.ofPartition π) hgf hle').toPartition <| by
    rw [card_outerDiagram hg1 hgf _ hle' hcol', YoungDiagram.card_ofPartition]

private theorem rowLen_addOuterHook_zero {f j g : ℕ} (hg1 : 1 ≤ g) (hgf : g ≤ f)
    (π : j.Partition) (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g) :
    (YoungDiagram.ofPartition (addOuterHook f j g hg1 hgf π hle hcard)).rowLen 0 = f + 1 - g := by
  rw [addOuterHook, YoungDiagram.ofPartition_toPartition, outerDiagram,
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, hg1⟩]; simp [hookRowFun]

private theorem rowLen_addOuterHook_succ {f j g : ℕ} (hg1 : 1 ≤ g) (hgf : g ≤ f)
    (π : j.Partition) (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g) (i : ℕ) :
    (YoungDiagram.ofPartition (addOuterHook f j g hg1 hgf π hle hcard)).rowLen (i + 1) =
      if i + 1 < g then (YoungDiagram.ofPartition π).rowLen i + 1 else 0 := by
  rw [addOuterHook, YoungDiagram.ofPartition_toPartition, outerDiagram]; split_ifs with hlt
  · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i + 1, hlt⟩]; simp [hookRowFun]
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hlt)]

private theorem addOuterHook_eq_of_eq {f j g g' : ℕ} (hg1 : 1 ≤ g) (hgf : g ≤ f)
    (hg1' : 1 ≤ g') (hgf' : g' ≤ f) {π π' : j.Partition}
    (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g)
    (hle' : π'.largestPart ≤ f - g') (hcard' : π'.parts.card + 1 ≤ g')
    (hgg : g = g') (hππ : π = π') :
    addOuterHook f j g hg1 hgf π hle hcard = addOuterHook f j g' hg1' hgf' π' hle' hcard' := by
  subst hgg hππ; apply YoungDiagram.ofPartition_injective; apply YoungDiagram.rowLen_injective
  ext i; cases i <;> simp only [rowLen_addOuterHook_zero, rowLen_addOuterHook_succ]

private theorem card_parts_addOuterHook {f j g : ℕ} (hg1 : 1 ≤ g) (hgf : g ≤ f)
    (π : j.Partition) (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g) :
    (addOuterHook f j g hg1 hgf π hle hcard).parts.card = g := by
  rw [← YoungDiagram.colLen_zero_ofPartition, addOuterHook, YoungDiagram.ofPartition_toPartition,
    colLen_zero_outerDiagram]

private theorem frob_addOuterHook {f j g : ℕ} (hg1 : 1 ≤ g) (hgf : g ≤ f)
    (π : j.Partition) (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g) :
    frob (addOuterHook f j g hg1 hgf π hle hcard) = f := by
  rw [frob_eq_rowLen_zero_add_card_sub_one (by omega), rowLen_addOuterHook_zero,
    card_parts_addOuterHook]; omega

private theorem stripHook_addOuterHook {f j g : ℕ} (hf : 0 < f) (hg1 : 1 ≤ g) (hgf : g ≤ f)
    (π : j.Partition) (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g) :
    stripHook hf (addOuterHook f j g hg1 hgf π hle hcard)
      (frob_addOuterHook hg1 hgf π hle hcard) = π := by
  apply YoungDiagram.ofPartition_injective; apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_stripHook, rowLen_addOuterHook_succ]; split_ifs with hlt
  · omega
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
      (by rw [YoungDiagram.colLen_zero_ofPartition]; omega)]

private theorem addOuterHook_stripHook {f j : ℕ} (hf : 0 < f) (p : (f + j).Partition)
    (hfrob : frob p = f) :
    addOuterHook f j p.parts.card (card_parts_pos_of_pos (by omega) p)
      (card_parts_le_of_frob_eq (by omega) hfrob) (stripHook hf p hfrob)
      (largestPart_stripHook_le hf p hfrob) (card_parts_stripHook_add_one_le hf p hfrob) =
      p := by
  apply YoungDiagram.ofPartition_injective; apply YoungDiagram.rowLen_injective; ext i
  cases i with
  | zero =>
    rw [rowLen_addOuterHook_zero]; have := frob_eq_rowLen_zero_add_card_sub_one (by omega) p
    have := card_parts_pos_of_pos (by omega) p; omega
  | succ i =>
    rw [rowLen_addOuterHook_succ]; split_ifs with hlt
    · rw [rowLen_stripHook]
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
        (by rw [YoungDiagram.colLen_zero_ofPartition]; exact hlt)); omega
    · exact (YoungDiagram.rowLen_eq_zero_of_colLen_le
        (by rw [YoungDiagram.colLen_zero_ofPartition]; exact not_lt.mp hlt)).symm

private def inHookBeta (f c : ℕ) (B : Finset ℕ) (x : ℕ) : Prop :=
  x = f ∨ (1 ≤ x ∧ x ≤ c - 1) ∨ ∃ y ∈ B, y + c = x

private theorem mem_betaSet_addOuterHook {f j g : ℕ} (hg1 : 1 ≤ g) (hgf : g ≤ f)
    (π : j.Partition) (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g) {x : ℕ} :
    x ∈ (addOuterHook f j g hg1 hgf π hle hcard).betaSet ↔
      inHookBeta f (g - π.parts.card) π.betaSet x := by
  set p := addOuterHook f j g hg1 hgf π hle hcard
  have hcol : (YoungDiagram.ofPartition p).colLen 0 = g := by
    rw [YoungDiagram.colLen_zero_ofPartition, card_parts_addOuterHook]
  have hcolπ : (YoungDiagram.ofPartition π).colLen 0 = π.parts.card :=
    YoungDiagram.colLen_zero_ofPartition π
  rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff, hcol, inHookBeta]
  simp only [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff, hcolπ]; constructor
  · rintro ⟨i, hi, rfl⟩; rw [YoungDiagram.firstColHook_eq_rowLen_add (by rwa [hcol]), hcol]
    cases i with
    | zero => left; rw [rowLen_addOuterHook_zero]; omega
    | succ r =>
      right; rw [rowLen_addOuterHook_succ]; split_ifs
      · by_cases hr : r < π.parts.card
        · right; refine ⟨(YoungDiagram.ofPartition π).firstColHook r, ⟨r, hr, rfl⟩, ?_⟩
          rw [YoungDiagram.firstColHook_eq_rowLen_add (by rwa [hcolπ]), hcolπ]; omega
        · left; rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (i := r)
            (by rw [hcolπ]; exact not_lt.mp hr)]; omega
  · rintro (rfl | ⟨hx1, hx2⟩ | ⟨y, ⟨r, hr, rfl⟩, rfl⟩)
    · refine ⟨0, hg1, ?_⟩
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by rwa [hcol]), hcol, rowLen_addOuterHook_zero]
      omega
    · refine ⟨g - x, by omega, ?_⟩
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol]; omega), hcol,
        show g - x = (g - x - 1) + 1 from by omega, rowLen_addOuterHook_succ]; split_ifs
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (i := g - x - 1) (by rw [hcolπ]; omega)]; omega
      · omega
    · refine ⟨r + 1, by omega, ?_⟩
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol]; omega), hcol,
        rowLen_addOuterHook_succ]; split_ifs
      · rw [YoungDiagram.firstColHook_eq_rowLen_add (by rwa [hcolπ]), hcolπ]; omega
      · omega

private theorem mult_addOuterHook_of_lt {f j g : ℕ} (hg1 : 1 ≤ g) (hgf : g < f)
    (π : j.Partition) (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g) :
    mult (addOuterHook f j g hg1 hgf.le π hle hcard) = g - π.parts.card := by
  set p := addOuterHook f j g hg1 hgf.le π hle hcard
  have hcnt : p.parts.count 1 = g - π.parts.card - 1 := by
    rw [count_eq_card_filter_rowLen, card_parts_addOuterHook]
    rw [show (Finset.range g).filter (fun i ↦ (YoungDiagram.ofPartition p).rowLen i = 1) =
        Finset.Ico (π.parts.card + 1) g from by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      cases i with
      | zero => rw [rowLen_addOuterHook_zero]; omega
      | succ r =>
        rw [rowLen_addOuterHook_succ]; split_ifs with hrg
        · refine ⟨fun _ ↦ ?_, fun _ ↦ by rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (i := r)
            (by rw [YoungDiagram.colLen_zero_ofPartition]; omega)]; omega⟩
          have : π.parts.card ≤ r := by
            by_contra! hlt
            have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
              (by rwa [YoungDiagram.colLen_zero_ofPartition])); omega
          omega
        · omega, Nat.card_Ico]; omega
  rw [mult_def, hcnt]; omega

private theorem isNumSemigroupPartition_addOuterHook_of_lt {f j g : ℕ} (hg1 : 1 ≤ g)
    (hgf : g < f) (π : j.Partition) (hle : π.largestPart ≤ f - g)
    (hcard : π.parts.card + 1 ≤ g) (h2 : f < 2 * (g - π.parts.card)) :
    IsNumSemigroupPartition (addOuterHook f j g hg1 hgf.le π hle hcard) := by
  apply isNumSemigroupPartition_of_frob_lt_two_mul_mult
  rw [frob_addOuterHook, mult_addOuterHook_of_lt hg1 hgf π hle hcard]; exact h2

private theorem isNumSemigroupPartition_addOuterHook_self {f : ℕ} (hf : 0 < f)
    (π : (0 : ℕ).Partition) (hle : π.largestPart ≤ f - f) (hcard : π.parts.card + 1 ≤ f) :
    IsNumSemigroupPartition (addOuterHook f 0 f hf le_rfl π hle hcard) := by
  set p := addOuterHook f 0 f hf le_rfl π hle hcard
  apply isNumSemigroupPartition_of_frob_lt_two_mul_mult; rw [frob_addOuterHook]
  have hcnt : f ≤ p.parts.count 1 := by
    rw [count_eq_card_filter_rowLen, card_parts_addOuterHook,
      Finset.filter_true_of_mem fun i hi ↦ by
      rw [Finset.mem_range] at hi; cases i with
      | zero => rw [rowLen_addOuterHook_zero]; omega
      | succ r =>
        rw [rowLen_addOuterHook_succ]; split_ifs
        · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (i := r)
            (by rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.partition_zero_parts,
              Multiset.card_zero]; exact Nat.zero_le _)], Finset.card_range]
  rw [mult_def]; omega

private noncomputable def goodHooks (f j : ℕ) (π : j.Partition) : Finset ℕ := by
  classical
  exact (Finset.Icc (f / 2 + 1) f).filter fun g ↦
    ∃ (hg1 : 1 ≤ g) (hgf : g ≤ f) (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g),
      IsNumSemigroupPartition (addOuterHook f j g hg1 hgf π hle hcard)

private theorem mem_goodHooks {f j g : ℕ} {π : j.Partition} :
    g ∈ goodHooks f j π ↔ f / 2 + 1 ≤ g ∧ g ≤ f ∧ ∃ (hg1 : 1 ≤ g) (hgf : g ≤ f)
      (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g),
      IsNumSemigroupPartition (addOuterHook f j g hg1 hgf π hle hcard) := by
  classical
  simp only [goodHooks, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private theorem goodHooks_of_lt {f j g : ℕ} {π : j.Partition} (hlow : f / 2 + 1 ≤ g)
    (hgf : g < f) (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g)
    (h2 : f < 2 * (g - π.parts.card)) : g ∈ goodHooks f j π :=
  mem_goodHooks.mpr ⟨hlow, hgf.le, by omega, hgf.le, hle, hcard,
    isNumSemigroupPartition_addOuterHook_of_lt (by omega) hgf π hle hcard h2⟩

private theorem pf_add_eq_sum_card_goodHooks {f j : ℕ} (hf : 0 < f) :
    PF (f + j) f = ∑ π : j.Partition, (goodHooks f j π).card := by
  classical
  rw [PF_def, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun p hp ↦ ⟨stripHook hf p ((mem_PFSet_of_pos (by omega)).mp hp).2, p.parts.card⟩) ?_ ?_ ?_
  · intro p hp; have hp' := (mem_PFSet_of_pos (by omega)).mp hp
    have hlow : f / 2 + 1 ≤ p.parts.card := by
      have := half_frob_add_one_le_card_parts (by omega) hp'.1; rwa [hp'.2] at this
    rw [Finset.mem_sigma, mem_goodHooks]
    refine ⟨Finset.mem_univ _, hlow, card_parts_le_of_frob_eq (by omega) hp'.2,
      card_parts_pos_of_pos (by omega) p, card_parts_le_of_frob_eq (by omega) hp'.2,
      largestPart_stripHook_le hf p hp'.2, card_parts_stripHook_add_one_le hf p hp'.2, ?_⟩
    rw [addOuterHook_stripHook hf p hp'.2]; exact hp'.1
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' := (mem_PFSet_of_pos (by omega)).mp hp₁
    have hp₂' := (mem_PFSet_of_pos (by omega)).mp hp₂
    rw [← addOuterHook_stripHook hf p₁ hp₁'.2, ← addOuterHook_stripHook hf p₂ hp₂'.2]
    exact addOuterHook_eq_of_eq _ _ _ _ _ _ _ _ (congrArg Sigma.snd heq) (congrArg Sigma.fst heq)
  · rintro ⟨π, g⟩ hmem; rw [Finset.mem_sigma, mem_goodHooks] at hmem
    obtain ⟨_, _, _, hg1, hgf, hle, hcard, hns⟩ := hmem
    refine ⟨addOuterHook f j g hg1 hgf π hle hcard, ?_, ?_⟩
    · rw [mem_PFSet_of_pos (by omega)]; exact ⟨hns, frob_addOuterHook hg1 hgf π hle hcard⟩
    · exact Sigma.ext (stripHook_addOuterHook hf hg1 hgf π hle hcard)
        (heq_of_eq (card_parts_addOuterHook hg1 hgf π hle hcard))

/-! ### One-hook partitions with Frobenius number `n` -/

/-- For any positive integer `n`, the number of numerical semigroup partitions of `n` with
Frobenius number `n` is `⌈n / 2⌉ = (n + 1) / 2`. -/
theorem pf_self_eq {n : ℕ} (hn : 0 < n) : PF n n = (n + 1) / 2 := by
  have hadd : PF (n + 0) n = (n + 1) / 2 := by
    rw [pf_add_eq_sum_card_goodHooks hn, Fintype.sum_unique]; let π : (0 : ℕ).Partition := default
    have hfilt : goodHooks n 0 π = Finset.Icc (n / 2 + 1) n := by
      ext g; rw [mem_goodHooks, Finset.mem_Icc]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      have hg1 : 1 ≤ g := by omega
      have hle : π.largestPart ≤ n - g := by simp [π]
      have hcard : π.parts.card + 1 ≤ g := by
        simp only [π, Nat.Partition.partition_zero_parts, Multiset.card_zero, zero_add]; exact hg1
      refine ⟨h1, h2, hg1, h2, hle, hcard, ?_⟩
      rcases eq_or_lt_of_le h2 with rfl | hgn
      · exact isNumSemigroupPartition_addOuterHook_self hn π hle hcard
      · refine isNumSemigroupPartition_addOuterHook_of_lt hg1 hgn π hle hcard ?_
        simp only [π, Nat.Partition.partition_zero_parts, Multiset.card_zero, Nat.sub_zero]; omega
    rw [hfilt, Nat.card_Icc]; omega
  simpa using hadd

/-! ### Exact counts for `n - f ∈ {1, 2, 3}` -/

private theorem indiscrete_of_mem {n : ℕ} (p : n.Partition) (hn : n ∈ p.parts) :
    p = Nat.Partition.indiscrete n := by
  apply Nat.Partition.ext; rw [Nat.Partition.indiscrete_parts (p.parts_pos hn).ne']
  have hsum : n + (p.parts.erase n).sum = n := by
    simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hn)
  have hzero : p.parts.erase n = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
    have := p.parts_pos (Multiset.mem_of_mem_erase hx); have := Multiset.le_sum_of_mem hx; omega
  simpa [hzero] using (Multiset.cons_erase hn).symm

private theorem ones_of_forall {n : ℕ} (p : n.Partition) (h1 : ∀ x ∈ p.parts, x = 1) :
    p = TauCeti.Nat.Partition.ones n := by
  apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.ones_parts]
  have hrep := Multiset.eq_replicate_card.mpr h1
  have hcard : p.parts.card = n := by
    have := congrArg Multiset.sum hrep; simpa [p.parts_sum] using this.symm
  rwa [hcard] at hrep

private theorem sum_partition_one (F : (1 : ℕ).Partition → ℕ) :
    ∑ π : (1 : ℕ).Partition, F π = F (Nat.Partition.indiscrete 1) := Fintype.sum_unique _

private theorem sum_partition_two (F : (2 : ℕ).Partition → ℕ) :
    ∑ π : (2 : ℕ).Partition, F π =
      F (Nat.Partition.indiscrete 2) + F (TauCeti.Nat.Partition.ones 2) := by
  have huniv : (Finset.univ : Finset (2 : ℕ).Partition) =
      {Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h2 : 2 ∈ p.parts
    · exact Or.inl (indiscrete_of_mem p h2)
    · exact Or.inr (ones_of_forall p fun x hx ↦ by
        have := p.parts_pos hx; have := Nat.Partition.le_of_mem_parts hx
        have : x ≠ 2 := fun h ↦ h2 (h ▸ hx); omega)
  have hne : Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := fun h ↦ by
    have := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.count 1) h
    simp [Nat.Partition.indiscrete_parts, TauCeti.Nat.Partition.ones_parts] at this
  change ∑ π ∈ (Finset.univ : Finset (2 : ℕ).Partition), F π = _; rw [huniv, Finset.sum_pair hne]

private theorem sum_partition_three (F : (3 : ℕ).Partition → ℕ) :
    ∑ π : (3 : ℕ).Partition, F π =
      F (Nat.Partition.indiscrete 3) +
        F (TauCeti.Nat.Partition.singletonSecondRow 1) + F (TauCeti.Nat.Partition.ones 3) := by
  have huniv : (Finset.univ : Finset (3 : ℕ).Partition) = {Nat.Partition.indiscrete 3,
      TauCeti.Nat.Partition.singletonSecondRow 1, TauCeti.Nat.Partition.ones 3} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h3 : 3 ∈ p.parts
    · exact Or.inl (indiscrete_of_mem p h3)
    · right; by_cases h2 : 2 ∈ p.parts
      · left; apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.singletonSecondRow_parts]
        have hsum : 2 + (p.parts.erase 2).sum = 3 := by
          simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase h2)
        have hall1 : ∀ x ∈ p.parts.erase 2, x = 1 := fun x hx ↦ by
          have := p.parts_pos (Multiset.mem_of_mem_erase hx)
          have := Multiset.le_sum_of_mem hx; omega
        have hrep := Multiset.eq_replicate_card.mpr hall1
        have hcard : (p.parts.erase 2).card = 1 := by
          have := congrArg Multiset.sum hrep
          simpa [show (p.parts.erase 2).sum = 1 by omega] using this.symm
        rw [hcard, Multiset.replicate_one] at hrep
        have hparts := (Multiset.cons_erase h2).symm; rw [hrep] at hparts
        simpa [Multiset.insert_eq_cons] using hparts
      · exact Or.inr (ones_of_forall p fun x hx ↦ by
          have := p.parts_pos hx; have := Nat.Partition.le_of_mem_parts hx
          have : x ≠ 2 := fun h ↦ h2 (h ▸ hx); have : x ≠ 3 := fun h ↦ h3 (h ▸ hx); omega)
  have h12 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.singletonSecondRow 1 := fun h ↦ by
    have := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.count 3) h
    simp [Nat.Partition.indiscrete_parts, TauCeti.Nat.Partition.singletonSecondRow_parts] at this
  have h13 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 := fun h ↦ by
    have := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.count 3) h
    simp [Nat.Partition.indiscrete_parts, TauCeti.Nat.Partition.ones_parts] at this
  have h23 : TauCeti.Nat.Partition.singletonSecondRow 1 ≠ TauCeti.Nat.Partition.ones 3 := fun h ↦ by
    have := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.count 2) h
    simp [TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts] at this
  change ∑ π ∈ (Finset.univ : Finset (3 : ℕ).Partition), F π = _
  rw [huniv, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]

private theorem betaSet_indiscrete (k : ℕ) (hk : 0 < k) :
    (Nat.Partition.indiscrete k).betaSet = {k} := by
  have hcol : (YoungDiagram.ofPartition (Nat.Partition.indiscrete k)).colLen 0 = 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.indiscrete_parts hk.ne',
      Multiset.card_singleton]
  ext x; rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff, hcol]
  simp only [Nat.lt_one_iff, exists_eq_left, Finset.mem_singleton]
  rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol]; exact Nat.one_pos), hcol,
    ← Nat.Partition.largestPart_eq_rowLen_zero, Nat.Partition.largestPart_indiscrete]; omega

private theorem firstColHook_ones (k i : ℕ) (hi : i < k) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).firstColHook i = k - i := by
  have hcol : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).colLen 0 = k := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by rwa [hcol]))
  have := YoungDiagram.rowLen_ofPartition_ones_le_one k i
  rw [YoungDiagram.firstColHook_eq_rowLen_add (by rwa [hcol]), hcol]; omega

private theorem betaSet_ones_two : (TauCeti.Nat.Partition.ones 2).betaSet = {1, 2} := by
  have hcol : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  ext x; rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff, hcol]
  simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨i, hi, heq⟩; rw [← heq, firstColHook_ones 2 i hi]; omega
  · rintro (rfl | rfl) <;> [exact ⟨1, by decide, firstColHook_ones 2 1 (by decide)⟩;
      exact ⟨0, by decide, firstColHook_ones 2 0 (by decide)⟩]

private theorem betaSet_singletonSecondRow_one :
    (TauCeti.Nat.Partition.singletonSecondRow 1).betaSet = {1, 3} := by
  have hcol :
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]
    decide
  have h0 :
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).rowLen 0 = 2 := by
    rw [← Nat.Partition.largestPart_eq_rowLen_zero, Nat.Partition.largestPart_eq_iff (by decide),
      TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  have h1 := YoungDiagram.rowLen_ofPartition_singletonSecondRow_one 1
  ext x; rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff, hcol]
  simp only [Finset.mem_insert, Finset.mem_singleton]; refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← heq, YoungDiagram.firstColHook_eq_rowLen_add (by rwa [hcol]), hcol]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [rw [h0]; rw [h1]] <;> omega
  · rcases h with rfl | rfl
    · exact ⟨1, by decide, by
        rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol]; decide), hcol, h1]⟩
    · exact ⟨0, by decide, by
        rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol]; decide), hcol, h0]⟩

private theorem betaSet_ones_three : (TauCeti.Nat.Partition.ones 3).betaSet = {1, 2, 3} := by
  have hcol : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)).colLen 0 = 3 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  ext x; rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff, hcol]
  simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨i, hi, heq⟩; rw [← heq, firstColHook_ones 3 i hi]; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, by decide, firstColHook_ones 3 2 (by decide)⟩
    · exact ⟨1, by decide, firstColHook_ones 3 1 (by decide)⟩
    · exact ⟨0, by decide, firstColHook_ones 3 0 (by decide)⟩

private theorem not_mem_goodHooks_of_witness {f j g : ℕ} {π : j.Partition}
    (hg : g ∈ goodHooks f j π) (x y : ℕ)
    (hx : ¬ inHookBeta f (g - π.parts.card) π.betaSet x)
    (hy : ¬ inHookBeta f (g - π.parts.card) π.betaSet y)
    (hxy : inHookBeta f (g - π.parts.card) π.betaSet (x + y)) : False := by
  obtain ⟨_, _, hg1, hgf, hle, hcard, hns⟩ := mem_goodHooks.mp hg
  have hsum := hns x (by rwa [mem_numSet_iff, mem_betaSet_addOuterHook])
    y (by rwa [mem_numSet_iff, mem_betaSet_addOuterHook])
  rw [mem_numSet_iff, mem_betaSet_addOuterHook] at hsum; exact hsum hxy

private theorem goodHooks_of_betaSet {f j g : ℕ} (hlow : f / 2 + 1 ≤ g) (hgf : g ≤ f)
    {π : j.Partition} (hle : π.largestPart ≤ f - g) (hcard : π.parts.card + 1 ≤ g)
    (hclosed : ∀ x y : ℕ, 0 < x → 0 < y →
      ¬ inHookBeta f (g - π.parts.card) π.betaSet x →
      ¬ inHookBeta f (g - π.parts.card) π.betaSet y →
      ¬ inHookBeta f (g - π.parts.card) π.betaSet (x + y)) :
    g ∈ goodHooks f j π :=
  mem_goodHooks.mpr ⟨hlow, hgf, by omega, hgf, hle, hcard, fun x hx y hy ↦ by
    rcases Nat.eq_zero_or_pos x with rfl | hx0; · simpa using hy
    rcases Nat.eq_zero_or_pos y with rfl | hy0; · simpa using hx
    rw [mem_numSet_iff, mem_betaSet_addOuterHook] at hx hy ⊢; exact hclosed x y hx0 hy0 hx hy⟩

private theorem inHookBeta_indiscrete {k : ℕ} (hk : 0 < k) (f c x : ℕ) :
    inHookBeta f c (Nat.Partition.indiscrete k).betaSet x ↔
      x = f ∨ (1 ≤ x ∧ x ≤ c - 1) ∨ k + c = x := by
  simp only [inHookBeta, betaSet_indiscrete k hk, Finset.mem_singleton, exists_eq_left]

private theorem inHookBeta_ones_two (f c x : ℕ) :
    inHookBeta f c (TauCeti.Nat.Partition.ones 2).betaSet x ↔
      x = f ∨ (1 ≤ x ∧ x ≤ c - 1) ∨ 1 + c = x ∨ 2 + c = x := by
  simp only [inHookBeta, betaSet_ones_two, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left]

private theorem inHookBeta_ss_one (f c x : ℕ) :
    inHookBeta f c (TauCeti.Nat.Partition.singletonSecondRow 1).betaSet x ↔
      x = f ∨ (1 ≤ x ∧ x ≤ c - 1) ∨ 1 + c = x ∨ 3 + c = x := by
  simp only [inHookBeta, betaSet_singletonSecondRow_one, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left]

private theorem inHookBeta_ones_three (f c x : ℕ) :
    inHookBeta f c (TauCeti.Nat.Partition.ones 3).betaSet x ↔
      x = f ∨ (1 ≤ x ∧ x ≤ c - 1) ∨ 1 + c = x ∨ 2 + c = x ∨ 3 + c = x := by
  simp only [inHookBeta, betaSet_ones_three, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left]

private theorem goodHooks_eq_Icc {f j a b : ℕ} {π : j.Partition}
    (hmp : ∀ g, f / 2 + 1 ≤ g → g ≤ f → π.largestPart ≤ f - g → π.parts.card + 1 ≤ g →
      g ∈ goodHooks f j π → a ≤ g ∧ g ≤ b)
    (hmpr : ∀ g, a ≤ g → g ≤ b → g ∈ goodHooks f j π) :
    goodHooks f j π = Finset.Icc a b :=
  Finset.ext fun g ↦ ⟨fun h ↦ by
    obtain ⟨h1, h2, _, _, h3, h4, _⟩ := mem_goodHooks.mp h
    exact Finset.mem_Icc.mpr (hmp g h1 h2 h3 h4 h),
    fun h ↦ let ⟨h1, h2⟩ := Finset.mem_Icc.mp h; hmpr g h1 h2⟩

private theorem goodHooks_eq_Icc_erase {f j a b c : ℕ} {π : j.Partition}
    (hmp : ∀ g, f / 2 + 1 ≤ g → g ≤ f → π.largestPart ≤ f - g → π.parts.card + 1 ≤ g →
      g ∈ goodHooks f j π → a ≤ g ∧ g ≤ b ∧ g ≠ c)
    (hmpr : ∀ g, a ≤ g → g ≤ b → g ≠ c → g ∈ goodHooks f j π) :
    goodHooks f j π = (Finset.Icc a b).erase c :=
  Finset.ext fun g ↦
    ⟨fun h ↦ by
      obtain ⟨h1, h2, _, _, h3, h4, _⟩ := mem_goodHooks.mp h
      obtain ⟨ha, hb, hne⟩ := hmp g h1 h2 h3 h4 h
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr ⟨ha, hb⟩⟩,
     fun h ↦ let ⟨h3, h12⟩ := Finset.mem_erase.mp h
       let ⟨h1, h2⟩ := Finset.mem_Icc.mp h12; hmpr g h1 h2 h3⟩

private theorem card_indiscrete {k : ℕ} (hk : 0 < k) :
    (Nat.Partition.indiscrete k).parts.card = 1 := by simp [Nat.Partition.indiscrete_parts hk.ne']
private theorem card_ones (k : ℕ) : (TauCeti.Nat.Partition.ones k).parts.card = k := by
  simp [TauCeti.Nat.Partition.ones_parts]
private theorem large_ones {k : ℕ} (hk : 0 < k) :
    (TauCeti.Nat.Partition.ones k).largestPart = 1 := Nat.Partition.largestPart_ones hk
private theorem card_ss_one : (TauCeti.Nat.Partition.singletonSecondRow 1).parts.card = 2 := by
  simp [TauCeti.Nat.Partition.singletonSecondRow_parts]
private theorem large_ss_one : (TauCeti.Nat.Partition.singletonSecondRow 1).largestPart = 2 := by
  rw [Nat.Partition.largestPart_eq_iff (by decide),
    TauCeti.Nat.Partition.singletonSecondRow_parts]; simp

private theorem goodHooks_lt_Icc (f j a b : ℕ) {c : ℕ} {π : j.Partition}
    (hc : π.parts.card = c) (hl : π.largestPart ≤ f - b)
    (h1 : f / 2 + 1 ≤ a) (h2 : b < f) (hcard : c + 1 ≤ a) (h2m : f < 2 * (a - c))
    (hmp : ∀ g, f / 2 + 1 ≤ g → g ≤ f → π.largestPart ≤ f - g → c + 1 ≤ g →
      g ∈ goodHooks f j π → a ≤ g ∧ g ≤ b) :
    goodHooks f j π = Finset.Icc a b :=
  goodHooks_eq_Icc (fun g g1 g2 g3 g4 hg ↦ hmp g g1 g2 g3 (hc ▸ g4) hg)
    (fun g ga gb ↦ goodHooks_of_lt (by omega) (by omega) (by omega) (by omega) (by omega))

/-- For `3 ≤ n`, `PF (2 * n) (2 * n - 1) = n - 1`. -/
theorem pf_two_mul_sub_one {n : ℕ} (hn : 3 ≤ n) : PF (2 * n) (2 * n - 1) = n - 1 := by
  have hadd : PF ((2 * n - 1) + 1) (2 * n - 1) = n - 1 := by
    rw [pf_add_eq_sum_card_goodHooks (by omega), sum_partition_one]
    have hc := card_indiscrete Nat.one_pos; have hl := Nat.Partition.largestPart_indiscrete 1
    rw [goodHooks_eq_Icc (f := 2 * n - 1) (j := 1) (a := n) (b := 2 * n - 2)
      (π := Nat.Partition.indiscrete 1) (fun g _ _ _ _ _ ↦ by omega) (fun g h1 h2 ↦ by
        by_cases hgn : g = n
        · rw [hgn]; refine goodHooks_of_betaSet (by omega) (by omega) (by omega) (by omega)
            fun x y hx0 hy0 hx hy ↦ ?_
          rw [hc, inHookBeta_indiscrete Nat.one_pos] at hx hy ⊢; omega
        · exact goodHooks_of_lt (by omega) (by omega) (by omega) (by omega) (by rw [hc]; omega)),
      Nat.card_Icc]; omega
  rwa [show (2 * n - 1) + 1 = 2 * n from by omega] at hadd

/-- For `3 ≤ n`, `PF (2 * n + 1) (2 * n) = n - 2`. -/
theorem pf_two_mul_add_one {n : ℕ} (hn : 3 ≤ n) : PF (2 * n + 1) (2 * n) = n - 2 := by
  rw [pf_add_eq_sum_card_goodHooks (by omega), sum_partition_one]
  have hc := card_indiscrete Nat.one_pos; have hl := Nat.Partition.largestPart_indiscrete 1
  rw [goodHooks_lt_Icc (2 * n) 1 (n + 2) (2 * n - 1) hc (by omega) (by omega) (by omega)
    (by omega) (by omega) fun g h1 h2 h3 h4 hg ↦ by
      have : g ≠ n + 1 := by
        rintro rfl; refine not_mem_goodHooks_of_witness hg n n ?_ ?_ ?_ <;>
          simp only [hc, inHookBeta_indiscrete Nat.one_pos] <;> omega
      omega, Nat.card_Icc]; omega

/-- For `5 ≤ n`, `PF (2 * n) (2 * n - 2) = 2 * n - 7`. -/
theorem pf_two_mul_sub_two {n : ℕ} (hn : 5 ≤ n) : PF (2 * n) (2 * n - 2) = 2 * n - 7 := by
  have hadd : PF ((2 * n - 2) + 2) (2 * n - 2) = 2 * n - 7 := by
    rw [pf_add_eq_sum_card_goodHooks (by omega), sum_partition_two]
    have hc₁ := card_indiscrete (by decide : 0 < 2)
    have hl₁ := Nat.Partition.largestPart_indiscrete 2
    have hc₂ := card_ones 2; have hl₂ := large_ones (by decide : 0 < 2)
    have hfilt₁ := goodHooks_lt_Icc (2 * n - 2) 2 (n + 1) (2 * n - 4) hc₁ (by omega)
      (by omega) (by omega) (by omega) (by omega) fun g h1 h2 h3 h4 hg ↦ by
        have : g ≠ n := fun h ↦ by
          rw [h] at hg; refine not_mem_goodHooks_of_witness hg (n - 1) (n - 1) ?_ ?_ ?_ <;>
            simp only [hc₁, inHookBeta_indiscrete (by decide : 0 < 2)] <;> omega
        omega
    have hfilt₂ := goodHooks_eq_Icc_erase (f := 2 * n - 2) (j := 2) (a := n) (b := 2 * n - 3)
      (c := n + 1) (π := TauCeti.Nat.Partition.ones 2) (fun g h1 h2 h3 h4 hg ↦ by
        have : g ≠ n + 1 := by
          rintro rfl; refine not_mem_goodHooks_of_witness hg (n - 1) (n - 1) ?_ ?_ ?_ <;>
            simp only [hc₂, inHookBeta_ones_two] <;> omega
        omega)
      (fun g h1 h2 hne ↦ by
        by_cases hgn : g = n
        · rw [hgn]; refine goodHooks_of_betaSet (by omega) (by omega) (by omega) (by omega)
            fun x y hx0 hy0 hx hy ↦ ?_
          rw [hc₂, inHookBeta_ones_two] at hx hy ⊢; omega
        · exact goodHooks_of_lt (by omega) (by omega) (by omega) (by omega) (by rw [hc₂]; omega))
    rw [hfilt₁, hfilt₂, Finset.card_erase_of_mem (Finset.mem_Icc.mpr (by omega)),
      Nat.card_Icc, Nat.card_Icc]; omega
  rwa [show (2 * n - 2) + 2 = 2 * n from by omega] at hadd

/-- For `5 ≤ n`, `PF (2 * n - 1) (2 * n - 3) = 2 * n - 7`. -/
theorem pf_two_mul_sub_one_sub_three {n : ℕ} (hn : 5 ≤ n) :
    PF (2 * n - 1) (2 * n - 3) = 2 * n - 7 := by
  have hadd : PF ((2 * n - 3) + 2) (2 * n - 3) = 2 * n - 7 := by
    rw [pf_add_eq_sum_card_goodHooks (by omega), sum_partition_two]
    have hc₁ := card_indiscrete (by decide : 0 < 2)
    have hl₁ := Nat.Partition.largestPart_indiscrete 2
    have hc₂ := card_ones 2; have hl₂ := large_ones (by decide : 0 < 2)
    have hfilt₁ := goodHooks_lt_Icc (2 * n - 3) 2 n (2 * n - 5) hc₁ (by omega)
      (by omega) (by omega) (by omega) (by omega) fun g h1 h2 h3 h4 hg ↦ by
        have : g ≠ n - 1 := by
          rintro rfl; refine not_mem_goodHooks_of_witness hg (n - 2) (n - 1) ?_ ?_ ?_ <;>
            simp only [hc₁, inHookBeta_indiscrete (by decide : 0 < 2)] <;> omega
        omega
    have hfilt₂ := goodHooks_eq_Icc (f := 2 * n - 3) (j := 2) (a := n) (b := 2 * n - 4)
      (π := TauCeti.Nat.Partition.ones 2) (fun g h1 h2 h3 h4 hg ↦ by
        have : g ≠ n - 1 := by
          rintro rfl; refine not_mem_goodHooks_of_witness hg (n - 3) n ?_ ?_ ?_ <;>
            simp only [hc₂, inHookBeta_ones_two] <;> omega
        omega)
      (fun g h1 h2 ↦ by
        by_cases hgn : g = n
        · rw [hgn]; refine goodHooks_of_betaSet (by omega) (by omega) (by omega) (by omega)
            fun x y hx0 hy0 hx hy ↦ ?_
          rw [hc₂, inHookBeta_ones_two] at hx hy ⊢; omega
        · exact goodHooks_of_lt (by omega) (by omega) (by omega) (by omega) (by rw [hc₂]; omega))
    rw [hfilt₁, hfilt₂, Nat.card_Icc, Nat.card_Icc]; omega
  rwa [show (2 * n - 3) + 2 = 2 * n - 1 from by omega] at hadd

/-- For `7 ≤ n`, `PF (2 * n) (2 * n - 3) = 3 * n - 11`. -/
theorem pf_two_mul_sub_three {n : ℕ} (hn : 7 ≤ n) : PF (2 * n) (2 * n - 3) = 3 * n - 11 := by
  have hadd : PF ((2 * n - 3) + 3) (2 * n - 3) = 3 * n - 11 := by
    rw [pf_add_eq_sum_card_goodHooks (by omega), sum_partition_three]
    have hc₁ := card_indiscrete (by decide : 0 < 3)
    have hl₁ := Nat.Partition.largestPart_indiscrete 3
    have hc₂ := card_ss_one; have hl₂ := large_ss_one
    have hc₃ := card_ones 3; have hl₃ := large_ones (by decide : 0 < 3)
    have hfilt₁ := goodHooks_lt_Icc (2 * n - 3) 3 n (2 * n - 6) hc₁ (by omega)
      (by omega) (by omega) (by omega) (by omega) fun g h1 h2 h3 h4 hg ↦ by
        have : g ≠ n - 1 := by
          rintro rfl; refine not_mem_goodHooks_of_witness hg (n - 2) (n - 1) ?_ ?_ ?_ <;>
            simp only [hc₁, inHookBeta_indiscrete (by decide : 0 < 3)] <;> omega
        omega
    have hfilt₂ := goodHooks_eq_Icc (f := 2 * n - 3) (j := 3) (a := n - 1) (b := 2 * n - 5)
      (π := TauCeti.Nat.Partition.singletonSecondRow 1) (fun g _ _ _ _ _ ↦ by omega)
      (fun g h1 h2 ↦ by
        by_cases hgn : g ≤ n
        · refine goodHooks_of_betaSet (by omega) (by omega) (by omega) (by omega)
            fun x y hx0 hy0 hx hy ↦ ?_
          rw [hc₂, inHookBeta_ss_one] at hx hy ⊢; omega
        · exact goodHooks_of_lt (by omega) (by omega) (by omega) (by omega) (by rw [hc₂]; omega))
    have hfilt₃ := goodHooks_eq_Icc (f := 2 * n - 3) (j := 3) (a := n) (b := 2 * n - 4)
      (π := TauCeti.Nat.Partition.ones 3) (fun g h1 h2 h3 h4 hg ↦ by
        have : g ≠ n - 1 := by
          rintro rfl; refine not_mem_goodHooks_of_witness hg (n - 4) (n + 1) ?_ ?_ ?_ <;>
            simp only [hc₃, inHookBeta_ones_three] <;> omega
        omega)
      (fun g h1 h2 ↦ by
        by_cases hgn : g ≤ n + 1
        · refine goodHooks_of_betaSet (by omega) (by omega) (by omega) (by omega)
            fun x y hx0 hy0 hx hy ↦ ?_
          rw [hc₃, inHookBeta_ones_three] at hx hy ⊢; omega
        · exact goodHooks_of_lt (by omega) (by omega) (by omega) (by omega) (by rw [hc₃]; omega))
    rw [hfilt₁, hfilt₂, hfilt₃, Nat.card_Icc, Nat.card_Icc, Nat.card_Icc]; omega
  rwa [show (2 * n - 3) + 3 = 2 * n from by omega] at hadd

/-- For `7 ≤ n`, `PF (2 * n - 1) (2 * n - 4) = 3 * n - 17`. -/
theorem pf_two_mul_sub_four {n : ℕ} (hn : 7 ≤ n) : PF (2 * n - 1) (2 * n - 4) = 3 * n - 17 := by
  have hadd : PF ((2 * n - 4) + 3) (2 * n - 4) = 3 * n - 17 := by
    rw [pf_add_eq_sum_card_goodHooks (by omega), sum_partition_three]
    have hc₁ := card_indiscrete (by decide : 0 < 3)
    have hl₁ := Nat.Partition.largestPart_indiscrete 3
    have hc₂ := card_ss_one; have hl₂ := large_ss_one
    have hc₃ := card_ones 3; have hl₃ := large_ones (by decide : 0 < 3)
    have hfilt₁ := goodHooks_lt_Icc (2 * n - 4) 3 n (2 * n - 7) hc₁ (by omega)
      (by omega) (by omega) (by omega) (by omega) fun g h1 h2 h3 h4 hg ↦ by
        have : g ≠ n - 1 := by
          rintro rfl; refine not_mem_goodHooks_of_witness hg (n - 2) (n - 2) ?_ ?_ ?_ <;>
            simp only [hc₁, inHookBeta_indiscrete (by decide : 0 < 3)] <;> omega
        omega
    have hfilt₂ := goodHooks_lt_Icc (2 * n - 4) 3 (n + 1) (2 * n - 6) hc₂ (by omega)
      (by omega) (by omega) (by omega) (by omega) fun g h1 h2 h3 h4 hg ↦ by
        have : g ≠ n - 1 := by
          rintro rfl; refine not_mem_goodHooks_of_witness hg (n - 3) (n - 1) ?_ ?_ ?_ <;>
            simp only [hc₂, inHookBeta_ss_one] <;> omega
        have : g ≠ n := fun h ↦ by
          rw [h] at hg; refine not_mem_goodHooks_of_witness hg (n - 2) (n - 2) ?_ ?_ ?_ <;>
            simp only [hc₂, inHookBeta_ss_one] <;> omega
        omega
    have hfilt₃ := goodHooks_eq_Icc_erase (f := 2 * n - 4) (j := 3) (a := n) (b := 2 * n - 5)
      (c := n + 1) (π := TauCeti.Nat.Partition.ones 3) (fun g h1 h2 h3 h4 hg ↦ by
        have : g ≠ n - 1 := by
          rintro rfl; refine not_mem_goodHooks_of_witness hg (n - 4) n ?_ ?_ ?_ <;>
            simp only [hc₃, inHookBeta_ones_three] <;> omega
        have : g ≠ n + 1 := by
          rintro rfl; refine not_mem_goodHooks_of_witness hg (n - 2) (n - 2) ?_ ?_ ?_ <;>
            simp only [hc₃, inHookBeta_ones_three] <;> omega
        omega)
      (fun g h1 h2 hne ↦ by
        by_cases hgn : g = n
        · rw [hgn]; refine goodHooks_of_betaSet (by omega) (by omega) (by omega) (by omega)
            fun x y hx0 hy0 hx hy ↦ ?_
          rw [hc₃, inHookBeta_ones_three] at hx hy ⊢; omega
        · exact goodHooks_of_lt (by omega) (by omega) (by omega) (by omega) (by rw [hc₃]; omega))
    rw [hfilt₁, hfilt₂, hfilt₃, Finset.card_erase_of_mem (Finset.mem_Icc.mpr (by omega)),
      Nat.card_Icc, Nat.card_Icc, Nat.card_Icc]; omega
  rwa [show (2 * n - 4) + 3 = 2 * n - 1 from by omega] at hadd

/-! ### General upper bounds for `PF(2n, 2n - j)` -/

private theorem sum_const_sub_eq {ι : Type*} (s : Finset ι) (c : ℕ) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≤ c) : ∑ i ∈ s, (c - f i) = c * s.card - ∑ i ∈ s, f i := by
  have hadd : (∑ i ∈ s, (c - f i)) + ∑ i ∈ s, f i = c * s.card := by
    rw [← Finset.sum_add_distrib]; trans ∑ _i ∈ s, c
    · exact Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hf i hi)
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private theorem pf_le_bound_aux {f j : ℕ} (hf : 0 < f) :
    PF (f + j) f ≤
      partCount j * ((f + 1) / 2) - ∑ i ∈ Finset.Icc 1 ((f + 1) / 2), partGeLargestCount j i := by
  classical
  let T : Finset (Σ _ : ℕ, j.Partition) :=
    (Finset.Icc 1 ((f + 1) / 2)).sigma fun i ↦
      Finset.univ.filter fun π : j.Partition ↦ ¬ i ≤ π.largestPart
  have hPF_le : PF (f + j) f ≤ T.card := by
    rw [PF_def]; refine Finset.card_le_card_of_injOn
      (fun p ↦ ⟨f + 1 - p.parts.card, if h : frob p = f then stripHook hf p h else default⟩) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, mem_PFSet_of_pos (by omega)] at hp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
      have hlow : f / 2 + 1 ≤ p.parts.card := by
        have := half_frob_add_one_le_card_parts (by omega) hp.1; rwa [hp.2] at this
      have := card_parts_le_of_frob_eq (by omega) hp.2
      have := largestPart_stripHook_le hf p hp.2
      simp only [hp.2, ↓reduceDIte]; refine ⟨⟨by omega, by omega⟩, Finset.mem_univ _, ?_⟩; omega
    · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_coe, mem_PFSet_of_pos (by omega)] at hp₁ hp₂
      have := card_parts_le_of_frob_eq (by omega) hp₁.2
      have := card_parts_le_of_frob_eq (by omega) hp₂.2
      have hfst : f + 1 - p₁.parts.card = f + 1 - p₂.parts.card := congrArg Sigma.fst heq
      have hsnd : HEq (if h : frob p₁ = f then stripHook hf p₁ h else default)
          (if h : frob p₂ = f then stripHook hf p₂ h else default) := (Sigma.ext_iff.mp heq).2
      simp only [hp₁.2, hp₂.2, ↓reduceDIte] at hsnd
      rw [← addOuterHook_stripHook hf p₁ hp₁.2, ← addOuterHook_stripHook hf p₂ hp₂.2]
      exact addOuterHook_eq_of_eq _ _ _ _ _ _ _ _ (by omega) (eq_of_heq hsnd)
  have hT_card : T.card =
      partCount j * ((f + 1) / 2) - ∑ i ∈ Finset.Icc 1 ((f + 1) / 2), partGeLargestCount j i := by
    rw [Finset.card_sigma]; simp_rw [show ∀ i : ℕ,
        (Finset.univ.filter fun π : j.Partition ↦ ¬ i ≤ π.largestPart).card =
          partCount j - partGeLargestCount j i from fun i ↦ by
      rw [partCount_def, partGeLargestCount_def]
      have hsum := card_filter_add_card_filter_not (Finset.univ : Finset j.Partition)
        (i ≤ ·.largestPart)
      rw [Finset.card_univ] at hsum; omega]
    rw [sum_const_sub_eq _ _ _ fun i _ ↦ by
      rw [partCount_def, partGeLargestCount_def, ← Finset.card_univ]
      exact Finset.card_filter_le _ _, Nat.card_Icc]; congr 2
  exact hPF_le.trans_eq hT_card

/-- For `j < 2 * n`, the number `PF (2 * n) (2 * n - j)` is bounded above by
`partCount j * ((2 * n - j + 1) / 2) - ∑ i ∈ Finset.Icc 1 (n - j / 2), partGeLargestCount j i`.
-/
theorem pf_le_bound {n j : ℕ} (hj : j < 2 * n) :
    PF (2 * n) (2 * n - j) ≤ partCount j * ((2 * n - j + 1) / 2) -
        ∑ i ∈ Finset.Icc 1 (n - j / 2), partGeLargestCount j i := by
  have haux := pf_le_bound_aux (j := j) (f := 2 * n - j) (by omega)
  have hhalf : (2 * n - j + 1) / 2 = n - j / 2 := by omega
  rw [show (2 * n - j) + j = 2 * n from by omega, hhalf] at haux; rwa [hhalf]

/-- For `j < 2 * n`, `PF (2 * n) (2 * n - j) ≤ partCount j * ((2 * n - j + 1) / 2)`. -/
theorem pf_le_mul {n j : ℕ} (hj : j < 2 * n) :
    PF (2 * n) (2 * n - j) ≤ partCount j * ((2 * n - j + 1) / 2) :=
  (pf_le_bound hj).trans (Nat.sub_le _ _)

/-- For `0 < j` and `j < 2 * n`, the inequality
`PF (2 * n) (2 * n - j) < partCount j * ((2 * n - j + 1) / 2)` is strict. -/
theorem pf_lt_of_pos {n j : ℕ} (hj : j < 2 * n) (hjpos : 0 < j) :
    PF (2 * n) (2 * n - j) < partCount j * ((2 * n - j + 1) / 2) := by
  have hle := pf_le_bound hj; have hpos_one : 0 < partGeLargestCount j 1 := by
    rw [partGeLargestCount_def, Finset.card_pos]
    exact ⟨Nat.Partition.indiscrete j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [Nat.Partition.largestPart_indiscrete]; exact hjpos⟩⟩
  have hpos_sum : 0 < ∑ i ∈ Finset.Icc 1 (n - j / 2), partGeLargestCount j i :=
    lt_of_lt_of_le hpos_one (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hsum_le : ∑ i ∈ Finset.Icc 1 (n - j / 2), partGeLargestCount j i ≤
      partCount j * ((2 * n - j + 1) / 2) := by
    calc ∑ i ∈ Finset.Icc 1 (n - j / 2), partGeLargestCount j i
        ≤ ∑ _i ∈ Finset.Icc 1 (n - j / 2), partCount j := Finset.sum_le_sum fun i _ ↦ by
          rw [partGeLargestCount_def, partCount_def, ← Finset.card_univ]
          exact Finset.card_filter_le _ _
      _ = partCount j * ((2 * n - j + 1) / 2) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1; omega
  omega

/-! ### Frobenius recurrence for `n ≥ 4 * k + 3` -/

private theorem firstColHook_one_le_mult_add {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hcard : 2 ≤ p.parts.card) :
    (YoungDiagram.ofPartition p).firstColHook 1 ≤ mult p + (n - frob p) := by
  set μ := YoungDiagram.ofPartition p
  have hcol : μ.colLen 0 = p.parts.card := YoungDiagram.colLen_zero_ofPartition p
  have h1col : 1 < μ.colLen 0 := by omega
  have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h1col)
  have hf1 : μ.firstColHook 1 = (μ.rowLen 1 - 1) + 1 + (μ.colLen 0 - 2) := by
    rw [YoungDiagram.firstColHook_eq_rowLen_add h1col]; omega
  have hdiff_card : (μ.cells \ μ.hook (0, 0)).card = n - frob p := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.hook_subset_cells
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 0)))]
    change μ.card - (μ.hook (0, 0)).card = n - frob p
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_hook, frob_of_pos hn]
  let S₁ : Finset (ℕ × ℕ) := (Finset.Ico 1 (μ.rowLen 1)).image fun j ↦ (1, j)
  let S₂ : Finset (ℕ × ℕ) :=
    ((Finset.Ico 2 (μ.colLen 0)).filter fun i ↦ 2 ≤ μ.rowLen i).image fun i ↦ (i, 1)
  have hS₁_sub : S₁ ⊆ μ.cells \ μ.hook (0, 0) := fun c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩; rw [Finset.mem_Ico] at hj
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_hook]
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj.2, ?_⟩
    rintro (h | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> simp_all
  have hS₂_sub : S₂ ⊆ μ.cells \ μ.hook (0, 0) := fun c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩; rw [Finset.mem_filter, Finset.mem_Ico] at hi
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_hook]
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega), ?_⟩
    rintro (h | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> simp_all
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun c h₁ h₂ ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨j, _, heq₁⟩
    rcases Finset.mem_image.mp h₂ with ⟨i, hi, heq₂⟩; rw [Finset.mem_filter, Finset.mem_Ico] at hi
    have : 1 = i := congrArg Prod.fst (heq₁.trans heq₂.symm); omega
  have hle_diff : (μ.rowLen 1 - 1) +
      ((Finset.Ico 2 (μ.colLen 0)).filter fun i ↦ 2 ≤ μ.rowLen i).card ≤ n - frob p := by
    rw [← show S₁.card = μ.rowLen 1 - 1 from by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h, Nat.card_Ico],
      ← show S₂.card = ((Finset.Ico 2 (μ.colLen 0)).filter fun i ↦ 2 ≤ μ.rowLen i).card from
        Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h,
      ← Finset.card_union_of_disjoint hdisj, ← hdiff_card]
    exact Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
  have hsplit_col : ((Finset.Ico 2 (μ.colLen 0)).filter fun i ↦ μ.rowLen i = 1).card +
      ((Finset.Ico 2 (μ.colLen 0)).filter fun i ↦ 2 ≤ μ.rowLen i).card = μ.colLen 0 - 2 := by
    have hsplit := card_filter_add_card_filter_not (Finset.Ico 2 (μ.colLen 0)) (μ.rowLen · = 1)
    rw [show (Finset.Ico 2 (μ.colLen 0)).filter (fun i ↦ ¬ μ.rowLen i = 1) =
        (Finset.Ico 2 (μ.colLen 0)).filter (fun i ↦ 2 ≤ μ.rowLen i) from
      Finset.filter_congr fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi.2); omega,
      Nat.card_Ico] at hsplit; exact hsplit
  have hones_le : ((Finset.Ico 2 (μ.colLen 0)).filter fun i ↦ μ.rowLen i = 1).card ≤
      p.parts.count 1 := by
    rw [count_eq_card_filter_rowLen, ← hcol]; exact Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢; exact ⟨hi.1.2, hi.2⟩
  rw [hf1, mult_def]; omega

private theorem le_mult_of_frob_eq_sub {N k : ℕ} (hk : 2 * k + 1 ≤ N - k) {p : N.Partition}
    (hp : IsNumSemigroupPartition p) (hfrob : frob p = N - k) (hcard2 : 2 ≤ p.parts.card) :
    (N - 2 * k + 1) / 2 ≤ mult p := by
  have hn : 0 < N := by omega
  set μ := YoungDiagram.ofPartition p
  have hcol : μ.colLen 0 = p.parts.card := YoungDiagram.colLen_zero_ofPartition p
  have h0 : 0 < μ.colLen 0 := by omega
  have h1 : 1 < μ.colLen 0 := by omega
  have hf1 : μ.firstColHook 1 ≤ mult p + k := by
    have := firstColHook_one_le_mult_add hn hcard2
    change μ.firstColHook 1 ≤ mult p + (N - frob p) at this; omega
  have hdiff : μ.firstColHook 0 - μ.firstColHook 1 = μ.rowLen 0 - μ.rowLen 1 + 1 := by
    rw [YoungDiagram.firstColHook_eq_rowLen_add h0, YoungDiagram.firstColHook_eq_rowLen_add h1]
    have := μ.rowLen_anti 0 1 (Nat.zero_le 1); omega
  have := YoungDiagram.firstColHook_lt_firstColHook Nat.zero_lt_one h1
  have : μ.rowLen 0 - μ.rowLen 1 < mult p := rowLen_sub_succ_lt_mult hp 0
  have : μ.firstColHook 0 = N - k := by
    rw [YoungDiagram.firstColHook_apply, ← frob_of_pos hn p, hfrob]
  omega

private theorem mem_betaSet_erase_frob_le_firstColHook_one {n : ℕ} (hn : 0 < n)
    {p : n.Partition} {b : ℕ} (hb : b ∈ p.betaSet.erase (frob p)) :
    b ≤ (YoungDiagram.ofPartition p).firstColHook 1 := by
  rw [Finset.mem_erase, Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff,
    YoungDiagram.colLen_zero_ofPartition] at hb
  rcases hb with ⟨hbne, ⟨i, hi, hi_eq⟩⟩; rw [← hi_eq]
  have hf0 : (YoungDiagram.ofPartition p).firstColHook 0 = frob p := by
    rw [YoungDiagram.firstColHook_apply, frob_of_pos hn p]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact absurd (hi_eq.symm.trans hf0) hbne
  · rcases eq_or_lt_of_le (by omega : 1 ≤ i) with rfl | h1i
    · exact le_rfl
    · exact (YoungDiagram.firstColHook_lt_firstColHook h1i
        (by rw [YoungDiagram.colLen_zero_ofPartition]; exact hi)).le

private theorem rowLen_zero_pos {m : ℕ} (hm : 0 < m) (q : m.Partition) :
    0 < (YoungDiagram.ofPartition q).rowLen 0 := by
  rw [← Nat.Partition.largestPart_eq_rowLen_zero]; exact Nat.Partition.largestPart_pos hm q

private theorem rowExtend_antitone {m : ℕ} (hm : 0 < m) (q : m.Partition) :
    Antitone (fun i : Fin (q.parts.card + 1) ↦
      if (i : ℕ) = 0 then (YoungDiagram.ofPartition q).rowLen 0 + 1
      else if (i : ℕ) < q.parts.card then (YoungDiagram.ofPartition q).rowLen i else 1) := by
  set μ := YoungDiagram.ofPartition q
  have hcol : μ.colLen 0 = q.parts.card := YoungDiagram.colLen_zero_ofPartition q
  have := rowLen_zero_pos hm q; intro i j hij; have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  rcases eq_or_ne (i : ℕ) 0 with hi | hi <;> rcases eq_or_ne (j : ℕ) 0 with hj | hj
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceIte]; by_cases hjj : (j : ℕ) < q.parts.card
    · simp only [hjj, ↓reduceIte]; have := μ.rowLen_anti 0 j (Nat.zero_le _); omega
    · simp only [hjj, ↓reduceIte]; omega
  · omega
  · simp only [hi, hj, ↓reduceIte]
    by_cases hii : (i : ℕ) < q.parts.card <;> by_cases hjj : (j : ℕ) < q.parts.card
    · simp only [hii, hjj, ↓reduceIte]; exact μ.rowLen_anti i j hij'
    · simp only [hii, hjj, ↓reduceIte]
      exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by rwa [hcol]))
    · omega
    · simp only [hii, hjj, ↓reduceIte, le_rfl]

private def rowExtend {m : ℕ} (hm : 0 < m) (q : m.Partition) : (m + 2).Partition :=
  (YoungDiagram.ofRowLensFin _ (rowExtend_antitone hm q)).toPartition <| by
    set μ := YoungDiagram.ofPartition q
    have hcol : μ.colLen 0 = q.parts.card := YoungDiagram.colLen_zero_ofPartition q
    have hcard := card_parts_pos_of_pos hm q
    rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_eq_sum_range (fun i ↦
      if i = 0 then μ.rowLen 0 + 1 else if i < q.parts.card then μ.rowLen i else 1) _,
      Finset.sum_range_succ, show ∑ i ∈ Finset.range q.parts.card,
        (if i = 0 then μ.rowLen 0 + 1 else if i < q.parts.card then μ.rowLen i else 1) =
        ∑ i ∈ Finset.range q.parts.card, (if i = 0 then μ.rowLen 0 + 1 else μ.rowLen i) from
        Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; split_ifs <;> rfl]
    simp only [Nat.ne_of_gt hcard, ↓reduceIte, lt_irrefl]
    have hsplit : q.parts.card = (q.parts.card - 1) + 1 := by omega
    have hsum1 : ∑ i ∈ Finset.range q.parts.card,
        (if i = 0 then μ.rowLen 0 + 1 else μ.rowLen i) = m + 1 := by
      have hfull : ∑ i ∈ Finset.range q.parts.card, μ.rowLen i = m := by
        rw [← hcol, ← YoungDiagram.card_eq_sum_range_rowLen μ le_rfl, YoungDiagram.card_ofPartition]
      conv_lhs => rw [hsplit, Finset.sum_range_succ']
      conv_rhs => rw [← hfull, hsplit, Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]; omega
    omega

private theorem rowLen_rowExtend {m : ℕ} (hm : 0 < m) (q : m.Partition) (i : ℕ) :
    (YoungDiagram.ofPartition (rowExtend hm q)).rowLen i =
      if i = 0 then (YoungDiagram.ofPartition q).rowLen 0 + 1
      else if i < q.parts.card then (YoungDiagram.ofPartition q).rowLen i
      else if i = q.parts.card then 1 else 0 := by
  rw [rowExtend, YoungDiagram.ofPartition_toPartition]; by_cases hi : i < q.parts.card + 1
  · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]; dsimp only; split_ifs <;> omega
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]; split_ifs <;> omega

private theorem card_parts_rowExtend {m : ℕ} (hm : 0 < m) (q : m.Partition) :
    (rowExtend hm q).parts.card = q.parts.card + 1 := by
  rw [← YoungDiagram.colLen_zero_ofPartition, rowExtend, YoungDiagram.ofPartition_toPartition]
  apply le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
  by_contra! hlt; set c := (YoungDiagram.ofRowLensFin _ (rowExtend_antitone hm q)).colLen 0
  have hzero : (YoungDiagram.ofRowLensFin _ (rowExtend_antitone hm q)).rowLen c = 0 :=
    YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl
  rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨c, hlt⟩] at hzero; dsimp only at hzero
  split_ifs at hzero
  have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
    (by rwa [YoungDiagram.colLen_zero_ofPartition])); omega

private theorem frob_rowExtend {m : ℕ} (hm : 0 < m) (q : m.Partition) :
    frob (rowExtend hm q) = frob q + 2 := by
  rw [frob_eq_rowLen_zero_add_card_sub_one (by omega), frob_eq_rowLen_zero_add_card_sub_one hm,
    rowLen_rowExtend hm q 0, card_parts_rowExtend hm q]; simp only [↓reduceIte]
  have := card_parts_pos_of_pos hm q; have := rowLen_zero_pos hm q; omega

private theorem rowLen_one_lt_zero_rowExtend {m : ℕ} (hm : 0 < m) (q : m.Partition) :
    (YoungDiagram.ofPartition (rowExtend hm q)).rowLen 1 <
      (YoungDiagram.ofPartition (rowExtend hm q)).rowLen 0 := by
  rw [rowLen_rowExtend hm q 0, rowLen_rowExtend hm q 1]; simp only [↓reduceIte, one_ne_zero]
  have := rowLen_zero_pos hm q; split_ifs
  · have := (YoungDiagram.ofPartition q).rowLen_anti 0 1 (Nat.zero_le 1); omega
  · omega
  · omega

private theorem betaSet_rowExtend {m : ℕ} (hm : 0 < m) (q : m.Partition) :
    (rowExtend hm q).betaSet =
      insert 1 (insert (frob q + 2) ((q.betaSet.erase (frob q)).image (· + 1))) := by
  set p := rowExtend hm q
  have hcolp : (YoungDiagram.ofPartition p).colLen 0 = q.parts.card + 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition, card_parts_rowExtend]
  have hcolq : (YoungDiagram.ofPartition q).colLen 0 = q.parts.card :=
    YoungDiagram.colLen_zero_ofPartition q
  have hfrob0 : (YoungDiagram.ofPartition q).firstColHook 0 = frob q := by
    rw [YoungDiagram.firstColHook_apply, frob_of_pos hm q]
  have := frob_eq_rowLen_zero_add_card_sub_one hm q; have := card_parts_pos_of_pos hm q
  have := rowLen_zero_pos hm q
  ext x; rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff, hcolp]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
    Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff, hcolq]; constructor
  · rintro ⟨i, hi, rfl⟩
    rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcolp]; omega), hcolp,
      rowLen_rowExtend hm q i]
    split_ifs with hi0 hilt hieq
    · right; left; subst hi0; omega
    · right; right; refine ⟨(YoungDiagram.ofPartition q).firstColHook i, ⟨?_, ⟨i, hilt, rfl⟩⟩, ?_⟩
      · rw [← hfrob0]; exact (YoungDiagram.firstColHook_lt_firstColHook (by omega)
          (by rw [hcolq]; omega)).ne
      · rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcolq]; omega), hcolq]; omega
    · left; omega
    · omega
  · rintro (rfl | rfl | ⟨y, ⟨hne, ⟨i, hi, rfl⟩⟩, rfl⟩)
    · refine ⟨q.parts.card, by omega, ?_⟩
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcolp]; omega), hcolp,
        rowLen_rowExtend hm q]; split_ifs <;> omega
    · refine ⟨0, by omega, ?_⟩
      rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcolp]; omega), hcolp,
        rowLen_rowExtend hm q 0]; simp only [↓reduceIte]; omega
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact absurd hfrob0 hne
      · refine ⟨i, by omega, ?_⟩
        rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcolp]; omega), hcolp,
          rowLen_rowExtend hm q i]; split_ifs
        · omega
        · have := YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcolq]; omega)
          rw [hcolq] at this; omega

private theorem rowLen_last_eq_one_of_one_mem {m : ℕ} (hm : 0 < m) (p : (m + 2).Partition)
    (h1 : 1 ∈ p.parts)
    (hdiff : (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0) :
    2 ≤ p.parts.card ∧ 2 ≤ (YoungDiagram.ofPartition p).rowLen 0 ∧
      (YoungDiagram.ofPartition p).rowLen (p.parts.card - 1) = 1 := by
  have hrow0_ge2 : 2 ≤ (YoungDiagram.ofPartition p).rowLen 0 := by
    by_contra! hle; have hrow1 : (YoungDiagram.ofPartition p).rowLen 1 = 0 := by omega
    have hcol1 : (YoungDiagram.ofPartition p).colLen 0 ≤ 1 := by
      by_contra! hgt
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt); omega
    rw [YoungDiagram.colLen_zero_ofPartition] at hcol1
    have hsum_le : p.parts.sum ≤ p.parts.card * p.largestPart :=
      p.parts.sum_le_card_nsmul p.largestPart fun _ hx ↦ Nat.Partition.le_largestPart_of_mem hx
    rw [p.parts_sum, Nat.Partition.largestPart_eq_rowLen_zero] at hsum_le
    have : m + 2 ≤ 1 * 1 := hsum_le.trans (Nat.mul_le_mul hcol1 (by omega)); omega
  have hcnt_pos : 0 < p.parts.count 1 := Multiset.count_pos.mpr h1
  rw [count_eq_card_filter_rowLen, Finset.card_pos] at hcnt_pos
  obtain ⟨i₀, hi₀⟩ := hcnt_pos; rw [Finset.mem_filter, Finset.mem_range] at hi₀
  have := card_parts_pos_of_pos (by omega) p
  have : 0 < (YoungDiagram.ofPartition p).rowLen (p.parts.card - 1) :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
      (by rw [YoungDiagram.colLen_zero_ofPartition]; omega))
  have : (YoungDiagram.ofPartition p).rowLen (p.parts.card - 1) ≤ 1 := by
    have := (YoungDiagram.ofPartition p).rowLen_anti i₀ (p.parts.card - 1) (by omega)
    rw [hi₀.2] at this; exact this
  have hlast1 : (YoungDiagram.ofPartition p).rowLen (p.parts.card - 1) = 1 := by omega
  have hcard2 : 2 ≤ p.parts.card := by
    by_contra! hlt; have h1c : p.parts.card = 1 := by omega
    rw [h1c, Nat.sub_self] at hlast1; omega
  exact ⟨hcard2, hrow0_ge2, hlast1⟩

private theorem rowShrink_antitone {m : ℕ} (_hm : 0 < m) (p : (m + 2).Partition)
    (_h1 : 1 ∈ p.parts)
    (hdiff : (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0) :
    Antitone (fun i : Fin (p.parts.card - 1) ↦
      if (i : ℕ) = 0 then (YoungDiagram.ofPartition p).rowLen 0 - 1
      else (YoungDiagram.ofPartition p).rowLen i) := by
  intro i j hij; have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  rcases eq_or_ne (i : ℕ) 0 with hi | hi <;> rcases eq_or_ne (j : ℕ) 0 with hj | hj
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceIte]; have := (YoungDiagram.ofPartition p).rowLen_anti 1 j (by omega)
    omega
  · omega
  · simp only [hi, hj, ↓reduceIte]; exact (YoungDiagram.ofPartition p).rowLen_anti i j hij'

private def rowShrink {m : ℕ} (hm : 0 < m) (p : (m + 2).Partition) (h1 : 1 ∈ p.parts)
    (hdiff : (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0) :
    m.Partition :=
  (YoungDiagram.ofRowLensFin _ (rowShrink_antitone hm p h1 hdiff)).toPartition <| by
    obtain ⟨hcard2, hrow0, hlast⟩ := rowLen_last_eq_one_of_one_mem hm p h1 hdiff
    set μ := YoungDiagram.ofPartition p
    have hcol : μ.colLen 0 = p.parts.card := YoungDiagram.colLen_zero_ofPartition p
    rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_eq_sum_range (fun i ↦
      if i = 0 then μ.rowLen 0 - 1 else μ.rowLen i) (p.parts.card - 1),
      show p.parts.card - 1 = (p.parts.card - 2) + 1 from by omega, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    have hfull : (∑ i ∈ Finset.range (p.parts.card - 2), μ.rowLen (i + 1)) +
        μ.rowLen (p.parts.card - 1) + μ.rowLen 0 = m + 2 := by
      rw [← show ∑ i ∈ Finset.range (p.parts.card - 1), μ.rowLen (i + 1) =
          (∑ i ∈ Finset.range (p.parts.card - 2), μ.rowLen (i + 1)) +
            μ.rowLen (p.parts.card - 1) from by
          rw [show p.parts.card - 1 = (p.parts.card - 2) + 1 from by omega, Finset.sum_range_succ],
        show (∑ i ∈ Finset.range (p.parts.card - 1), μ.rowLen (i + 1)) + μ.rowLen 0 =
          ∑ i ∈ Finset.range p.parts.card, μ.rowLen i from by
          conv_rhs => rw [show p.parts.card = (p.parts.card - 1) + 1 from by omega,
            Finset.sum_range_succ'],
        ← hcol, ← YoungDiagram.card_eq_sum_range_rowLen μ le_rfl, YoungDiagram.card_ofPartition]
    change (∑ i ∈ Finset.range (p.parts.card - 2), μ.rowLen (i + 1)) + (μ.rowLen 0 - 1) = m
    change μ.rowLen (p.parts.card - 1) = 1 at hlast; change 2 ≤ μ.rowLen 0 at hrow0; omega

private theorem rowLen_rowShrink {m : ℕ} (hm : 0 < m) (p : (m + 2).Partition) (h1 : 1 ∈ p.parts)
    (hdiff : (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0)
    (i : ℕ) :
    (YoungDiagram.ofPartition (rowShrink hm p h1 hdiff)).rowLen i =
      if i = 0 then (YoungDiagram.ofPartition p).rowLen 0 - 1
      else if i < p.parts.card - 1 then (YoungDiagram.ofPartition p).rowLen i else 0 := by
  rw [rowShrink, YoungDiagram.ofPartition_toPartition]; by_cases hi : i < p.parts.card - 1
  · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]; dsimp only; split_ifs <;> omega
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]
    have := (rowLen_last_eq_one_of_one_mem hm p h1 hdiff).1; split_ifs <;> omega

private theorem rowShrink_rowExtend {m : ℕ} (hm : 0 < m) (q : m.Partition)
    (h1 : 1 ∈ (rowExtend hm q).parts)
    (hdiff : (YoungDiagram.ofPartition (rowExtend hm q)).rowLen 1 <
      (YoungDiagram.ofPartition (rowExtend hm q)).rowLen 0) :
    rowShrink hm (rowExtend hm q) h1 hdiff = q := by
  apply YoungDiagram.ofPartition_injective; apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_rowShrink, card_parts_rowExtend, rowLen_rowExtend hm q i]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [↓reduceIte, rowLen_rowExtend hm q 0]; omega
  · by_cases hic : i < q.parts.card <;> simp only [hi0.ne', hic, ↓reduceIte, Nat.add_sub_cancel]
    exact (YoungDiagram.rowLen_eq_zero_of_colLen_le
      (by rw [YoungDiagram.colLen_zero_ofPartition]; exact not_lt.mp hic)).symm

private theorem rowExtend_rowShrink {m : ℕ} (hm : 0 < m) (p : (m + 2).Partition)
    (h1 : 1 ∈ p.parts)
    (hdiff : (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0) :
    rowExtend hm (rowShrink hm p h1 hdiff) = p := by
  obtain ⟨hcard2, hrow0, hlast⟩ := rowLen_last_eq_one_of_one_mem hm p h1 hdiff
  have hcol_s : (rowShrink hm p h1 hdiff).parts.card = p.parts.card - 1 := by
    rw [← YoungDiagram.colLen_zero_ofPartition]; apply le_antisymm
    · rw [rowShrink, YoungDiagram.ofPartition_toPartition]
      exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
    · by_contra! hlt; set c := (YoungDiagram.ofPartition (rowShrink hm p h1 hdiff)).colLen 0
      have hzero : (YoungDiagram.ofPartition (rowShrink hm p h1 hdiff)).rowLen c = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl
      rw [rowLen_rowShrink] at hzero; split_ifs at hzero
      · omega
      · have : 0 < (YoungDiagram.ofPartition p).rowLen c :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
            (by rw [YoungDiagram.colLen_zero_ofPartition p]; omega))
        omega
  apply YoungDiagram.ofPartition_injective; apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_rowExtend hm, hcol_s]; rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [↓reduceIte, rowLen_rowShrink hm p h1 hdiff 0]; omega
  · by_cases hilt : i < p.parts.card - 1
    · simp only [hi0.ne', hilt, ↓reduceIte, rowLen_rowShrink hm p h1 hdiff i]
    · by_cases hieq : i = p.parts.card - 1
      · subst hieq; simp only [hi0.ne', hilt, ↓reduceIte]; exact hlast.symm
      · simp only [hi0.ne', hilt, hieq, ↓reduceIte]; exact (YoungDiagram.rowLen_eq_zero_of_colLen_le
          (by rw [YoungDiagram.colLen_zero_ofPartition p]; omega)).symm

private theorem isNumSemigroupPartition_rowExtend {m k : ℕ} (hm : 4 * k + 1 ≤ m)
    {q : m.Partition} (hq : IsNumSemigroupPartition q) (hfrob : frob q = m - k) :
    IsNumSemigroupPartition (rowExtend (by omega : 0 < m) q) := by
  have hm0 : 0 < m := by omega
  set p := rowExtend hm0 q
  have hbeta_bnd : ∀ b ∈ q.betaSet.erase (frob q), b ≤ 2 * mult q - 1 := fun b hb ↦ by
    have hq_card : 2 ≤ q.parts.card := by
      have hle := Finset.card_erase_lt_of_mem (frob_mem_betaSet hm0 q)
      rw [Nat.Partition.card_betaSet] at hle; have := Finset.card_pos.mpr ⟨b, hb⟩; omega
    have := le_mult_of_frob_eq_sub (by omega) hq hfrob hq_card
    have := mem_betaSet_erase_frob_le_firstColHook_one hm0 hb
    have := firstColHook_one_le_mult_add hm0 hq_card; omega
  intro x hx y hy; rcases Nat.eq_zero_or_pos x with rfl | hx0; · simpa using hy
  rcases Nat.eq_zero_or_pos y with rfl | hy0; · simpa using hx
  by_cases hbig : frob q + 1 ≤ x ∨ frob q + 1 ≤ y
  · refine mem_numSet_of_frob_lt p ?_; rw [frob_rowExtend hm0 q]
    have : x ≠ 1 := fun h ↦ by
      subst h; rw [mem_numSet_iff, betaSet_rowExtend hm0 q] at hx
      exact hx (Finset.mem_insert_self _ _)
    have : y ≠ 1 := fun h ↦ by
      subst h; rw [mem_numSet_iff, betaSet_rowExtend hm0 q] at hy
      exact hy (Finset.mem_insert_self _ _)
    omega
  · push Not at hbig
    rw [mem_numSet_iff, betaSet_rowExtend hm0 q, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_image] at hx hy ⊢; push Not at hx hy
    have hx_q : x - 1 ∈ numSet q := by
      rw [mem_numSet_iff]; intro hxb; rcases eq_or_ne (x - 1) (frob q) with _ | hne
      · omega
      · exact hx.2.2 (x - 1) (Finset.mem_erase.mpr ⟨hne, hxb⟩) (by omega)
    have hy_q : y - 1 ∈ numSet q := by
      rw [mem_numSet_iff]; intro hyb; rcases eq_or_ne (y - 1) (frob q) with _ | hne
      · omega
      · exact hy.2.2 (y - 1) (Finset.mem_erase.mpr ⟨hne, hyb⟩) (by omega)
    have hsum_q := hq _ hx_q _ hy_q; have hne_f : (x - 1) + (y - 1) ≠ frob q := fun heq ↦ by
      rw [heq] at hsum_q; exact hsum_q (frob_mem_betaSet hm0 q)
    have := mult_le_of_mem_numSet q (by omega) hx_q; have := mult_le_of_mem_numSet q (by omega) hy_q
    rintro (h1 | h2 | ⟨b, hb, hxy⟩) <;> [omega; omega; (have := hbeta_bnd b hb; omega)]

private theorem mult_rowExtend {m : ℕ} (hm : 0 < m) (q : m.Partition) (hL2 : 1 < q.largestPart) :
    mult (rowExtend hm q) = mult q + 1 := by
  rw [mult_def, mult_def, count_eq_card_filter_rowLen, count_eq_card_filter_rowLen,
    card_parts_rowExtend hm q, show (Finset.range (q.parts.card + 1)).filter
      (fun i ↦ (YoungDiagram.ofPartition (rowExtend hm q)).rowLen i = 1) =
      insert q.parts.card ((Finset.range q.parts.card).filter
        fun i ↦ (YoungDiagram.ofPartition q).rowLen i = 1) from by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    rw [rowLen_rowExtend hm q i]; have hrow0 : 2 ≤ (YoungDiagram.ofPartition q).rowLen 0 := by
      rwa [← Nat.Partition.largestPart_eq_rowLen_zero]
    have hcard_q := card_parts_pos_of_pos hm q; split_ifs with hi0 hilt hieq
    · subst hi0; exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with h | h <;> omega⟩
    · exact ⟨fun h ↦ Or.inr ⟨hilt, h.2⟩,
        fun h ↦ Or.elim h (fun h' ↦ by omega) fun ⟨_, h'⟩ ↦ ⟨by omega, h'⟩⟩
    · exact ⟨fun _ ↦ Or.inl hieq, fun h ↦ Or.elim h (fun _ ↦ ⟨by omega, rfl⟩) fun ⟨_, _⟩ ↦ by omega⟩
    · exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with rfl | ⟨_, _⟩ <;> omega⟩,
    Finset.card_insert_of_notMem (by simp)]

private theorem isNumSemigroupPartition_rowShrink {m k : ℕ} (hm : 4 * k + 1 ≤ m)
    {p : (m + 2).Partition} (hp : IsNumSemigroupPartition p) (hfrob : frob p = m + 2 - k)
    (hdiff : (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0) :
    IsNumSemigroupPartition (rowShrink (by omega : 0 < m) p
      (one_mem_parts_of_isNumSemigroupPartition (by omega) hp) hdiff) := by
  have hm0 : 0 < m := by omega
  have h1 := one_mem_parts_of_isNumSemigroupPartition (by omega : 0 < m + 2) hp
  set q := rowShrink hm0 p h1 hdiff
  have hp_eq : rowExtend hm0 q = p := rowExtend_rowShrink hm0 p h1 hdiff
  have hfrob_q : frob q = m - k := by
    have := frob_rowExtend hm0 q; rw [hp_eq, hfrob] at this; omega
  rcases le_or_gt q.largestPart 1 with hL1 | hL2
  · have hmult_q : mult q = m + 1 := by
      have hall1 : ∀ a ∈ q.parts, a = 1 := fun a ha ↦ by
        have := q.parts_pos ha; have := Nat.Partition.le_largestPart_of_mem ha; omega
      have hrep := Multiset.eq_replicate_card.mpr hall1
      have hcard : q.parts.card = m := by
        have := congrArg Multiset.sum hrep; simpa [q.parts_sum] using this.symm
      rw [mult_def, hrep, hcard, Multiset.count_replicate]; simp only [↓reduceIte]
    apply isNumSemigroupPartition_of_frob_lt_two_mul_mult; rw [hfrob_q, hmult_q]; omega
  · have hmult_p : mult p = mult q + 1 := by rw [← hp_eq, mult_rowExtend hm0 q hL2]
    have hp_card : 2 ≤ p.parts.card := by
      have := half_frob_add_one_le_card_parts (by omega : 0 < m + 2) hp; omega
    have hmult_q : k + 1 ≤ mult q := by
      have := le_mult_of_frob_eq_sub (by omega) hp hfrob hp_card; omega
    have hbeta_bnd : ∀ b ∈ q.betaSet.erase (frob q), b < 2 * mult q := fun b hb ↦ by
      have hb_p : b + 1 ∈ p.betaSet := by
        rw [← hp_eq, betaSet_rowExtend hm0 q]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))
      have hb_ne_f : b + 1 ≠ frob p := by
        have := le_frob_of_mem_betaSet q (Finset.mem_of_mem_erase hb)
        rw [← hp_eq, frob_rowExtend hm0 q]; omega
      have := mem_betaSet_erase_frob_le_firstColHook_one (by omega : 0 < m + 2)
        (Finset.mem_erase.mpr ⟨hb_ne_f, hb_p⟩)
      have := firstColHook_one_le_mult_add (by omega : 0 < m + 2) hp_card; omega
    have hmem_p (z : ℕ) (hz0 : 0 < z) (_hzle : z ≤ frob q) (hz : z ∈ numSet q) :
        z + 1 ∈ numSet p := by
      rw [mem_numSet_iff, ← hp_eq, betaSet_rowExtend hm0 q, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_image]
      rintro (h1' | h2' | ⟨a, ha, hae⟩)
      · omega
      · omega
      · rw [show a = z from by omega] at ha; exact hz (Finset.mem_of_mem_erase ha)
    intro x hx y hy; rcases Nat.eq_zero_or_pos x with rfl | hx0; · simpa using hy
    rcases Nat.eq_zero_or_pos y with rfl | hy0; · simpa using hx
    by_cases hbig : frob q < x ∨ frob q < y
    · exact mem_numSet_of_frob_lt q (by omega)
    · push Not at hbig
      have hsum_p := hp _ (hmem_p x hx0 hbig.1 hx) _ (hmem_p y hy0 hbig.2 hy)
      have hne_f : x + y ≠ frob q := fun heq ↦ by
        have hfp := frob_mem_betaSet (by omega : 0 < m + 2) p
        have hfp_eq : frob p = frob q + 2 := hp_eq ▸ frob_rowExtend hm0 q
        rw [hfp_eq] at hfp
        exact hsum_p (by rw [show (x + 1) + (y + 1) = frob q + 2 from by omega]; exact hfp)
      have := mult_le_of_mem_numSet q hx0 hx; have := mult_le_of_mem_numSet q hy0 hy
      rw [mem_numSet_iff]; intro hmem
      have := hbeta_bnd (x + y) (Finset.mem_erase.mpr ⟨hne_f, hmem⟩); omega

private theorem card_B_eq_partCount {N f k : ℕ} (hN : N = f + k) (hf : 3 * k + 3 ≤ f) :
    ((PFSet N f).filter fun p ↦
        (YoungDiagram.ofPartition p).rowLen 1 = (YoungDiagram.ofPartition p).rowLen 0).card =
      partCount k := by
  subst hN
  classical
  have hfpos : 0 < f := by omega
  rw [partCount_def]; refine Finset.card_bij (fun p hp ↦
    stripHook hfpos p ((mem_PFSet_of_pos (by omega)).mp (Finset.mem_filter.mp hp).1).2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have h₁ := Finset.mem_filter.mp hp₁; have h₂ := Finset.mem_filter.mp hp₂
    have hfrob₁ := ((mem_PFSet_of_pos (by omega)).mp h₁.1).2
    have hfrob₂ := ((mem_PFSet_of_pos (by omega)).mp h₂.1).2
    have hc (p : (f + k).Partition) (hfp : frob p = f)
        (heqr : (YoungDiagram.ofPartition p).rowLen 1 = (YoungDiagram.ofPartition p).rowLen 0) :
        p.parts.card = f - (stripHook hfpos p hfp).largestPart := by
      have : (stripHook hfpos p hfp).largestPart = (YoungDiagram.ofPartition p).rowLen 0 - 1 := by
        rw [Nat.Partition.largestPart_eq_rowLen_zero, rowLen_stripHook, Nat.zero_add, heqr]
      have := frob_eq_rowLen_zero_add_card_sub_one (by omega) p
      have := card_parts_pos_of_pos (by omega) p; have := rowLen_zero_pos (by omega) p; omega
    rw [← addOuterHook_stripHook hfpos p₁ hfrob₁, ← addOuterHook_stripHook hfpos p₂ hfrob₂]
    exact addOuterHook_eq_of_eq _ _ _ _ _ _ _ _
      (by rw [hc p₁ hfrob₁ h₁.2, hc p₂ hfrob₂ h₂.2, heq]) heq
  · intro π _; have := Nat.Partition.largestPart_le π; have := Nat.Partition.card_parts_le π
    set g := f - π.largestPart; have hg1 : 1 ≤ g := by omega
    have hgf : g ≤ f := Nat.sub_le _ _; have hle : π.largestPart ≤ f - g := by omega
    have hcard : π.parts.card + 1 ≤ g := by omega
    refine ⟨addOuterHook f k g hg1 hgf π hle hcard, ?_,
      stripHook_addOuterHook hfpos hg1 hgf π hle hcard⟩
    rw [Finset.mem_filter, mem_PFSet_of_pos (by omega)]
    refine ⟨⟨?_, frob_addOuterHook hg1 hgf π hle hcard⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have := Nat.Partition.largestPart_zero π; have hge : g = f := by omega
        have hle0 : π.largestPart ≤ f - f := by omega
        have hcard0 : π.parts.card + 1 ≤ f := by
          simp only [Nat.Partition.partition_zero_parts, Multiset.card_zero, zero_add]; exact hfpos
        rw [addOuterHook_eq_of_eq (j := 0) hg1 hgf hfpos le_rfl hle hcard hle0 hcard0 hge rfl]
        exact isNumSemigroupPartition_addOuterHook_self hfpos π hle0 hcard0
      · have := Nat.Partition.largestPart_pos hkpos π
        refine isNumSemigroupPartition_addOuterHook_of_lt hg1 (by omega) π hle hcard ?_
        have := YoungDiagram.rowLen_zero_add_colLen_zero_le (YoungDiagram.ofPartition π)
        rw [← Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.colLen_zero_ofPartition,
          YoungDiagram.card_ofPartition] at this; omega
    · have hgt : 1 < g := by omega
      rw [rowLen_addOuterHook_succ hg1 hgf π hle hcard 0,
        rowLen_addOuterHook_zero hg1 hgf π hle hcard]
      simp only [hgt, ↓reduceIte, ← Nat.Partition.largestPart_eq_rowLen_zero]; omega

private theorem pf_eq_add_partCount_aux {m k : ℕ} (hm : 4 * k + 1 ≤ m) :
    PF (m + 2) (m + 2 - k) = PF m (m - k) + partCount k := by
  classical
  have hm0 : 0 < m := by omega
  let A : Finset (m + 2).Partition := (PFSet (m + 2) (m + 2 - k)).filter fun p ↦
    (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0
  let B : Finset (m + 2).Partition := (PFSet (m + 2) (m + 2 - k)).filter fun p ↦
    (YoungDiagram.ofPartition p).rowLen 1 = (YoungDiagram.ofPartition p).rowLen 0
  have hsplit : PF (m + 2) (m + 2 - k) = A.card + B.card := by
    rw [PF_def, ← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      have := (YoungDiagram.ofPartition p).rowLen_anti 0 1 (Nat.zero_le 1)
      exact ⟨fun hp ↦ by rcases lt_or_eq_of_le this with h | h <;> [left; right] <;> exact ⟨hp, h⟩,
        fun h ↦ by rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp⟩
    · rw [Finset.disjoint_left]; intro p hpA hpB; rw [Finset.mem_filter] at hpA hpB; omega
  have hA : A.card = PF m (m - k) := by
    rw [PF_def]; symm; refine Finset.card_bij (fun q _ ↦ rowExtend hm0 q) ?_ ?_ ?_
    · intro q hq; rw [mem_PFSet_of_pos hm0] at hq
      rw [Finset.mem_filter, mem_PFSet_of_pos (by omega)]
      exact ⟨⟨isNumSemigroupPartition_rowExtend hm hq.1 hq.2,
        by rw [frob_rowExtend hm0 q, hq.2]; omega⟩, rowLen_one_lt_zero_rowExtend hm0 q⟩
    · intro q₁ _ q₂ _ heq
      have hcard_eq : q₁.parts.card = q₂.parts.card := by
        have hc := congrArg (fun p : (m + 2).Partition ↦ p.parts.card) heq
        rw [card_parts_rowExtend hm0 q₁, card_parts_rowExtend hm0 q₂] at hc; omega
      apply YoungDiagram.ofPartition_injective; apply YoungDiagram.rowLen_injective; ext i
      have hrow := congrArg (fun p : (m + 2).Partition ↦ (YoungDiagram.ofPartition p).rowLen i) heq
      rw [rowLen_rowExtend hm0 q₁ i, rowLen_rowExtend hm0 q₂ i, hcard_eq] at hrow
      split_ifs at hrow with hi0 hilt
      · subst hi0; simpa using hrow
      · exact hrow
      all_goals
        rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by
            rw [YoungDiagram.colLen_zero_ofPartition]; omega),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (by
            rw [YoungDiagram.colLen_zero_ofPartition]; omega)]
    · intro p hp; rw [Finset.mem_filter, mem_PFSet_of_pos (by omega)] at hp
      have h1 := one_mem_parts_of_isNumSemigroupPartition (by omega) hp.1.1
      refine ⟨rowShrink hm0 p h1 hp.2, ?_, rowExtend_rowShrink hm0 p h1 hp.2⟩
      rw [mem_PFSet_of_pos hm0]
      refine ⟨isNumSemigroupPartition_rowShrink hm hp.1.1 hp.1.2 hp.2, ?_⟩
      have := frob_rowExtend hm0 (rowShrink hm0 p h1 hp.2)
      rw [rowExtend_rowShrink hm0 p h1 hp.2] at this; have := hp.1.2; omega
  rw [hsplit, hA, card_B_eq_partCount (N := m + 2) (f := m + 2 - k) (k := k) (by omega) (by omega)]

/-- For `4 * k + 3 ≤ n`, `PF n (n - k) = PF (n - 2) (n - k - 2) + partCount k`. -/
theorem pf_eq_add_partCount {n k : ℕ} (hn : 4 * k + 3 ≤ n) :
    PF n (n - k) = PF (n - 2) (n - k - 2) + partCount k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simpa [show m + 2 - k - 2 = m - k from by omega] using
    pf_eq_add_partCount_aux (m := m) (k := k) (by omega)

/-- For `4 * k + 3 ≤ n`, `PF n (n - k) - PF (n - 2) (n - k - 2) = partCount k`. -/
theorem pf_recurrence {n k : ℕ} (hn : 4 * k + 3 ≤ n) :
    PF n (n - k) - PF (n - 2) (n - k - 2) = partCount k := by
  rw [pf_eq_add_partCount hn, Nat.add_sub_cancel_left]

end Papers.arxiv_2302_08391
