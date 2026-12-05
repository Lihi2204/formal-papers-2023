module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11249.SymmetricGroupCrop

/-!
# Hook-Shape Kostka Numbers and `Crop(μ, k)`

Formalization of Remark 3.6(ii) (`\label{remark.Crop_in_literature}`) of Bernat
Bassols-Cornudella and Francesco Viganò, *Binomial Cayley Graphs and Applications to Dynamics on
Finite Spaces* (`accepted_arxiv.tex`), identifying `Crop(μ, k)`
with the Kostka number `K_{μ, (m - k, 1, …, 1)}` (where `1` appears `k` times when `k < m`, and
`K_{μ, (1, …, 1)}` when `k = m`), over Mathlib, `TauCeti`, and
`Papers.«arxiv-2305.11249».SymmetricGroupCrop`.

## Main declarations

- Hook-shape partition `(m - k, 1^k)`: `hookShapePartition`, `hookShapePartition_def`,
  `hookShapePartition_parts_of_lt`, `hookShapePartition_self`, `sort_parts_hookShapePartition`,
  `rowLen_ofPartition_hookShapePartition_of_lt`, `rowLen_ofPartition_hookShapePartition_self`.
- Constructive tableau bijection: `skewSYTEquivSSYT`.
- Main theorem & witnesses: `crop_eq_kostkaNumber`,
  `kostkaNumber_partitionTwoTwoOne_hook_three`, `kostkaNumber_partitionTwoTwoOne_hook_two`.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 3.1 (`\label{remark.Crop_in_literature}`, lines 374–380):
    `hookShapePartition`, `skewSYTEquivSSYT`, `crop_eq_kostkaNumber`,
    `kostkaNumber_partitionTwoTwoOne_hook_three`, `kostkaNumber_partitionTwoTwoOne_hook_two`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_11249

/-! ### 1. The Hook-Shape Partition `(m - k, 1^k)` -/

section HookShapePartition

/-- The hook-shape partition `(m - k, 1, …, 1)` of `m` with `k` ones when `k < m`, and
`(1, …, 1) = TauCeti.Nat.Partition.ones m` when `k = m`. -/
def hookShapePartition (m k : ℕ) (hk : k ≤ m) : m.Partition :=
  if h : k < m then
    { parts := (m - k) ::ₘ Multiset.replicate k 1
      parts_pos {a} ha := by
        simp only [Multiset.mem_cons, Multiset.mem_replicate] at ha
        omega
      parts_sum := by
        simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega }
  else
    Equiv.cast (congrArg Nat.Partition (le_antisymm hk (not_lt.mp h)))
      (TauCeti.Nat.Partition.ones k)

theorem hookShapePartition_def (m k : ℕ) (hk : k ≤ m) :
    hookShapePartition m k hk =
      if h : k < m then
        { parts := (m - k) ::ₘ Multiset.replicate k 1
          parts_pos := fun ha ↦ by
            simp only [Multiset.mem_cons, Multiset.mem_replicate] at ha
            omega
          parts_sum := by
            simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
            omega }
      else
        Equiv.cast (congrArg Nat.Partition (le_antisymm hk (not_lt.mp h)))
          (TauCeti.Nat.Partition.ones k) := (rfl)

@[simp, grind =]
theorem hookShapePartition_parts_of_lt {m k : ℕ} (hk : k < m) :
    (hookShapePartition m k hk.le).parts = (m - k) ::ₘ Multiset.replicate k 1 := by
  rw [hookShapePartition_def, dite_eq_left hk]

@[simp, grind =]
theorem hookShapePartition_self (m : ℕ) (hk : m ≤ m := le_rfl) :
    hookShapePartition m m hk = TauCeti.Nat.Partition.ones m := by
  rw [hookShapePartition_def, dite_eq_right (lt_irrefl m)]
  rfl

private lemma sortedGE_replicate_one (k : ℕ) : (List.replicate k 1).SortedGE :=
  List.sortedGE_iff_pairwise.mpr (List.pairwise_replicate.mpr (Or.inr le_rfl))

private lemma sort_parts_ones (m : ℕ) :
    (TauCeti.Nat.Partition.ones m).parts.sort (· ≥ ·) = List.replicate m 1 := by
  have hperm : List.Perm ((TauCeti.Nat.Partition.ones m).parts.sort (· ≥ ·))
      (List.replicate m 1) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, TauCeti.Nat.Partition.ones_parts,
      Multiset.coe_replicate]
  exact hperm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE (sortedGE_replicate_one m)

/-- The decreasingly sorted parts of `hookShapePartition m k hk` for `k < m` are
`m - k` followed by `k` copies of `1`. -/
theorem sort_parts_hookShapePartition {m k : ℕ} (hk : k < m) :
    (hookShapePartition m k hk.le).parts.sort (· ≥ ·) = (m - k) :: List.replicate k 1 := by
  have hsorted : ((m - k) :: List.replicate k 1).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, List.sortedGE_iff_pairwise.mp (sortedGE_replicate_one k)⟩
    rw [(List.mem_replicate.mp hx).2]
    omega
  have hperm : List.Perm ((hookShapePartition m k hk.le).parts.sort (· ≥ ·))
      ((m - k) :: List.replicate k 1) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hookShapePartition_parts_of_lt hk,
      ← Multiset.coe_replicate]
    rfl
  exact hperm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE hsorted

/-- Row lengths of `YD(hookShapePartition m k hk)` when `k < m`: row `0` has length `m - k`,
rows `1, …, k` have length `1`, and higher rows are empty. -/
@[grind =]
theorem rowLen_ofPartition_hookShapePartition_of_lt {m k : ℕ} (hk : k < m) (i : ℕ) :
    (YoungDiagram.ofPartition (hookShapePartition m k hk.le)).rowLen i =
      if i = 0 then m - k else if i ≤ k then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_hookShapePartition hk]
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_succ]
    by_cases hj : j < k
    · have hjle : j + 1 ≤ k := hj
      rw [ite_eq_left hjle, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_replicate]
    · have hjgt : ¬ j + 1 ≤ k := fun h ↦ hj h
      rw [ite_eq_right hjgt, List.getD_eq_default _ _ (by simp; omega)]

/-- Row lengths of `YD(hookShapePartition m m hk)`: rows `0, …, m - 1` have length `1` and higher
rows are empty. -/
@[grind =]
theorem rowLen_ofPartition_hookShapePartition_self (m i : ℕ) (hk : m ≤ m := le_rfl) :
    (YoungDiagram.ofPartition (hookShapePartition m m hk)).rowLen i =
      if i < m then 1 else 0 := by
  rw [hookShapePartition_self, YoungDiagram.rowLen_ofPartition, sort_parts_ones]
  by_cases hi : i < m
  · rw [ite_eq_left hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
  · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega)]

end HookShapePartition

/-! ### 2. Constructive Bijection Between Skew SYT and Hook-Content SSYT -/

section SkewSYTEquivSSYT

private lemma ofPartition_indiscrete_zero :
    YoungDiagram.ofPartition (Nat.Partition.indiscrete 0) = ⊥ := by
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
  simp only [YoungDiagram.mem_cells, YoungDiagram.cells_bot, Finset.notMem_empty, iff_false]
  rw [mem_ofPartition_indiscrete_iff]
  omega

private def skewCongrLeft {I₁ I₂ D : YoungDiagram} (h : I₁ = I₂) :
    TauCeti.SkewStandardYoungTableau I₁ D ≃ TauCeti.SkewStandardYoungTableau I₂ D :=
  Equiv.cast (by subst h; rfl)

private noncomputable def stdToSSYTOfOnes {D : YoungDiagram} (S : TauCeti.StandardYoungTableau D) :
    {T : SemistandardYoungTableau D //
      ⇑(SemistandardYoungTableau.content T) = fun i ↦ if i < D.card then 1 else 0} := by
  classical
  let T : SemistandardYoungTableau D :=
    { entry i j := if h : (i, j) ∈ D then (S ⟨(i, j), h⟩).val else 0
      row_weak' {i j₁ j₂} hj hcell := by
        have h1 := D.up_left_mem le_rfl hj.le hcell
        rw [dite_eq_left h1, dite_eq_left hcell]
        exact (Fin.lt_def.mp (S.row_strict hj hcell)).le
      col_strict' {i₁ i₂ j} hi hcell := by
        have h1 := D.up_left_mem hi.le le_rfl hcell
        rw [dite_eq_left h1, dite_eq_left hcell]
        exact Fin.lt_def.mp (S.col_strict hi hcell)
      zeros' h := dite_eq_right h }
  refine ⟨T, funext fun t ↦ ?_⟩
  rw [SemistandardYoungTableau.content_apply]
  by_cases ht : t < D.card
  · rw [ite_eq_left ht, Finset.card_eq_one]
    refine ⟨(S.toTableau.symm ⟨t, ht⟩).1, Finset.ext fun c ↦ ?_⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, heq⟩
      have hT : (S ⟨c, hc⟩).val = t := by
        change (if h : c ∈ D then (S ⟨c, h⟩).val else 0) = t at heq
        rwa [dite_eq_left hc] at heq
      have hfin : S.toTableau ⟨c, hc⟩ = ⟨t, ht⟩ := Fin.ext hT
      exact congrArg Subtype.val (S.toTableau.injective
        (hfin.trans (S.toTableau.apply_symm_apply ⟨t, ht⟩).symm))
    · rintro rfl
      have hmem : ((S.toTableau.symm ⟨t, ht⟩).1.1, (S.toTableau.symm ⟨t, ht⟩).1.2) ∈ D :=
        (S.toTableau.symm ⟨t, ht⟩).2
      refine ⟨hmem, ?_⟩
      change (if h : ((S.toTableau.symm ⟨t, ht⟩).1.1, (S.toTableau.symm ⟨t, ht⟩).1.2) ∈ D
        then (S ⟨_, h⟩).val else 0) = t
      rw [dite_eq_left hmem]
      exact congrArg Fin.val (S.toTableau.apply_symm_apply ⟨t, ht⟩)
  · rw [ite_eq_right ht, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc heq
    have hc' : c ∈ D := (YoungDiagram.mem_cells _).mp hc
    have hT : (S ⟨c, hc'⟩).val = t := by
      change (if h : c ∈ D then (S ⟨c, h⟩).val else 0) = t at heq
      rwa [dite_eq_left hc'] at heq
    exact ht (hT ▸ (S ⟨c, hc'⟩).isLt)

private noncomputable def ssytOfOnesToStd {D : YoungDiagram} (T : SemistandardYoungTableau D)
    (hT : ⇑(SemistandardYoungTableau.content T) = fun i ↦ if i < D.card then 1 else 0) :
    TauCeti.StandardYoungTableau D := by
  classical
  have hlt : ∀ c : ↥D.cells, T c.1.1 c.1.2 < D.card := fun c ↦ by
    have hpos : 0 < T.content (T c.1.1 c.1.2) := by
      rw [SemistandardYoungTableau.content_apply]
      exact Finset.card_pos.mpr ⟨c.1, Finset.mem_filter.mpr ⟨c.2, rfl⟩⟩
    rw [congrFun hT (T c.1.1 c.1.2)] at hpos
    by_contra hge
    rw [ite_eq_right hge] at hpos
    exact Nat.lt_irrefl 0 hpos
  let f : ↥D.cells → Fin D.card := fun c ↦ ⟨T c.1.1 c.1.2, hlt c⟩
  have hsurj : Function.Surjective f := fun x ↦ by
    have hcard : (D.cells.filter fun c ↦ T c.1 c.2 = x.1).card = 1 := by
      rw [← SemistandardYoungTableau.content_apply, congrFun hT x.1, ite_eq_left x.2]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
    rw [Finset.mem_filter] at hc
    exact ⟨⟨c, hc.1⟩, Fin.ext hc.2⟩
  let e : ↥D.cells ≃ Fin D.card :=
    Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by simp⟩)
  exact
    { toTableau := e
      row_strict' {i j₁ j₂} hj hcell := by
        have h1 := D.up_left_mem le_rfl hj.le hcell
        have hle : T i j₁ ≤ T i j₂ := T.row_weak hj hcell
        have hne : e ⟨(i, j₁), h1⟩ ≠ e ⟨(i, j₂), hcell⟩ :=
          fun heq ↦ hj.ne (congrArg (fun x : ↥D.cells ↦ x.1.2) (e.injective heq))
        have hne_val : T i j₁ ≠ T i j₂ := fun heq ↦ hne (Fin.ext heq)
        exact Fin.mk_lt_mk.mpr (lt_of_le_of_ne hle hne_val)
      col_strict' {i₁ i₂ j} hi hcell := T.col_strict hi hcell }

private noncomputable def stdEquivSSYTOfOnes (D : YoungDiagram) :
    TauCeti.StandardYoungTableau D ≃
      {T : SemistandardYoungTableau D //
        ⇑(SemistandardYoungTableau.content T) = fun i ↦ if i < D.card then 1 else 0} where
  toFun := stdToSSYTOfOnes
  invFun T := ssytOfOnesToStd T.1 T.2
  left_inv S := by
    apply TauCeti.StandardYoungTableau.ext
    intro ⟨⟨i, j⟩, hij⟩
    apply Fin.ext
    have hij' : (i, j) ∈ D := hij
    change (if h : (i, j) ∈ D then (S ⟨(i, j), h⟩).val else 0) = (S ⟨(i, j), hij'⟩).val
    rw [dite_eq_left hij']
  right_inv T := by
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    by_cases hij : (i, j) ∈ D
    · change (if h : (i, j) ∈ D then T.1 i j else 0) = T.1 i j
      rw [dite_eq_left hij]
    · change (if h : (i, j) ∈ D then _ else 0) = T.1 i j
      rw [dite_eq_right hij, T.1.zeros hij]

private lemma ssyt_hook_spec {m k : ℕ} {μ : m.Partition} (hk : k < m)
    {S : SemistandardYoungTableau (YoungDiagram.ofPartition μ)}
    (hS : ⇑(SemistandardYoungTableau.content S) =
      (YoungDiagram.ofPartition (hookShapePartition m k hk.le)).rowLen) :
    YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k)) ≤ YoungDiagram.ofPartition μ ∧
      (∀ {i j : ℕ}, (i, j) ∈ YoungDiagram.ofPartition μ →
        (S i j = 0 ↔ (i, j) ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k)))) ∧
      ∀ {i j : ℕ}, (i, j) ∈ YoungDiagram.ofPartition μ → S i j ≤ k := by
  let D := YoungDiagram.ofPartition μ
  let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k))
  let A := D.cells.filter fun c ↦ S c.1 c.2 = 0
  have hS0 : S.content 0 = m - k := by
    rw [congrFun hS 0, rowLen_ofPartition_hookShapePartition_of_lt hk 0, ite_eq_left rfl]
  have hA_card : A.card = m - k := by
    change (D.cells.filter fun c ↦ S c.1 c.2 = 0).card = m - k
    rw [← SemistandardYoungTableau.content_apply S 0, hS0]
  have hA_row0 : ∀ c ∈ A, c.1 = 0 := fun c hc ↦ by
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    exact Nat.eq_zero_of_le_zero (hc.2 ▸ SemistandardYoungTableau.le_entry S hc.1)
  have hA_sub_row0 : A ⊆ D.row 0 := fun c hc ↦ by
    have hc0 := hA_row0 c hc
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    exact YoungDiagram.mem_row_iff.mpr ⟨hc.1, hc0⟩
  have hle : I ≤ D := by
    rw [ofPartition_indiscrete_le_iff, YoungDiagram.rowLen_eq_card]
    exact hA_card ▸ Finset.card_le_card hA_sub_row0
  have hI_zero : ∀ {i j : ℕ}, (i, j) ∈ I → S i j = 0 := fun {i j} hij ↦ by
    obtain ⟨rfl, hj⟩ := mem_ofPartition_indiscrete_iff.mp hij
    by_contra hne
    have hsub : A ⊆ (Finset.range j).image fun j' ↦ (0, j') := fun d hd ↦ by
      have hd0 := hA_row0 d hd
      rw [Finset.mem_filter, YoungDiagram.mem_cells] at hd
      have hd_lt : d.2 < j := by
        by_contra hge
        have hle_val : S 0 j ≤ S 0 d.2 := S.row_weak_of_le (not_lt.mp hge)
          (hd0 ▸ (YoungDiagram.mem_cells _).mp hd.1)
        have hd_val : S 0 d.2 = 0 := hd0 ▸ hd.2
        rw [hd_val] at hle_val
        exact hne (Nat.eq_zero_of_le_zero hle_val)
      exact Finset.mem_image.mpr ⟨d.2, Finset.mem_range.mpr hd_lt, Prod.ext hd0.symm rfl⟩
    have hle_j : m - k ≤ j :=
      hA_card ▸ (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
    omega
  have hI_sub_A : I.cells ⊆ A := fun c hc ↦
    Finset.mem_filter.mpr ⟨hle ((YoungDiagram.mem_cells _).mp hc), hI_zero hc⟩
  have hI_eq_A : I.cells = A := by
    refine Finset.eq_of_subset_of_card_le hI_sub_A ?_
    change A.card ≤ I.card
    rw [hA_card, YoungDiagram.card_ofPartition]
  refine ⟨hle, fun {i j} hij ↦ ?_, fun {i j} hij ↦ ?_⟩
  · have hmem : (i, j) ∈ A ↔ (i, j) ∈ I := by rw [← hI_eq_A, YoungDiagram.mem_cells]
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hmem
    exact ⟨fun h0 ↦ hmem.mp ⟨hij, h0⟩, fun hI ↦ (hmem.mpr hI).2⟩
  · have hpos : 0 < S.content (S i j) := by
      rw [SemistandardYoungTableau.content_apply]
      exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hij, rfl⟩⟩
    rw [congrFun hS (S i j), rowLen_ofPartition_hookShapePartition_of_lt hk (S i j)] at hpos
    by_contra hgt
    have hnot : ¬ S i j ≤ k := hgt
    have hne0 : S i j ≠ 0 := by omega
    rw [ite_eq_right hne0, ite_eq_right hnot] at hpos
    exact Nat.lt_irrefl 0 hpos

private noncomputable def skewToSSYTOfHook {m k : ℕ} {μ : m.Partition} (hk : k < m)
    (hle : YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k)) ≤
      YoungDiagram.ofPartition μ)
    (T : TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k)))
      (YoungDiagram.ofPartition μ)) :
    {S : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
      ⇑(SemistandardYoungTableau.content S) =
        (YoungDiagram.ofPartition (hookShapePartition m k hk.le)).rowLen} := by
  classical
  let D := YoungDiagram.ofPartition μ
  let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k))
  have hcard : D.card - I.card = k := by
    dsimp only [D, I]
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
    omega
  let S : SemistandardYoungTableau D :=
    { entry i j := if h : (i, j) ∈ D.cells \ I.cells then (T ⟨(i, j), h⟩).val + 1 else 0
      row_weak' {i j₁ j₂} hj hcell := by
        have h1 := D.up_left_mem le_rfl hj.le hcell
        by_cases h2 : (i, j₂) ∈ D.cells \ I.cells
        · rw [dite_eq_left h2]
          by_cases h1' : (i, j₁) ∈ D.cells \ I.cells
          · rw [dite_eq_left h1']
            exact Nat.add_le_add_right
              (Fin.lt_def.mp (T.row_strict ⟨(i, j₁), h1'⟩ ⟨(i, j₂), h2⟩ rfl hj)).le 1
          · rw [dite_eq_right h1']
            exact Nat.zero_le _
        · have h2I : (i, j₂) ∈ I := by
            by_contra hnot
            exact h2 (Finset.mem_sdiff.mpr ⟨hcell, hnot⟩)
          have h1I : (i, j₁) ∈ I := I.up_left_mem le_rfl hj.le h2I
          have h1' : (i, j₁) ∉ D.cells \ I.cells := fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 h1I
          rw [dite_eq_right h1', dite_eq_right h2]
      col_strict' {i₁ i₂ j} hi hcell := by
        have h1 := D.up_left_mem hi.le le_rfl hcell
        have h2I : (i₂, j) ∉ I := fun hm ↦ by
          have := (mem_ofPartition_indiscrete_iff.mp hm).1
          omega
        have h2 : (i₂, j) ∈ D.cells \ I.cells := Finset.mem_sdiff.mpr ⟨hcell, h2I⟩
        rw [dite_eq_left h2]
        by_cases h1' : (i₁, j) ∈ D.cells \ I.cells
        · rw [dite_eq_left h1']
          exact Nat.add_lt_add_right
            (Fin.lt_def.mp (T.col_strict ⟨(i₁, j), h1'⟩ ⟨(i₂, j), h2⟩ rfl hi)) 1
        · rw [dite_eq_right h1']
          exact Nat.zero_lt_succ _
      zeros' h := dite_eq_right fun hm ↦ h (Finset.mem_sdiff.mp hm).1 }
  refine ⟨S, funext fun t ↦ ?_⟩
  rw [SemistandardYoungTableau.content_apply, rowLen_ofPartition_hookShapePartition_of_lt hk t]
  by_cases ht0 : t = 0
  · subst ht0
    rw [ite_eq_left rfl]
    have hfilt : (D.cells.filter fun c ↦ S c.1 c.2 = 0) = I.cells := by
      ext c
      simp only [Finset.mem_filter, YoungDiagram.mem_cells]
      constructor
      · rintro ⟨hcD, hc0⟩
        by_contra hcI
        have hmem : c ∈ D.cells \ I.cells := Finset.mem_sdiff.mpr ⟨hcD, hcI⟩
        change (if h : c ∈ D.cells \ I.cells then (T ⟨c, h⟩).val + 1 else 0) = 0 at hc0
        rw [dite_eq_left hmem] at hc0
        omega
      · intro hcI
        refine ⟨hle hcI, ?_⟩
        have hnot : c ∉ D.cells \ I.cells := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hcI
        change (if h : c ∈ D.cells \ I.cells then (T ⟨c, h⟩).val + 1 else 0) = 0
        rw [dite_eq_right hnot]
    rw [hfilt]
    exact YoungDiagram.card_ofPartition _
  · rw [ite_eq_right ht0]
    by_cases htk : t ≤ k
    · rw [ite_eq_left htk, Finset.card_eq_one]
      have ht_lt : t - 1 < D.card - I.card := by rw [hcard]; omega
      refine ⟨(T.labeling.symm ⟨t - 1, ht_lt⟩).1, Finset.ext fun c ↦ ?_⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_singleton]
      constructor
      · rintro ⟨hcD, hct⟩
        have hmem : c ∈ D.cells \ I.cells := Finset.mem_sdiff.mpr ⟨hcD, fun hcI ↦ by
          have hnot : c ∉ D.cells \ I.cells := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hcI
          change (if h : c ∈ D.cells \ I.cells then (T ⟨c, h⟩).val + 1 else 0) = t at hct
          rw [dite_eq_right hnot] at hct
          exact ht0 hct.symm⟩
        change (if h : c ∈ D.cells \ I.cells then (T ⟨c, h⟩).val + 1 else 0) = t at hct
        rw [dite_eq_left hmem] at hct
        have hfin : T.labeling ⟨c, hmem⟩ = ⟨t - 1, ht_lt⟩ := Fin.ext (by
          change (T ⟨c, hmem⟩).val = t - 1
          omega)
        exact congrArg Subtype.val (T.labeling.injective
          (hfin.trans (T.labeling.apply_symm_apply ⟨t - 1, ht_lt⟩).symm))
      · rintro rfl
        have hmem := (T.labeling.symm ⟨t - 1, ht_lt⟩).2
        refine ⟨(Finset.mem_sdiff.mp hmem).1, ?_⟩
        change (if h : _ ∈ D.cells \ I.cells then (T ⟨_, h⟩).val + 1 else 0) = t
        rw [dite_eq_left hmem]
        have heq := congrArg Fin.val (T.labeling.apply_symm_apply ⟨t - 1, ht_lt⟩)
        change (T (T.labeling.symm ⟨t - 1, ht_lt⟩)).val = t - 1 at heq
        have hsub : (⟨(T.labeling.symm ⟨t - 1, ht_lt⟩).1, hmem⟩ :
            ↥(D.cells \ I.cells)) = T.labeling.symm ⟨t - 1, ht_lt⟩ := Subtype.ext rfl
        rw [hsub, heq]
        omega
    · rw [ite_eq_right htk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ hct
      by_cases hmem : c ∈ D.cells \ I.cells
      · change (if h : c ∈ D.cells \ I.cells then (T ⟨c, h⟩).val + 1 else 0) = t at hct
        rw [dite_eq_left hmem] at hct
        have hlt := lt_of_lt_of_eq (T ⟨c, hmem⟩).isLt hcard
        omega
      · change (if h : c ∈ D.cells \ I.cells then (T ⟨c, h⟩).val + 1 else 0) = t at hct
        rw [dite_eq_right hmem] at hct
        exact ht0 hct.symm

private noncomputable def ssytOfHookToSkew {m k : ℕ} {μ : m.Partition} (hk : k < m)
    (S : SemistandardYoungTableau (YoungDiagram.ofPartition μ))
    (hS : ⇑(SemistandardYoungTableau.content S) =
      (YoungDiagram.ofPartition (hookShapePartition m k hk.le)).rowLen) :
    TauCeti.SkewStandardYoungTableau
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k)))
      (YoungDiagram.ofPartition μ) := by
  classical
  let D := YoungDiagram.ofPartition μ
  let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k))
  obtain ⟨hle, hzero, hle_k⟩ := ssyt_hook_spec hk hS
  have hcard : D.card - I.card = k := by
    dsimp only [D, I]
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
    omega
  have hpos : ∀ c : ↥(D.cells \ I.cells), 1 ≤ S c.1.1 c.1.2 := fun c ↦ by
    have hc := Finset.mem_sdiff.mp c.2
    exact Nat.pos_of_ne_zero (fun h0 ↦ hc.2 ((hzero hc.1).mp h0))
  let f : ↥(D.cells \ I.cells) → Fin (D.card - I.card) := fun c ↦
    ⟨S c.1.1 c.1.2 - 1, by
      have h1 : 1 ≤ S c.1.1 c.1.2 := hpos c
      have h2 : S c.1.1 c.1.2 ≤ k := hle_k (Finset.mem_sdiff.mp c.2).1
      exact lt_of_lt_of_eq (by omega) hcard.symm⟩
  have hsurj : Function.Surjective f := fun x ↦ by
    have hxlt : x.1 < k := lt_of_lt_of_eq x.isLt hcard
    have hxk : x.1 + 1 ≤ k := hxlt
    have hcard_x : (D.cells.filter fun c ↦ S c.1 c.2 = x.1 + 1).card = 1 := by
      rw [← SemistandardYoungTableau.content_apply, congrFun hS (x.1 + 1),
        rowLen_ofPartition_hookShapePartition_of_lt hk (x.1 + 1),
        ite_eq_right (Nat.succ_ne_zero _), ite_eq_left hxk]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (hcard_x ▸ Nat.one_pos)
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    have hcI : c ∉ I := fun hm ↦ by
      have h0 := (hzero hc.1).mpr hm
      omega
    exact ⟨⟨c, Finset.mem_sdiff.mpr ⟨hc.1, hcI⟩⟩, Fin.ext (by dsimp [f]; omega)⟩
  have hcard_eq : Fintype.card ↥(D.cells \ I.cells) = Fintype.card (Fin (D.card - I.card)) := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle),
      Fintype.card_fin]
  let e : ↥(D.cells \ I.cells) ≃ Fin (D.card - I.card) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩)
  exact
    { le := hle
      labeling := e
      row_strict' := fun ⟨⟨i₁, j₁⟩, ha⟩ ⟨⟨i₂, j₂⟩, hb⟩ hi hj ↦ by
        dsimp at hi hj
        subst i₂
        have hle_val := S.row_weak_of_le hj.le (Finset.mem_sdiff.mp hb).1
        have hne : e ⟨(i₁, j₁), ha⟩ ≠ e ⟨(i₁, j₂), hb⟩ := fun heq ↦ by
          have hab := congrArg (fun x : ↥(D.cells \ I.cells) ↦ x.1.2) (e.injective heq)
          exact hj.ne hab
        have h1 := hpos ⟨(i₁, j₁), ha⟩
        have h2 := hpos ⟨(i₁, j₂), hb⟩
        have he1 : (e ⟨(i₁, j₁), ha⟩).val = S i₁ j₁ - 1 := rfl
        have he2 : (e ⟨(i₁, j₂), hb⟩).val = S i₁ j₂ - 1 := rfl
        have hne_val : (e ⟨(i₁, j₁), ha⟩).val ≠ (e ⟨(i₁, j₂), hb⟩).val :=
          fun h ↦ hne (Fin.ext h)
        exact Fin.lt_def.mpr (by omega)
      col_strict' := fun ⟨⟨i₁, j₁⟩, ha⟩ ⟨⟨i₂, j₂⟩, hb⟩ hj hi ↦ by
        dsimp at hi hj
        subst j₂
        have hlt_val : S i₁ j₁ < S i₂ j₁ := S.col_strict hi (Finset.mem_sdiff.mp hb).1
        have h1 : 1 ≤ S i₁ j₁ := hpos ⟨(i₁, j₁), ha⟩
        have he1 : (e ⟨(i₁, j₁), ha⟩).val = S i₁ j₁ - 1 := rfl
        have he2 : (e ⟨(i₂, j₁), hb⟩).val = S i₂ j₁ - 1 := rfl
        exact Fin.lt_def.mpr (by rw [he1, he2]; omega) }

/-- Constructive equivalence between standard skew Young tableaux of shape `μ / (m - k)` and
semistandard Young tableaux of shape `μ` and hook content `(m - k, 1^k)`. -/
@[no_expose] noncomputable def skewSYTEquivSSYT {m k : ℕ} (μ : m.Partition) (hk : k ≤ m) :
    TauCeti.SkewStandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k)))
        (YoungDiagram.ofPartition μ) ≃
      {T : SemistandardYoungTableau (YoungDiagram.ofPartition μ) //
        ⇑(SemistandardYoungTableau.content T) =
          (YoungDiagram.ofPartition (hookShapePartition m k hk)).rowLen} := by
  classical
  by_cases hlt : k < m
  · let D := YoungDiagram.ofPartition μ
    let I := YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k))
    by_cases hle : I ≤ D
    · refine
        { toFun := skewToSSYTOfHook hlt hle
          invFun S := ssytOfHookToSkew hlt S.1 S.2
          left_inv T := by
            apply TauCeti.SkewStandardYoungTableau.ext
            intro c
            apply Fin.ext
            change (if h : c.1 ∈ D.cells \ I.cells then (T ⟨c.1, h⟩).val + 1 else 0) - 1 =
              (T c).val
            rw [dite_eq_left c.2]
            exact Nat.add_sub_cancel (T c).val 1
          right_inv S := by
            apply Subtype.ext
            apply SemistandardYoungTableau.ext
            intro i j
            obtain ⟨_, hzero, _⟩ := ssyt_hook_spec hlt S.2
            change (if h : (i, j) ∈ D.cells \ I.cells then S.1 i j - 1 + 1 else 0) = S.1 i j
            by_cases hmem : (i, j) ∈ D.cells \ I.cells
            · rw [dite_eq_left hmem]
              have hc := Finset.mem_sdiff.mp hmem
              have hpos : 1 ≤ S.1 i j :=
                Nat.pos_of_ne_zero fun h0 ↦ hc.2 ((hzero hc.1).mp h0)
              exact Nat.sub_add_cancel hpos
            · rw [dite_eq_right hmem]
              by_cases hcD : (i, j) ∈ D
              · have hcI : (i, j) ∈ I := by
                  by_contra hnot
                  exact hmem (Finset.mem_sdiff.mpr ⟨hcD, hnot⟩)
                exact ((hzero hcD).mpr hcI).symm
              · exact (S.1.zeros hcD).symm }
    · have : IsEmpty (TauCeti.SkewStandardYoungTableau I D) := ⟨fun T ↦ hle T.le⟩
      have : IsEmpty {S : SemistandardYoungTableau D //
          ⇑(SemistandardYoungTableau.content S) =
            (YoungDiagram.ofPartition (hookShapePartition m k hk)).rowLen} :=
        ⟨fun S ↦ hle (ssyt_hook_spec hlt S.2).1⟩
      exact Equiv.equivOfIsEmpty _ _
  · have hkm : k = m := le_antisymm hk (not_lt.mp hlt)
    have hIbot : YoungDiagram.ofPartition (Nat.Partition.indiscrete (m - k)) = ⊥ := by
      rw [Nat.sub_eq_zero_of_le (le_of_eq hkm.symm), ofPartition_indiscrete_zero]
    have hrow : (fun i ↦ if i < (YoungDiagram.ofPartition μ).card then 1 else 0) =
        (YoungDiagram.ofPartition (hookShapePartition m k hk)).rowLen := by
      funext i
      subst hkm
      rw [YoungDiagram.card_ofPartition μ, rowLen_ofPartition_hookShapePartition_self k i hk]
    exact (skewCongrLeft hIbot).trans
      ((TauCeti.SkewStandardYoungTableau.botEquiv _).trans
        ((stdEquivSSYTOfOnes _).trans
          (Equiv.subtypeEquivRight fun _ ↦ by rw [hrow])))

end SkewSYTEquivSSYT

/-! ### 3. Main Theorem and Concrete Witnesses -/

/-- For `k ≤ m`, `Crop(μ, k)` equals the Kostka number `K_{μ, (m - k, 1^k)}`. -/
theorem crop_eq_kostkaNumber {m k : ℕ} (μ : m.Partition) (hk : k ≤ m) :
    crop μ k = TauCeti.kostkaNumber μ (hookShapePartition m k hk) := by
  rw [crop_eq_card_skewStandardYoungTableau μ hk, ← Nat.card_eq_fintype_card,
    TauCeti.kostkaNumber_def, TauCeti.diagramKostkaNumber_def]
  exact Nat.card_congr (skewSYTEquivSSYT μ hk)

/-- For `μ = (2, 2, 1)`, `K_{μ, (2, 1, 1, 1)} = 2`. -/
theorem kostkaNumber_partitionTwoTwoOne_hook_three :
    TauCeti.kostkaNumber partitionTwoTwoOne (hookShapePartition 5 3 (by decide)) = 2 := by
  rw [← crop_eq_kostkaNumber, crop_partitionTwoTwoOne_three]

/-- For `μ = (2, 2, 1)`, `K_{μ, (3, 1, 1)} = 0`. -/
theorem kostkaNumber_partitionTwoTwoOne_hook_two :
    TauCeti.kostkaNumber partitionTwoTwoOne (hookShapePartition 5 2 (by decide)) = 0 := by
  rw [← crop_eq_kostkaNumber, crop_partitionTwoTwoOne_eq_zero (by decide)]

end Papers.arxiv_2305_11249
