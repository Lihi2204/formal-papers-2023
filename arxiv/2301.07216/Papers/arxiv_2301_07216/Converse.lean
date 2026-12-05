module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agastya Goel, Simon Rubinstein-Salzedo,
   "RSK-complete Cycle Decompositions", arXiv:2301.07216, https://arxiv.org/abs/2301.07216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07216.AlmostCyclic

/-!
# Converse Classification of RSK-Complete Cycle Decompositions (Section 5)

This module formalizes Section 5 (`sec:converse`) and Remark 4.3 of Agastya Goel and Simon
Rubinstein-Salzedo, *RSK-complete Cycle Decompositions* (`arXiv:2301.07216`):

1. **Entry removal and shift `R(σ, f)` (Definition 5.2)**: `removeAndShift`, together with
   fixed-point deletion on `Equiv.Perm (Fin (m + 1))`
   (`oneLineWord_predAbove_succAbove_eq_removeAndShift`).
2. **Shape `(n - 1, 1)` cycle classification (Lemma 5.3
   `Cycle Decomposition Shape Classification`)**:
   `cyclePartition_eq_hook_of_rskShape_eq_twoRow_one`, showing that every permutation in
   `Equiv.Perm (Fin n)` (`2 ≤ n`) with RSK shape `(n - 1, 1)` has cycle decomposition
   `(k, 1^{n-k})` for some `2 ≤ k ≤ n`.
3. **Fixed-point order separation (Lemma 5.4 `Fixed Point Breaking`)**:
   `apply_lt_of_apply_eq_self_of_colLen_eq_two` and `gt_apply_of_apply_eq_self_of_colLen_eq_two`,
   showing that if `Γ(P(σ))` has two rows and `σ(i) = i`, then `σ(j) < i` for all `j < i` and
   `i < σ(j)` for all `j > i`.
4. **Fixed-point row-length gap bound (Lemma 5.5 `Difference in Row Lengths Fixed Points`)**:
   `rowLen_one_add_fixedCount_le_rowLen_zero`, proving `Γ(P(σ))_1 ≥ Γ(P(σ))_2 + r` whenever
   `Γ(P(σ))` has two rows and `σ` has `r` fixed points, as well as Remark 4.3
   (`not_exists_rskShape_half_twoRow_of_one_mem_cyclePartition`).
5. **Complete classification of RSK-complete cycle decompositions (Theorem 5.1 `Converse`)**:
   `isRSKCompleteCycleType_iff_of_even` (with the `n ≠ 2` boundary condition and the `n = 2`
   counterexample `isRSKCompleteCycleType_ones_two`), `isRSKCompleteCycleType_iff_of_odd`, and
   `isRSKCompleteCycleType_iff_of_ne_two`.

## Main declarations

* `Papers.arxiv_2301_07216.removeAndShift`,
  `Papers.arxiv_2301_07216.oneLineWord_predAbove_succAbove_eq_removeAndShift`.
* `Papers.arxiv_2301_07216.cyclePartition_eq_hook_of_rskShape_eq_twoRow_one`.
* `Papers.arxiv_2301_07216.apply_lt_of_apply_eq_self_of_colLen_eq_two`,
  `Papers.arxiv_2301_07216.gt_apply_of_apply_eq_self_of_colLen_eq_two`.
* `Papers.arxiv_2301_07216.rowLen_one_add_fixedCount_le_rowLen_zero`,
  `Papers.arxiv_2301_07216.not_exists_rskShape_half_twoRow_of_one_mem_cyclePartition`.
* `Papers.arxiv_2301_07216.isRSKCompleteCycleType_ones_two`,
  `Papers.arxiv_2301_07216.isRSKCompleteCycleType_iff_of_even`,
  `Papers.arxiv_2301_07216.isRSKCompleteCycleType_iff_of_odd`,
  `Papers.arxiv_2301_07216.isRSKCompleteCycleType_iff_of_ne_two`.

## Source correspondence

Source file: `main.tex`
(`arXiv:2301.07216`, `sec:converse`, `sec:almost`)

* Definition 5.2 (`R(σ, f)`): `removeAndShift`,
  `oneLineWord_predAbove_succAbove_eq_removeAndShift`.
* Lemma 5.3 (`Cycle Decomposition Shape Classification`):
  `cyclePartition_eq_hook_of_rskShape_eq_twoRow_one`.
* Lemma 5.4 (`Fixed Point Breaking`): `apply_lt_of_apply_eq_self_of_colLen_eq_two`,
  `gt_apply_of_apply_eq_self_of_colLen_eq_two`.
* Lemma 5.5 (`Difference in Row Lengths Fixed Points`) and Remark 4.3:
  `rowLen_one_add_fixedCount_le_rowLen_zero`,
  `not_exists_rskShape_half_twoRow_of_one_mem_cyclePartition`.
* Theorem 5.1 (`Converse`): `isRSKCompleteCycleType_ones_two`,
  `isRSKCompleteCycleType_iff_of_even`, `isRSKCompleteCycleType_iff_of_odd`,
  `isRSKCompleteCycleType_iff_of_ne_two`.

## Formalization Notes

In `arXiv:2301.07216`, Section 5 (`sec:converse`), Theorem 5.1 states without restriction on `n`
that for even `n`, `(n)` is the only RSK-complete cycle decomposition. At `n = 2`, the only
partitions of `2` are `(2)` and `(1, 1)`, both excluded as trivial by Definition 2.6, so `(1, 1)`
is vacuously RSK-complete (`isRSKCompleteCycleType_ones_two`), consistent with Section 4 which
restricts to even `n > 2`. Requiring `n ≠ 2` makes the even-`n` characterization exact
(`isRSKCompleteCycleType_iff_of_even`).
-/

public section

open scoped List Finset

namespace Papers.arxiv_2301_07216

open List Equiv.Perm YoungDiagram TauCeti

/-! ### Entry removal and shift `R(σ, f)` -/

/-- The entry-removal-and-shift operation `R(w, f)` on a sequence `w` not containing `f`: entries
`< f` are unchanged and entries `> f` are decremented by `1`. -/
def removeAndShift (w : List ℕ) (f : ℕ) : List ℕ :=
  w.map fun x ↦ if x < f then x else x - 1

/-- Explicit `List.map` formula for `removeAndShift`. -/
theorem removeAndShift_def (w : List ℕ) (f : ℕ) :
    removeAndShift w f = w.map fun x ↦ if x < f then x else x - 1 := by rfl

@[simp, grind =] theorem length_removeAndShift (w : List ℕ) (f : ℕ) :
    (removeAndShift w f).length = w.length := by simp [removeAndShift]

@[simp, grind =] theorem getElem_removeAndShift (w : List ℕ) (f i : ℕ)
    (hi : i < (removeAndShift w f).length) :
    (removeAndShift w f)[i] =
      if w[i]'(by simpa using hi) < f then w[i]'(by simpa using hi)
      else w[i]'(by simpa using hi) - 1 := by
  simp [removeAndShift]

/-- Deleting a fixed point `i` from `σ : Equiv.Perm (Fin (m + 1))` via `i.predAbove` /
`i.succAbove` produces a permutation `σ' : Equiv.Perm (Fin m)` whose one-line word is obtained by
deleting position `i` from `oneLineWord σ` and applying `removeAndShift · (i.val + 1)`. -/
theorem oneLineWord_predAbove_succAbove_eq_removeAndShift {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 1))} {σ' : Equiv.Perm (Fin m)} {i : Fin (m + 1)}
    (hcomm : ∀ x : Fin m, i.succAbove (σ' x) = σ (i.succAbove x)) :
    oneLineWord σ' =
      removeAndShift ((oneLineWord σ).take i.val ++ (oneLineWord σ).drop (i.val + 1))
        (i.val + 1) := by
  have hlen : ((oneLineWord σ).take i.val ++ (oneLineWord σ).drop (i.val + 1)).length = m := by
    simp only [List.length_append, List.length_take, List.length_drop, length_oneLineWord]
    omega
  refine List.ext_getElem (by rw [length_oneLineWord, length_removeAndShift, hlen])
    fun k hk₁ _ ↦ ?_
  rw [length_oneLineWord] at hk₁
  rw [getElem_oneLineWord, getElem_removeAndShift]
  have hget : ((oneLineWord σ).take i.val ++ (oneLineWord σ).drop (i.val + 1))[k]'(by
      rw [hlen]; exact hk₁) = (σ (i.succAbove ⟨k, hk₁⟩)).val + 1 := by
    by_cases hki : k < i.val
    · rw [List.getElem_append_left (by simp only [List.length_take, length_oneLineWord]; omega),
        List.getElem_take, getElem_oneLineWord]
      have hsucc : i.succAbove ⟨k, hk₁⟩ = ⟨k, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt i ⟨k, hk₁⟩ (Fin.lt_def.mpr hki)
      rw [hsucc]
    · rw [List.getElem_append_right (by simp only [List.length_take, length_oneLineWord]; omega),
        List.getElem_drop, getElem_oneLineWord]
      have hlen_t : ((oneLineWord σ).take i.val).length = i.val := by
        rw [List.length_take_of_le (by rw [length_oneLineWord]; omega)]
      have hsucc : i.succAbove ⟨k, hk₁⟩ = ⟨k + 1, by omega⟩ := by
        apply Fin.ext
        simp [Fin.succAbove_of_le_castSucc i ⟨k, hk₁⟩ (by simp [Fin.le_def]; omega)]
      rw [hsucc]
      congr 3; apply Fin.ext; simp only [hlen_t]; omega
  rw [hget, ← hcomm ⟨k, hk₁⟩]
  by_cases hlt : (σ' ⟨k, hk₁⟩).val < i.val
  · have hsucc : i.succAbove (σ' ⟨k, hk₁⟩) = ⟨(σ' ⟨k, hk₁⟩).val, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt i (σ' ⟨k, hk₁⟩) (by rw [Fin.lt_def]; exact hlt)
    rw [hsucc]; dsimp only; rw [ite_eq_left (by omega)]
  · have hsucc : i.succAbove (σ' ⟨k, hk₁⟩) = ⟨(σ' ⟨k, hk₁⟩).val + 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.succAbove_of_le_castSucc i (σ' ⟨k, hk₁⟩) (by simp [Fin.le_def]; omega)]
    rw [hsucc]; dsimp only; rw [ite_eq_right (by omega)]; omega

/-! ### Cycle decomposition of permutations with RSK shape `(n - 1, 1)` -/

private theorem card_filter_lt_ne_eq {n : ℕ} (p x : Fin n) (hxp : x ≠ p) :
    ((Finset.univ.filter fun y : Fin n ↦ y ≠ p).filter (· < x)).card =
      if x < p then x.val else x.val - 1 := by
  have h1 : ((Finset.univ.filter fun y : Fin n ↦ y ≠ p).filter (· < x)) =
      (Finset.univ.filter (· < x)).erase p := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [h1]
  have hcard_lt : (Finset.univ.filter (· < x)).card = x.val := by
    rw [← Finset.card_fin x.val]
    symm
    refine Finset.card_nbij (fun k : Fin x.val ↦ (⟨k.val, k.isLt.trans x.isLt⟩ : Fin n)) ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact k.isLt
    · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨⟨y.val, hy⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  by_cases hpx : p < x
  · have hmem : p ∈ Finset.univ.filter (· < x) := by simp [hpx]
    rw [Finset.card_erase_of_mem hmem, hcard_lt, ite_eq_right (not_lt.mpr hpx.le)]
  · have hnmem : p ∉ Finset.univ.filter (· < x) := by simp [hpx]
    rw [Finset.erase_eq_of_notMem hnmem, hcard_lt,
      ite_eq_left (lt_of_le_of_ne (not_lt.mp hpx) hxp)]

private theorem strictMonoOn_ne_apply_eq {n : ℕ} {σ : Equiv.Perm (Fin n)} {p : Fin n}
    (hmono : ∀ a b : Fin n, a ≠ p → b ≠ p → a < b → σ a < σ b) (x : Fin n) (hxp : x ≠ p) :
    (if (σ x).val < (σ p).val then (σ x).val else (σ x).val - 1) =
      if x.val < p.val then x.val else x.val - 1 := by
  let S := Finset.univ.filter fun a : Fin n ↦ a ≠ p
  let T := Finset.univ.filter fun b : Fin n ↦ b ≠ σ p
  have hsub : (S.filter (· < x)).image σ = T.filter (· < σ x) := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, S, T, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨hap, hax⟩, rfl⟩
      exact ⟨fun h ↦ hap (σ.injective h), hmono a x hap hxp hax⟩
    · rintro ⟨hy, hyx⟩
      refine ⟨σ.symm y, ⟨fun h ↦ hy (by rw [← h, σ.apply_symm_apply]), ?_⟩, σ.apply_symm_apply y⟩
      by_contra hnot; push Not at hnot
      rcases eq_or_lt_of_le hnot with heq | hlt
      · subst heq
        rw [σ.apply_symm_apply] at hyx
        exact lt_irrefl _ hyx
      · have hgt := hmono x (σ.symm y) hxp (fun h ↦ hy (by rw [← h, σ.apply_symm_apply])) hlt
        rw [σ.apply_symm_apply] at hgt; exact lt_asymm hgt hyx
  have hcard := congrArg Finset.card hsub
  rw [Finset.card_image_of_injective _ σ.injective] at hcard
  have heq : (if σ x < σ p then (σ x).val else (σ x).val - 1) =
      if x < p then x.val else x.val - 1 := by
    rw [← card_filter_lt_ne_eq (σ p) (σ x) (fun h ↦ hxp (σ.injective h)), ← hcard,
      card_filter_lt_ne_eq p x hxp]
  exact heq

private theorem shift_cycle_partition {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : ℕ)
    (hab : a < b) (hbn : b < n)
    (hfix_lt : ∀ i : Fin n, i.val < a → σ i = i)
    (hfix_gt : ∀ i : Fin n, b < i.val → σ i = i)
    (hstep : ∀ (i : ℕ) (hi : a ≤ i ∧ i < b), (σ ⟨i + 1, by omega⟩).val = i)
    (hwrap : (σ ⟨a, by omega⟩).val = b) :
    cyclePartition σ = hookPartition (b - a + 1) n (by omega) (by omega) := by
  set k := b - a + 1
  let f : Fin n → Fin n := fun i ↦
    if hi : i.val < k then ⟨b - i.val, by omega⟩
    else if hi2 : i.val < b + 1 then ⟨i.val - k, by omega⟩
    else i
  have hfinj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    split_ifs at hxy with hx1 hx2 hy1 hy2 hy1 hy2
    · have := congrArg Fin.val hxy; dsimp only at this; ext; omega
    · have := congrArg Fin.val hxy; dsimp only at this; omega
    · have := congrArg Fin.val hxy; dsimp only at this; omega
    · have := congrArg Fin.val hxy; dsimp only at this; omega
    · have := congrArg Fin.val hxy; dsimp only at this; ext; omega
    · have := congrArg Fin.val hxy; dsimp only at this; omega
    · have := congrArg Fin.val hxy; dsimp only at this; omega
    · have := congrArg Fin.val hxy; dsimp only at this; omega
    · exact hxy
  let v : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  let j : Fin n := ⟨k - 1, by omega⟩
  have hconj : v⁻¹ * σ * v = Fin.cycleRange j := by
    apply Equiv.ext; intro ⟨i, hi⟩
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, v.symm_apply_eq]
    by_cases hik : i < k
    · have hvi : (v ⟨i, hi⟩).val = b - i := by
        simp only [v, Equiv.ofBijective_apply, f, hik, ↓reduceDIte]
      have hval := Fin.coe_cycleRange_of_le (i := ⟨i, hi⟩) (j := j)
        (by simp [j, Fin.le_def]; omega)
      by_cases heq : i = k - 1
      · subst heq
        have hj_eq : (⟨k - 1, hi⟩ : Fin n) = j := rfl
        rw [hj_eq, ite_eq_left rfl] at hval
        have hcr : Fin.cycleRange j j = ⟨0, by omega⟩ := Fin.ext hval
        rw [hj_eq, hcr]
        have hv0 : (v ⟨0, by omega⟩).val = b := by
          simp only [v, Equiv.ofBijective_apply, f, show 0 < k by omega, ↓reduceDIte, Nat.sub_zero]
        have harg : v j = ⟨a, by omega⟩ := Fin.ext (by rw [hvi]; dsimp only [k]; omega)
        apply Fin.ext; rw [harg, hv0, hwrap]
      · rw [ite_eq_right (fun h ↦ heq (congrArg Fin.val h))] at hval
        have hcr : Fin.cycleRange j ⟨i, hi⟩ = ⟨i + 1, by omega⟩ := Fin.ext hval
        rw [hcr]
        have hvi1 : (v ⟨i + 1, by omega⟩).val = b - (i + 1) := by
          simp only [v, Equiv.ofBijective_apply, f, show i + 1 < k by omega, ↓reduceDIte]
        have hbi : a ≤ b - i - 1 ∧ b - i - 1 < b := by dsimp only [k] at hik heq; omega
        have harg : v ⟨i, hi⟩ = ⟨(b - i - 1) + 1, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [hvi]; dsimp only [k] at hik heq; omega
        apply Fin.ext; rw [harg, hstep (b - i - 1) hbi, hvi1]; omega
    · have hgt_j : j < ⟨i, hi⟩ := by rw [Fin.lt_def]; dsimp only [j]; omega
      rw [Fin.cycleRange_of_gt hgt_j]
      by_cases hib : i < b + 1
      · have hvi : (v ⟨i, hi⟩).val = i - k := by
          simp only [v, Equiv.ofBijective_apply, f, hik, hib, ↓reduceDIte]
        have harg : v ⟨i, hi⟩ = ⟨i - k, by omega⟩ := Fin.ext hvi
        rw [harg, hfix_lt ⟨i - k, by omega⟩ (by dsimp only [k]; omega)]
      · have hvi : v ⟨i, hi⟩ = ⟨i, hi⟩ := by
          apply Fin.ext; simp only [v, Equiv.ofBijective_apply, f, hik, hib, ↓reduceDIte]
        rw [hvi, hfix_gt ⟨i, hi⟩ (by dsimp only; omega)]
  have hct : (Fin.cycleRange j).cycleType = {k} := by
    rw [Fin.cycleRange, cycleType_extendDomain, show (j : ℕ) + 1 = k by dsimp [j]; omega,
      cycleType_finRotate_of_le (by omega)]
  obtain ⟨hcyc, hsupp⟩ := cycleType_eq_singleton_iff.mp hct
  have hparts : (v⁻¹ * σ * v).partition.parts = σ.partition.parts := by
    simpa using parts_partition_conj v⁻¹ σ
  apply Nat.Partition.ext
  rw [parts_cyclePartition, ← hparts, hconj, parts_partition_of_isCycle hcyc, hsupp,
    Fintype.card_fin, hookPartition_def, ← Multiset.cons_coe, Multiset.coe_replicate]

private theorem cyclePartition_eq_hook_of_strictMono_ne_of_lt {n : ℕ}
    {σ : Equiv.Perm (Fin n)} {p : Fin n}
    (hmono : ∀ a b : Fin n, a ≠ p → b ≠ p → a < b → σ a < σ b)
    (hgt_sp : p < σ p) :
    cyclePartition σ =
      hookPartition ((σ p).val - p.val + 1) n
        (by have : p.val < (σ p).val := hgt_sp; omega)
        (by have := (σ p).isLt; omega) := by
  have hgt_val : p.val < (σ p).val := hgt_sp
  have hsp_lt : (σ p).val < n := (σ p).isLt
  refine shift_cycle_partition σ p.val (σ p).val hgt_val hsp_lt ?_ ?_ ?_ rfl
  · intro i hi
    have hip : i ≠ p := fun h ↦ by subst h; omega
    have h := strictMonoOn_ne_apply_eq hmono i hip
    have hsx : (σ i).val ≠ (σ p).val := fun hv ↦ hip (σ.injective (Fin.ext hv))
    apply Fin.ext; split_ifs at h <;> omega
  · intro i hi
    have hip : i ≠ p := fun h ↦ by subst h; omega
    have h := strictMonoOn_ne_apply_eq hmono i hip
    have hsx : (σ i).val ≠ (σ p).val := fun hv ↦ hip (σ.injective (Fin.ext hv))
    apply Fin.ext; split_ifs at h <;> omega
  · intro i hi
    have hip : (⟨i + 1, by omega⟩ : Fin n) ≠ p := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have h := strictMonoOn_ne_apply_eq hmono ⟨i + 1, by omega⟩ hip
    have hsx : (σ ⟨i + 1, by omega⟩).val ≠ (σ p).val := fun hv ↦ hip (σ.injective (Fin.ext hv))
    dsimp only at h
    split_ifs at h <;> omega

/-- **Cycle Decomposition Shape Classification**: for `2 ≤ n`, any permutation
`σ : Equiv.Perm (Fin n)` with RSK shape `(n - 1, 1)` has cycle decomposition `(k, 1^{n-k})` for
some `2 ≤ k ≤ n`. -/
theorem cyclePartition_eq_hook_of_rskShape_eq_twoRow_one {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hshape : rskShape σ = Nat.Partition.twoRow n 1 (by omega)) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n),
      cyclePartition σ = hookPartition k n (by omega) hkn := by
  have hrow : (ofPartition (rskShape σ)).rowLen 0 = n - 1 := by
    have hpair : (n - 1) ::ₘ ({1} : Multiset ℕ) = ([n - 1, 1] : List ℕ) := rfl
    rw [hshape, rowLen_ofPartition, Nat.Partition.twoRow_parts,
      ite_eq_left (by decide : 0 < 1), Multiset.insert_eq_cons, hpair, Multiset.coe_sort,
      List.mergeSort_eq_self _ (by simp; omega)]
    rfl
  obtain ⟨s, hs, hsort, hlen⟩ :=
    (exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk σ (n - 1)).mpr
      (by rw [← rskShape_def, hrow])
  obtain ⟨l, hl_sub, rfl⟩ := List.sublist_map_iff.mp (List.ofFn_eq_map ▸ hs)
  rw [List.length_map] at hlen
  have hnodup_l : l.Nodup := (List.nodup_finRange n).sublist hl_sub
  have hl_card : l.toFinset.card = n - 1 := by
    rw [List.toFinset_card_of_nodup hnodup_l, hlen]
  have hcomp_card : (Finset.univ \ l.toFinset).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hl_card]
    omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcomp_card
  have hp_notMem : p ∉ l := by
    have : p ∈ Finset.univ \ l.toFinset := hp_eq ▸ Finset.mem_singleton_self p
    exact fun h ↦ (Finset.mem_sdiff.mp this).2 (List.mem_toFinset.mpr h)
  have hmem_l_of_ne : ∀ a : Fin n, a ≠ p → a ∈ l := by
    intro a hap
    by_contra hnot
    have ha_in : a ∈ Finset.univ \ l.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun h ↦ hnot (List.mem_toFinset.mp h)⟩
    rw [hp_eq, Finset.mem_singleton] at ha_in
    exact hap ha_in
  have hmono : ∀ a b : Fin n, a ≠ p → b ≠ p → a < b → σ a < σ b := by
    intro a b hap hbp hab
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem (hmem_l_of_ne a hap)
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem (hmem_l_of_ne b hbp)
    have hlt_idx : ia < ib := by
      by_contra hnot; push Not at hnot
      rcases eq_or_lt_of_le hnot with heq | hgt
      · subst heq; exact lt_irrefl _ hab
      · have hfin_lt : List.Pairwise (· < ·) (List.finRange n) :=
          List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
            simp only [List.getElem_finRange, Fin.lt_def, Fin.val_cast]; exact hij
        have hp_fin := List.pairwise_iff_getElem.mp (hfin_lt.sublist hl_sub) ib ia hib hia hgt
        exact lt_asymm hab hp_fin
    have hp_sig := List.pairwise_iff_getElem.mp hsort.pairwise ia ib
      (by simpa using hia) (by simpa using hib) hlt_idx
    simpa using hp_sig
  have hne_sp : σ p ≠ p := by
    intro hfix
    have hself : ∀ x : Fin n, σ x = x := by
      intro x
      by_cases hxp : x = p
      · subst hxp; exact hfix
      · have h := strictMonoOn_ne_apply_eq hmono x hxp
        have hxp_val : x.val ≠ p.val := fun hv ↦ hxp (Fin.ext hv)
        have hsx_val : (σ x).val ≠ p.val := fun hv ↦
          hxp (σ.injective ((Fin.ext hv).trans hfix.symm))
        rw [hfix] at h
        apply Fin.ext; split_ifs at h <;> omega
    have h1 : σ = 1 := Equiv.ext hself
    have hind : rskShape σ = Nat.Partition.indiscrete n :=
      (rskShape_eq_indiscrete_iff σ).mpr h1
    rw [hshape] at hind
    have hc1 := congrArg (fun μ : n.Partition ↦ μ.parts.card) hind
    rw [Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 1),
      Nat.Partition.indiscrete_parts (by omega)] at hc1
    simp at hc1
  rcases lt_or_gt_of_ne hne_sp with hlt_sp | hgt_sp
  · have hlt_val : (σ p).val < p.val := hlt_sp
    have hp_lt : p.val < n := p.isLt
    have hmono_inv : ∀ x y : Fin n, x ≠ σ p → y ≠ σ p → x < y → σ⁻¹ x < σ⁻¹ y := by
      intro x y hxp hyp hxy
      by_contra hnot; push Not at hnot
      rcases eq_or_lt_of_le hnot with heq | hlt_inv
      · exact (ne_of_lt hxy) (σ⁻¹.injective heq.symm)
      · have hx_ne : σ⁻¹ x ≠ p := fun h ↦
          hxp (by rw [← σ.apply_symm_apply x, ← Equiv.Perm.inv_def, h])
        have hy_ne : σ⁻¹ y ≠ p := fun h ↦
          hyp (by rw [← σ.apply_symm_apply y, ← Equiv.Perm.inv_def, h])
        have hgt := hmono (σ⁻¹ y) (σ⁻¹ x) hy_ne hx_ne hlt_inv
        simp only [Equiv.Perm.inv_def, σ.apply_symm_apply] at hgt
        exact lt_asymm hxy hgt
    have hgt_inv : σ p < σ⁻¹ (σ p) := by simpa [Equiv.Perm.inv_def] using hlt_sp
    have hinv_eq := cyclePartition_eq_hook_of_strictMono_ne_of_lt hmono_inv hgt_inv
    have hc_eq : cyclePartition σ = cyclePartition σ⁻¹ := by
      apply Nat.Partition.ext
      rw [parts_cyclePartition, parts_cyclePartition, parts_partition_inv]
    have hinv_p : σ⁻¹ (σ p) = p := σ.symm_apply_apply p
    refine ⟨p.val - (σ p).val + 1, by omega, by omega, ?_⟩
    rw [hc_eq, hinv_eq]
    congr 1; simp [hinv_p]
  · have hgt_val : p.val < (σ p).val := hgt_sp
    have hsp_lt : (σ p).val < n := (σ p).isLt
    exact ⟨(σ p).val - p.val + 1, by omega, by omega,
      cyclePartition_eq_hook_of_strictMono_ne_of_lt hmono hgt_sp⟩

/-! ### Fixed-point order separation -/

/-- **Fixed Point Breaking**: if `Γ(P(σ))` has two rows and `σ i = i`, then
`σ j < i` for every `j < i`. -/
theorem apply_lt_of_apply_eq_self_of_colLen_eq_two {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hcol : (ofPartition (rskShape σ)).colLen 0 = 2) {i : Fin n} (hfix : σ i = i) :
    ∀ j : Fin n, j < i → σ j < i := by
  intro j hji
  by_contra hnot; push Not at hnot
  have hgt_ij : i < σ j :=
    lt_of_le_of_ne hnot (fun h ↦ (ne_of_lt hji) (σ.injective (h.symm.trans hfix.symm)))
  have hex : ∃ j' : Fin n, i < j' ∧ σ j' < i := by
    by_contra hall; push Not at hall
    let S := Finset.univ.filter fun x : Fin n ↦ x < i
    have hmap : S.image σ.symm ⊆ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      by_contra hge; push Not at hge
      have hne_i : σ.symm y ≠ i := fun h ↦ by
        have : y = i := by rw [← σ.apply_symm_apply y, h, hfix]
        exact (ne_of_lt hy) this
      have hgt_i : i < σ.symm y := lt_of_le_of_ne hge hne_i.symm
      have hle_y := hall (σ.symm y) hgt_i
      rw [σ.apply_symm_apply] at hle_y
      exact not_lt_of_ge hle_y hy
    have heq_img : S.image σ.symm = S :=
      Finset.eq_of_subset_of_card_le hmap
        (by rw [Finset.card_image_of_injective _ σ.symm.injective])
    have hj_mem : j ∈ S.image σ.symm := heq_img.symm ▸ (by simp [S, hji])
    obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp hj_mem
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hsy : σ j = y := by rw [← hyj, σ.apply_symm_apply]
    exact lt_asymm (hsy ▸ hy) hgt_ij
  obtain ⟨j', hij', hσj'⟩ := hex
  have hji_val : j.val < i.val := hji
  have hij'_val : i.val < j'.val := hij'
  have hsub_fin : [j, i, j'] <+ List.finRange n := by
    rw [← List.take_append_drop (i.val + 1) (List.finRange n)]
    change ([j] ++ [i]) ++ [j'] <+ _
    refine List.Sublist.append ?_ (List.singleton_sublist.mpr ?_)
    · rw [← List.take_append_drop (j.val + 1) ((List.finRange n).take (i.val + 1))]
      refine List.Sublist.append (List.singleton_sublist.mpr ?_) (List.singleton_sublist.mpr ?_)
      · rw [List.mem_take_iff_getElem]
        exact ⟨j.val, by simp; omega, by simp⟩
      · rw [List.mem_drop_iff_getElem]
        exact ⟨i.val - (j.val + 1), by simp; omega, by apply Fin.ext; simp; omega⟩
    · rw [List.mem_drop_iff_getElem]
      exact ⟨j'.val - (i.val + 1), by simp; omega, by apply Fin.ext; simp; omega⟩
  have hsub_ofFn : [σ j, σ i, σ j'] <+ List.ofFn σ := by
    rw [List.ofFn_eq_map]; exact hsub_fin.map σ
  have hsort : [σ j, σ i, σ j'].SortedGT := by
    rw [hfix]
    exact List.sortedGT_cons.mpr ⟨fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hgt_ij
      · exact hσj'.trans hgt_ij,
      List.sortedGT_cons.mpr ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hσj',
        List.sortedGT_cons.mpr ⟨by simp, List.sortedGT_nil⟩⟩⟩
  have h3 : 3 ≤ (ofPartition (rskShape σ)).colLen 0 := by
    rw [rskShape_def, ← exists_sortedGT_sublist_ofFn_iff_le_colLen_zero_rsk]
    exact ⟨[σ j, σ i, σ j'], hsub_ofFn, hsort, rfl⟩
  omega

/-- Upper-side **Fixed Point Breaking**: if `Γ(P(σ))` has two rows and `σ i = i`, then `i < σ j`
for every `j > i`. -/
theorem gt_apply_of_apply_eq_self_of_colLen_eq_two {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hcol : (ofPartition (rskShape σ)).colLen 0 = 2) {i : Fin n} (hfix : σ i = i) :
    ∀ j : Fin n, i < j → i < σ j := by
  let S := Finset.univ.filter fun x : Fin n ↦ x < i
  have hmap : S.image σ ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact apply_lt_of_apply_eq_self_of_colLen_eq_two hcol hfix x hx
  have heq_img : S.image σ = S :=
    Finset.eq_of_subset_of_card_le hmap
      (by rw [Finset.card_image_of_injective _ σ.injective])
  intro j hij
  by_contra hnot; push Not at hnot
  have hne_i : σ j ≠ i := fun h ↦ (ne_of_gt hij) (σ.injective (h.trans hfix.symm))
  have hlt_i : σ j < i := lt_of_le_of_ne hnot hne_i
  have hmem : σ j ∈ S.image σ := heq_img.symm ▸ (by simp [S, hlt_i])
  obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hmem
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have := σ.injective hxj
  subst this; exact lt_asymm hij hx

/-! ### Fixed-point row-length gap bound -/

private theorem card_support_eq_of_succAbove {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    {σ' : Equiv.Perm (Fin m)} {i : Fin (m + 1)} (hfix : σ i = i)
    (hcomm : ∀ x : Fin m, i.succAbove (σ' x) = σ (i.succAbove x)) :
    #σ.support = #σ'.support := by
  symm
  refine Finset.card_nbij (fun x : Fin m ↦ i.succAbove x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Equiv.Perm.mem_support] at hx ⊢
    intro h
    apply hx; apply i.succAbove_right_injective; rw [hcomm, h]
  · intro a _ b _ hab; exact i.succAbove_right_injective hab
  · intro y hy
    simp only [Finset.mem_coe, Equiv.Perm.mem_support] at hy
    have hyi : y ≠ i := fun h ↦ hy (h ▸ hfix)
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hyi
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_coe, Equiv.Perm.mem_support]
    intro h; apply hy; rw [← hcomm, h]

private theorem sublist_ofFn_succAbove {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    {σ' : Equiv.Perm (Fin m)} {i : Fin (m + 1)}
    (hcomm : ∀ x : Fin m, i.succAbove (σ' x) = σ (i.succAbove x)) :
    (List.ofFn σ').map i.succAbove <+ List.ofFn σ := by
  have h1 : (List.ofFn σ').map i.succAbove = ((List.finRange m).map i.succAbove).map σ := by
    rw [List.ofFn_eq_map, List.map_map, List.map_map]
    congr 1; funext x; exact hcomm x
  rw [h1, List.ofFn_eq_map]
  refine List.Sublist.map σ ?_
  have htake : ((List.finRange m).take i.val).map i.succAbove =
      (List.finRange (m + 1)).take i.val := by
    refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
    rw [List.getElem_map, List.getElem_take, List.getElem_take, List.getElem_finRange,
      List.getElem_finRange]
    rw [List.length_map, List.length_take_of_le (by simp; omega)] at hk₁
    exact Fin.succAbove_of_castSucc_lt i ⟨k, by omega⟩ (by rw [Fin.lt_def]; exact hk₁)
  have hdrop : ((List.finRange m).drop i.val).map i.succAbove =
      (List.finRange (m + 1)).drop (i.val + 1) := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    rw [List.getElem_map, List.getElem_drop, List.getElem_drop, List.getElem_finRange,
      List.getElem_finRange]
    rw [List.length_map, List.length_drop, List.length_finRange] at hk₁
    apply Fin.ext
    simp only [Fin.val_cast]
    rw [show (i.succAbove _ : Fin (m + 1)) = i.succAbove ⟨i.val + k, by omega⟩ by congr 1,
      Fin.succAbove_of_le_castSucc i ⟨i.val + k, by omega⟩
        (Fin.le_def.mpr (Nat.le_add_right i.val k))]
    simp; omega
  rw [← List.take_append_drop i.val (List.finRange m), List.map_append, htake, hdrop]
  have hsplit2 : (List.finRange (m + 1)).drop i.val =
      i :: (List.finRange (m + 1)).drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp
  conv_rhs => rw [← List.take_append_drop i.val (List.finRange (m + 1)), hsplit2]
  exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)

private theorem nodup_erase_spec {α : Type*} [DecidableEq α] :
    ∀ {s : List α}, s.Nodup → ∀ x : α, s.length ≤ (s.erase x).length + 1 ∧ x ∉ s.erase x
  | [], _, _ => ⟨by simp, by simp⟩
  | a :: s, hn, x => by
    obtain ⟨ha, hns⟩ := List.nodup_cons.mp hn
    by_cases hax : a = x
    · subst hax
      rw [List.erase_cons_head]
      exact ⟨le_rfl, ha⟩
    · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hax)]
      obtain ⟨hle, hnot⟩ := nodup_erase_spec hns x
      exact ⟨by simp; omega, fun hmem ↦ by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact hax rfl
        · exact hnot h⟩

private theorem rowLen_zero_eq_succ_of_fixed_point {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    {σ' : Equiv.Perm (Fin m)} (hcol : (ofPartition (rskShape σ)).colLen 0 = 2)
    {i : Fin (m + 1)} (hfix : σ i = i)
    (hcomm : ∀ x : Fin m, i.succAbove (σ' x) = σ (i.succAbove x)) :
    (ofPartition (rskShape σ)).rowLen 0 = (ofPartition (rskShape σ')).rowLen 0 + 1 := by
  have hsub := sublist_ofFn_succAbove hcomm
  have hsplit_fin : List.finRange (m + 1) =
      (List.finRange (m + 1)).take i.val ++ [i] ++
        (List.finRange (m + 1)).drop (i.val + 1) := by
    have hd : (List.finRange (m + 1)).drop i.val =
        i :: (List.finRange (m + 1)).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [List.append_assoc, List.singleton_append, ← hd, List.take_append_drop]
  apply le_antisymm
  · obtain ⟨s, hs, hsort, hlen⟩ :=
      (exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk σ
        ((ofPartition (rskShape σ)).rowLen 0)).mpr (by rw [← rskShape_def])
    have herase : (s.erase i).SortedLT := (hsort.pairwise.sublist List.erase_sublist).sortedLT
    obtain ⟨herase_len, hnot_i⟩ := nodup_erase_spec hsort.nodup i
    have hsub_erase : s.erase i <+ (List.ofFn σ').map i.succAbove := by
      have hs_erase : s.erase i <+ List.ofFn σ := List.erase_sublist.trans hs
      have hmap_eq : (List.ofFn σ').map i.succAbove =
          ((List.finRange m).map i.succAbove).map σ := by
        rw [List.ofFn_eq_map, List.map_map, List.map_map]; congr 1; funext x; exact hcomm x
      rw [hmap_eq]
      obtain ⟨l, hl_sub, hl_eq⟩ := List.sublist_map_iff.mp (List.ofFn_eq_map ▸ hs_erase)
      rw [hl_eq]; refine List.Sublist.map σ ?_
      have hi_not_l : i ∉ l := fun hmem ↦ hnot_i (hl_eq ▸ hfix ▸ List.mem_map_of_mem hmem)
      rw [hsplit_fin] at hl_sub
      obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := List.sublist_append_iff.mp hl_sub
      obtain ⟨l₁a, l₁b, rfl, hl₁a, hl₁b⟩ := List.sublist_append_iff.mp hl₁
      have hl₁b_nil : l₁b = [] := by
        rcases List.sublist_singleton.mp hl₁b with rfl | rfl
        · rfl
        · exfalso; apply hi_not_l; simp
      subst hl₁b_nil; simp only [List.append_nil]
      have htake_eq : ((List.finRange m).take i.val).map i.succAbove =
          (List.finRange (m + 1)).take i.val := by
        refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
        rw [List.getElem_map, List.getElem_take, List.getElem_take, List.getElem_finRange,
          List.getElem_finRange]
        rw [List.length_map, List.length_take_of_le (by simp; omega)] at hk₁
        exact Fin.succAbove_of_castSucc_lt i ⟨k, by omega⟩ (by rw [Fin.lt_def]; exact hk₁)
      have hdrop_eq : ((List.finRange m).drop i.val).map i.succAbove =
          (List.finRange (m + 1)).drop (i.val + 1) := by
        refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
        rw [List.getElem_map, List.getElem_drop, List.getElem_drop, List.getElem_finRange,
          List.getElem_finRange]
        rw [List.length_map, List.length_drop, List.length_finRange] at hk₁
        apply Fin.ext
        simp only [Fin.val_cast]
        rw [show (i.succAbove _ : Fin (m + 1)) = i.succAbove ⟨i.val + k, by omega⟩ by congr 1,
          Fin.succAbove_of_le_castSucc i ⟨i.val + k, by omega⟩
            (Fin.le_def.mpr (Nat.le_add_right i.val k))]
        simp; omega
      rw [← List.take_append_drop i.val (List.finRange m), List.map_append, htake_eq, hdrop_eq]
      exact hl₁a.append hl₂
    obtain ⟨s', hs', hs'_map⟩ := List.sublist_map_iff.mp hsub_erase
    have hs'_sort : s'.SortedLT := by
      refine (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_).sortedLT
      have hp := List.pairwise_iff_getElem.mp herase.pairwise a b
        (by rw [hs'_map]; simpa using ha) (by rw [hs'_map]; simpa using hb) hab
      simp only [hs'_map, List.getElem_map] at hp
      exact Fin.succAbove_lt_succAbove_iff.mp hp
    have hle' : s'.length ≤ (ofPartition (rskShape σ')).rowLen 0 := by
      rw [rskShape_def, ← exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk]
      exact ⟨s', hs', hs'_sort, rfl⟩
    have hlen_eq : (s.erase i).length = s'.length := by
      rw [hs'_map, List.length_map]
    omega
  · obtain ⟨s', hs', hsort', hlen'⟩ :=
      (exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk σ'
        ((ofPartition (rskShape σ')).rowLen 0)).mpr (by rw [← rskShape_def])
    have hmap_sub : s'.map i.succAbove <+ List.ofFn σ := (hs'.map i.succAbove).trans hsub
    have hmap_sort : (s'.map i.succAbove).SortedLT := by
      rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      exact hsort'.pairwise.imp fun h ↦ Fin.succAbove_lt_succAbove_iff.mpr h
    obtain ⟨l, hl_sub, hl_eq⟩ := List.sublist_map_iff.mp (List.ofFn_eq_map ▸ hmap_sub)
    have hi_not_l : i ∉ l := by
      intro hmem
      have : i ∈ s'.map i.succAbove := hl_eq ▸ hfix ▸ List.mem_map_of_mem hmem
      obtain ⟨x, _, hxi⟩ := List.mem_map.mp this
      exact Fin.succAbove_ne i x hxi
    rw [hsplit_fin] at hl_sub
    obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := List.sublist_append_iff.mp hl_sub
    obtain ⟨l₁a, l₁b, rfl, hl₁a, hl₁b⟩ := List.sublist_append_iff.mp hl₁
    have hl₁b_nil : l₁b = [] := by
      rcases List.sublist_singleton.mp hl₁b with rfl | rfl
      · rfl
      · exfalso; apply hi_not_l; simp
    subst hl₁b_nil; simp only [List.append_nil] at hl_eq ⊢
    have hins_sub : l₁a ++ [i] ++ l₂ <+ List.finRange (m + 1) := by
      rw [hsplit_fin]; exact (hl₁a.append (List.Sublist.refl [i])).append hl₂
    have hins_ofFn : (l₁a ++ [i] ++ l₂).map σ <+ List.ofFn σ := by
      rw [List.ofFn_eq_map]; exact hins_sub.map σ
    have hins_sort : ((l₁a ++ [i] ++ l₂).map σ).SortedLT := by
      rw [List.map_append, List.map_append, List.map_singleton, hfix]
      rw [List.map_append] at hl_eq
      obtain ⟨hs1, hs2, _⟩ := List.sortedLT_append.mp (hl_eq ▸ hmap_sort)
      rw [List.sortedLT_append, List.sortedLT_append]
      refine ⟨⟨hs1, List.sortedLT_cons.mpr ⟨by simp, List.sortedLT_nil⟩, fun a ha b hb ↦ ?_⟩,
        hs2, fun a ha b hb ↦ ?_⟩
      · rw [List.mem_singleton.mp hb]
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hx_lt : x < i := by
          have hmem := hl₁a.subset hx
          rw [List.mem_take_iff_getElem] at hmem
          obtain ⟨k, hk, rfl⟩ := hmem
          simp only [List.getElem_finRange, Fin.lt_def, Fin.val_cast]
          simp at hk; omega
        exact apply_lt_of_apply_eq_self_of_colLen_eq_two hcol hfix x hx_lt
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
          have hx_lt : x < i := by
            have hmem := hl₁a.subset hx
            rw [List.mem_take_iff_getElem] at hmem
            obtain ⟨k, hk, rfl⟩ := hmem
            simp only [List.getElem_finRange, Fin.lt_def, Fin.val_cast]
            simp at hk; omega
          have hy_gt : i < y := by
            have hmem := hl₂.subset hy
            rw [List.mem_drop_iff_getElem] at hmem
            obtain ⟨k, hk, rfl⟩ := hmem
            simp only [List.getElem_finRange, Fin.lt_def, Fin.val_cast]; omega
          exact (apply_lt_of_apply_eq_self_of_colLen_eq_two hcol hfix x hx_lt).trans
            (gt_apply_of_apply_eq_self_of_colLen_eq_two hcol hfix y hy_gt)
        · rw [List.mem_singleton.mp ha]
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
          have hy_gt : i < y := by
            have hmem := hl₂.subset hy
            rw [List.mem_drop_iff_getElem] at hmem
            obtain ⟨k, hk, rfl⟩ := hmem
            simp only [List.getElem_finRange, Fin.lt_def, Fin.val_cast]; omega
          exact gt_apply_of_apply_eq_self_of_colLen_eq_two hcol hfix y hy_gt
    have hge : ((l₁a ++ [i] ++ l₂).map σ).length ≤ (ofPartition (rskShape σ)).rowLen 0 := by
      rw [rskShape_def, ← exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk]
      exact ⟨_, hins_ofFn, hins_sort, rfl⟩
    have hlen_ins : ((l₁a ++ [i] ++ l₂).map σ).length = s'.length + 1 := by
      have := congrArg List.length hl_eq
      simp at this ⊢; omega
    omega

private theorem rowLen_zero_add_rowLen_one_eq_of_colLen_le_two {n : ℕ}
    (μ : n.Partition) (hcol : (ofPartition μ).colLen 0 ≤ 2) :
    (ofPartition μ).rowLen 0 + (ofPartition μ).rowLen 1 = n := by
  have hsum := Nat.Partition.sum_sort_parts μ
  rw [← rowLens_ofPartition_eq_sort_parts] at hsum
  have hlen : (ofPartition μ).rowLens.length ≤ 2 := by
    rw [length_rowLens]; exact hcol
  have h0 : (ofPartition μ).rowLen 0 = (ofPartition μ).rowLens.getD 0 0 :=
    (getD_rowLens (ofPartition μ) 0).symm
  have h1 : (ofPartition μ).rowLen 1 = (ofPartition μ).rowLens.getD 1 0 :=
    (getD_rowLens (ofPartition μ) 1).symm
  rw [h0, h1]
  rcases hrl : (ofPartition μ).rowLens with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · rw [hrl] at hsum
    simp only [List.sum_nil, List.getD_nil, add_zero] at hsum ⊢
    exact hsum
  · rw [hrl] at hsum
    simp only [List.sum_cons, List.sum_nil, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil, add_zero] at hsum ⊢
    exact hsum
  · rw [hrl] at hsum hlen
    have htl : tl = [] :=
      List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
    subst htl
    simp only [List.sum_cons, List.sum_nil, List.getD_cons_zero, List.getD_cons_succ,
      add_zero] at hsum ⊢
    exact hsum

/-- **Difference in Row Lengths Fixed Points**: if `Γ(P(σ))` has two rows and `σ` has `r` fixed
points (`1`s in its cycle decomposition), then `Γ(P(σ))_1 ≥ Γ(P(σ))_2 + r`. -/
theorem rowLen_one_add_fixedCount_le_rowLen_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hcol : (ofPartition (rskShape σ)).colLen 0 = 2) :
    (ofPartition (rskShape σ)).rowLen 1 + (cyclePartition σ).parts.count 1 ≤
      (ofPartition (rskShape σ)).rowLen 0 := by
  induction n with
  | zero =>
    have h0 : (ofPartition (rskShape σ)).colLen 0 = 0 := by
      rw [colLen_zero_ofPartition]
      exact Nat.le_zero.mp (rskShape σ).card_parts_le
    omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos ((cyclePartition σ).parts.count 1) with hr0 | hrpos
    · rw [hr0, Nat.add_zero]
      exact (ofPartition (rskShape σ)).rowLen_anti 0 1 (by decide)
    · rw [count_one_parts_cyclePartition] at hrpos
      have hex_fix : ∃ i : Fin (m + 1), σ i = i := by
        by_contra hall; push Not at hall
        have huniv : σ.support = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun x ↦ Equiv.Perm.mem_support.mpr (hall x)
        have hcard : #σ.support = m + 1 := by
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i, hfix⟩ := hex_fix
      have hex_f' : ∀ x : Fin m, ∃ y : Fin m, i.succAbove y = σ (i.succAbove x) := fun x ↦
        Fin.exists_succAbove_eq fun h ↦
          Fin.succAbove_ne i x (σ.injective (h.trans hfix.symm))
      let f' : Fin m → Fin m := fun x ↦ Classical.choose (hex_f' x)
      have hcomm : ∀ x : Fin m, i.succAbove (f' x) = σ (i.succAbove x) := fun x ↦
        Classical.choose_spec (hex_f' x)
      have hfinj : Function.Injective f' := by
        intro a b hab
        apply i.succAbove_right_injective; apply σ.injective
        rw [← hcomm, ← hcomm, hab]
      let σ' : Equiv.Perm (Fin m) :=
        Equiv.ofBijective f' ((Fintype.bijective_iff_injective_and_card f').mpr ⟨hfinj, rfl⟩)
      have hcomm' : ∀ x : Fin m, i.succAbove (σ' x) = σ (i.succAbove x) := hcomm
      have hrow0 := rowLen_zero_eq_succ_of_fixed_point hcol hfix hcomm'
      have hcol' : (ofPartition (rskShape σ')).colLen 0 ≤ 2 := by
        rw [← hcol, rskShape_def, rskShape_def,
          ← exists_sortedGT_sublist_ofFn_iff_le_colLen_zero_rsk]
        obtain ⟨s', hs', hsort', hlen'⟩ :=
          (exists_sortedGT_sublist_ofFn_iff_le_colLen_zero_rsk σ'
            ((ofPartition (rskShape σ')).colLen 0)).mpr (by rw [← rskShape_def])
        have hmap_gt : (s'.map i.succAbove).SortedGT := by
          rw [List.sortedGT_iff_pairwise, List.pairwise_map]
          exact hsort'.pairwise.imp fun h ↦ Fin.succAbove_lt_succAbove_iff.mpr h
        refine ⟨s'.map i.succAbove, (hs'.map i.succAbove).trans (sublist_ofFn_succAbove hcomm'),
          hmap_gt, by rw [List.length_map, hlen', rskShape_def]⟩
      have hsum_σ := rowLen_zero_add_rowLen_one_eq_of_colLen_le_two (rskShape σ) hcol.le
      have hsum_σ' := rowLen_zero_add_rowLen_one_eq_of_colLen_le_two (rskShape σ') hcol'
      have hrow1 : (ofPartition (rskShape σ)).rowLen 1 = (ofPartition (rskShape σ')).rowLen 1 := by
        omega
      have hcol'_eq2 : (ofPartition (rskShape σ')).colLen 0 = 2 := by
        by_contra hne2
        have hle1 : (ofPartition (rskShape σ')).colLen 0 ≤ 1 := by omega
        have hrow1_zero : (ofPartition (rskShape σ')).rowLen 1 = 0 :=
          rowLen_eq_zero_of_colLen_le hle1
        have hrow0_m : (ofPartition (rskShape σ')).rowLen 0 = m := by omega
        have hrow0_full : (ofPartition (rskShape σ)).rowLen 0 = m + 1 := by omega
        have hrow1_full : (ofPartition (rskShape σ)).rowLen 1 = 0 := by omega
        have hlen_le1 : (ofPartition (rskShape σ)).rowLens.length ≤ 1 := by
          by_contra hgt1; push Not at hgt1
          have hget1 := getD_rowLens (ofPartition (rskShape σ)) 1
          rw [hrow1_full] at hget1
          rcases hrl : (ofPartition (rskShape σ)).rowLens with _ | ⟨a, _ | ⟨b, tl⟩⟩
          · rw [hrl] at hgt1; simp at hgt1
          · rw [hrl] at hgt1; simp at hgt1
          · rw [hrl] at hget1
            simp only [List.getD_cons_succ, List.getD_cons_zero] at hget1
            have hmem : b ∈ (rskShape σ).parts.sort (· ≥ ·) := by
              rw [← rowLens_ofPartition_eq_sort_parts, hrl]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            have := (rskShape σ).parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hmem)
            omega
        rw [length_rowLens] at hlen_le1; omega
      have hsupp_eq := card_support_eq_of_succAbove hfix hcomm'
      have hih := ih hcol'_eq2
      rw [count_one_parts_cyclePartition] at hih
      rw [count_one_parts_cyclePartition, hsupp_eq]
      have hsupp_le : #σ'.support ≤ m := by
        simpa using Finset.card_le_univ σ'.support
      omega

/-- **Fixed-point obstruction to `(n / 2, n / 2)`**: for even `n`, no permutation whose cycle
decomposition contains a `1` can achieve the RSK shape `(n / 2, n / 2)`. -/
theorem not_exists_rskShape_half_twoRow_of_one_mem_cyclePartition {n : ℕ}
    (heven : Even n) {σ : Equiv.Perm (Fin n)} (h1 : 1 ∈ (cyclePartition σ).parts) :
    rskShape σ ≠ Nat.Partition.twoRow n (n / 2) (Nat.mul_div_le n 2) := by
  intro hshape
  obtain ⟨k, rfl⟩ := heven
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero := (cyclePartition σ).parts_pos h1
    have hsum := (cyclePartition σ).parts_sum
    have hle := Multiset.le_sum_of_mem h1
    omega
  · have h2k : (k + k) / 2 = k := by omega
    have hparts :
        (Nat.Partition.twoRow (k + k) ((k + k) / 2) (Nat.mul_div_le (k + k) 2)).parts =
          {k, k} := by
      rw [Nat.Partition.twoRow_parts, ite_eq_left (by omega : 0 < (k + k) / 2),
        show k + k - (k + k) / 2 = k by omega, h2k]
    have hsort :
        (Nat.Partition.twoRow (k + k) ((k + k) / 2) (Nat.mul_div_le (k + k) 2)).parts.sort (· ≥ ·) =
          [k, k] := by
      have hpair : k ::ₘ ({k} : Multiset ℕ) = ([k, k] : List ℕ) := rfl
      rw [hparts, Multiset.insert_eq_cons, hpair, Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (by simp)
    have hcol : (ofPartition (rskShape σ)).colLen 0 = 2 := by
      rw [hshape, colLen_zero_ofPartition, hparts]; simp
    have hrow0 : (ofPartition (rskShape σ)).rowLen 0 = k := by
      rw [hshape, rowLen_ofPartition, hsort]; rfl
    have hrow1 : (ofPartition (rskShape σ)).rowLen 1 = k := by
      rw [hshape, rowLen_ofPartition, hsort]; rfl
    have hbound := rowLen_one_add_fixedCount_le_rowLen_zero hcol
    have hcount1 : 1 ≤ (cyclePartition σ).parts.count 1 := Multiset.one_le_count_iff_mem.mpr h1
    omega

/-! ### Counterexample at `n = 2` and `Converse` -/

/-- **Counterexample at `n = 2` to the unguarded even-`n` classification**: for `n = 2` (even),
the cycle decomposition `(1, 1) ≠ (2)` is vacuously RSK-complete because `2` has no partitions
other than `(2)` and `(1, 1)`. -/
theorem isRSKCompleteCycleType_ones_two :
    TauCeti.Nat.Partition.ones 2 ≠ Nat.Partition.indiscrete 2 ∧
      IsRSKCompleteCycleType (TauCeti.Nat.Partition.ones 2) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hc := congrArg (fun μ : Nat.Partition 2 ↦ μ.parts.card) h
    rw [TauCeti.Nat.Partition.ones_parts, Nat.Partition.indiscrete_parts (by decide)] at hc
    simp at hc
  · rw [isRSKCompleteCycleType_iff]
    intro μ h1 h2
    exfalso
    set l := μ.parts.sort (· ≥ ·)
    have hpos : ∀ x ∈ l, 1 ≤ x := fun x hx ↦ μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
    have hsum : l.sum = 2 := Nat.Partition.sum_sort_parts μ
    rcases hl_eq : l with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · rw [hl_eq] at hsum; simp at hsum
    · rw [hl_eq] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum
      apply h1; apply Nat.Partition.sort_parts_injective; dsimp only
      rw [show μ.parts.sort (· ≥ ·) = [2] from hl_eq,
        Nat.Partition.indiscrete_parts (by decide), Multiset.sort_singleton]
    · have ha := hpos a (hl_eq ▸ List.mem_cons_self)
      have hb := hpos b (hl_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have htl_len := length_le_sum_of_one_le (l := tl) fun x hx ↦
        hpos x (hl_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      rw [hl_eq] at hsum
      simp only [List.sum_cons] at hsum
      have htl_nil : tl = [] := List.length_eq_zero_iff.mp (by omega)
      subst htl_nil; simp only [List.sum_nil, add_zero] at hsum
      have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      subst ha1; subst hb1
      apply h2; apply Nat.Partition.ext
      rw [← Multiset.sort_eq μ.parts (· ≥ ·), show μ.parts.sort (· ≥ ·) = [1, 1] from hl_eq,
        TauCeti.Nat.Partition.ones_parts]; rfl

/-- **Converse (even `n ≠ 2`)**: for even `n ≠ 2`, a cycle decomposition `c : n.Partition` is
RSK-complete if and only if `c = (n)`. -/
theorem isRSKCompleteCycleType_iff_of_even {n : ℕ} (heven : Even n) (hne2 : n ≠ 2)
    (c : n.Partition) :
    IsRSKCompleteCycleType c ↔ c = Nat.Partition.indiscrete n := by
  constructor
  · intro hcomp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Subsingleton.elim _ _
    · obtain ⟨k, rfl⟩ := heven
      have hk2 : 2 ≤ k := by omega
      let μ₁ := Nat.Partition.twoRow (k + k) 1 (by omega)
      have hμ₁_ne_ind : μ₁ ≠ Nat.Partition.indiscrete (k + k) := by
        intro h
        have hc := congrArg (fun μ : (k + k).Partition ↦ μ.parts.card) h
        rw [Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 1),
          Nat.Partition.indiscrete_parts (by omega)] at hc
        simp at hc
      have hμ₁_ne_ones : μ₁ ≠ TauCeti.Nat.Partition.ones (k + k) := by
        intro h
        have hc := congrArg (fun μ : (k + k).Partition ↦ μ.parts.card) h
        rw [Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 1),
          TauCeti.Nat.Partition.ones_parts] at hc
        simp at hc; omega
      obtain ⟨σ₁, hc₁, hshape₁⟩ := (isRSKCompleteCycleType_iff.mp hcomp) μ₁ hμ₁_ne_ind hμ₁_ne_ones
      obtain ⟨m, hm2, hmn, hhook⟩ :=
        cyclePartition_eq_hook_of_rskShape_eq_twoRow_one (by omega) hshape₁
      rw [hc₁] at hhook
      rcases eq_or_lt_of_le hmn with rfl | hlt_mn
      · apply Nat.Partition.ext
        rw [hhook, hookPartition_def, Nat.sub_self, List.replicate_zero,
          Nat.Partition.indiscrete_parts (by omega)]
        rfl
      · exfalso
        have h1_mem : 1 ∈ c.parts := by
          rw [hhook, hookPartition_def, Multiset.mem_coe, List.mem_cons]
          right; exact List.mem_replicate.mpr ⟨by omega, rfl⟩
        let μ₂ := Nat.Partition.twoRow (k + k) ((k + k) / 2) (Nat.mul_div_le (k + k) 2)
        have hμ₂_ne_ind : μ₂ ≠ Nat.Partition.indiscrete (k + k) := by
          intro h
          have hc := congrArg (fun μ : (k + k).Partition ↦ μ.parts.card) h
          rw [Nat.Partition.twoRow_parts, ite_eq_left (by omega : 0 < (k + k) / 2),
            Nat.Partition.indiscrete_parts (by omega)] at hc
          simp at hc
        have hμ₂_ne_ones : μ₂ ≠ TauCeti.Nat.Partition.ones (k + k) := by
          intro h
          have hc := congrArg (fun μ : (k + k).Partition ↦ μ.parts.card) h
          rw [Nat.Partition.twoRow_parts, ite_eq_left (by omega : 0 < (k + k) / 2),
            TauCeti.Nat.Partition.ones_parts] at hc
          simp at hc; omega
        obtain ⟨σ₂, hc₂, hshape₂⟩ := (isRSKCompleteCycleType_iff.mp hcomp) μ₂ hμ₂_ne_ind hμ₂_ne_ones
        exact not_exists_rskShape_half_twoRow_of_one_mem_cyclePartition ⟨k, rfl⟩
          (hc₂ ▸ h1_mem) hshape₂
  · rintro rfl; exact isRSKCompleteCycleType_indiscrete n

/-- **Converse (odd `n`)**: for odd `n`, a cycle decomposition `c : n.Partition` is RSK-complete if
and only if `c = (n)` or `c = (n - 1, 1)`. -/
theorem isRSKCompleteCycleType_iff_of_odd {n : ℕ} (hodd : Odd n) (c : n.Partition) :
    IsRSKCompleteCycleType c ↔
      c = Nat.Partition.indiscrete n ∨ ∃ hn : 2 ≤ n, c = Nat.Partition.twoRow n 1 hn := by
  constructor
  · intro hcomp
    obtain ⟨k, rfl⟩ := hodd
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · left
      apply Nat.Partition.sort_parts_injective; dsimp only
      set l := c.parts.sort (· ≥ ·)
      have hpos : ∀ x ∈ l, 1 ≤ x := fun x hx ↦
        c.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
      have hsum : l.sum = 1 := Nat.Partition.sum_sort_parts c
      have hle := length_le_sum_of_one_le hpos
      have hlen : l.length = 1 := by
        rcases hl : l with _ | ⟨a, tl⟩
        · rw [hl] at hsum; simp at hsum
        · rw [hl] at hsum hle
          simp only [List.length_cons] at hle ⊢
          omega
      rw [eq_replicate_one_of_sum_eq_length hpos (hsum.trans hlen.symm), hlen,
        Nat.Partition.indiscrete_parts (by decide), Multiset.sort_singleton]
      rfl
    · let μ₁ := Nat.Partition.twoRow (2 * k + 1) 1 (by omega)
      have hμ₁_ne_ind : μ₁ ≠ Nat.Partition.indiscrete (2 * k + 1) := by
        intro h
        have hc := congrArg (fun μ : (2 * k + 1).Partition ↦ μ.parts.card) h
        rw [Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 1),
          Nat.Partition.indiscrete_parts (by omega)] at hc
        simp at hc
      have hμ₁_ne_ones : μ₁ ≠ TauCeti.Nat.Partition.ones (2 * k + 1) := by
        intro h
        have hc := congrArg (fun μ : (2 * k + 1).Partition ↦ μ.parts.card) h
        rw [Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 1),
          TauCeti.Nat.Partition.ones_parts] at hc
        simp at hc
      obtain ⟨σ₁, hc₁, hshape₁⟩ := (isRSKCompleteCycleType_iff.mp hcomp) μ₁ hμ₁_ne_ind hμ₁_ne_ones
      obtain ⟨m, hm2, hmn, hhook⟩ :=
        cyclePartition_eq_hook_of_rskShape_eq_twoRow_one (by omega) hshape₁
      rw [hc₁] at hhook
      rcases eq_or_lt_of_le hmn with rfl | hlt_mn
      · left; apply Nat.Partition.ext
        rw [hhook, hookPartition_def, Nat.sub_self, List.replicate_zero,
          Nat.Partition.indiscrete_parts (by omega)]
        rfl
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt_mn) with heq_2k | hlt_2k
        · right; refine ⟨by omega, ?_⟩
          apply Nat.Partition.ext
          rw [hhook, hookPartition_def, heq_2k, show 2 * k + 1 - 2 * k = 1 by omega,
            List.replicate_one, Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 1),
            Multiset.insert_eq_cons]
          rfl
        · exfalso
          have hcount1 : 2 ≤ c.parts.count 1 := by
            rw [hhook, hookPartition_def, Multiset.coe_count,
              List.count_cons_of_ne (by omega : m ≠ 1), List.count_replicate_self]
            omega
          let μ₂ := Nat.Partition.twoRow (2 * k + 1) k (by omega)
          have hμ₂_ne_ind : μ₂ ≠ Nat.Partition.indiscrete (2 * k + 1) := by
            intro h
            have hc := congrArg (fun μ : (2 * k + 1).Partition ↦ μ.parts.card) h
            rw [Nat.Partition.twoRow_parts, ite_eq_left (by omega : 0 < k),
              Nat.Partition.indiscrete_parts (by omega)] at hc
            simp at hc
          have hμ₂_ne_ones : μ₂ ≠ TauCeti.Nat.Partition.ones (2 * k + 1) := by
            intro h
            have hc := congrArg (fun μ : (2 * k + 1).Partition ↦ μ.parts.card) h
            rw [Nat.Partition.twoRow_parts, ite_eq_left (by omega : 0 < k),
              TauCeti.Nat.Partition.ones_parts] at hc
            simp at hc
          obtain ⟨σ₂, hc₂, hshape₂⟩ :=
            (isRSKCompleteCycleType_iff.mp hcomp) μ₂ hμ₂_ne_ind hμ₂_ne_ones
          have hparts₂ : (Nat.Partition.twoRow (2 * k + 1) k (by omega)).parts = {k + 1, k} := by
            rw [Nat.Partition.twoRow_parts, ite_eq_left (by omega : 0 < k),
              show 2 * k + 1 - k = k + 1 by omega]
          have hsort₂ : (Nat.Partition.twoRow (2 * k + 1) k (by omega)).parts.sort (· ≥ ·) =
              [k + 1, k] := by
            have hpair₂ : (k + 1) ::ₘ ({k} : Multiset ℕ) = ([k + 1, k] : List ℕ) := rfl
            rw [hparts₂, Multiset.insert_eq_cons, hpair₂, Multiset.coe_sort]
            exact List.mergeSort_eq_self _ (by simp)
          have hcol₂ : (ofPartition (rskShape σ₂)).colLen 0 = 2 := by
            rw [hshape₂, colLen_zero_ofPartition, hparts₂]; simp
          have hrow0₂ : (ofPartition (rskShape σ₂)).rowLen 0 = k + 1 := by
            rw [hshape₂, rowLen_ofPartition, hsort₂]; rfl
          have hrow1₂ : (ofPartition (rskShape σ₂)).rowLen 1 = k := by
            rw [hshape₂, rowLen_ofPartition, hsort₂]; rfl
          have hbound := rowLen_one_add_fixedCount_le_rowLen_zero hcol₂
          rw [hc₂] at hbound; omega
  · rintro (rfl | ⟨hn2, rfl⟩)
    · exact isRSKCompleteCycleType_indiscrete n
    · obtain ⟨k, rfl⟩ := hodd
      exact isRSKCompleteCycleType_twoRow_one_of_odd (by omega) ⟨k, rfl⟩

/-- **Converse (unified characterization for `n ≠ 2`)**: for every `n ≠ 2`, a cycle decomposition
`c : n.Partition` is RSK-complete if and only if `c = (n)` or (`Odd n` and `c = (n - 1, 1)`). -/
theorem isRSKCompleteCycleType_iff_of_ne_two {n : ℕ} (hne2 : n ≠ 2) (c : n.Partition) :
    IsRSKCompleteCycleType c ↔
      c = Nat.Partition.indiscrete n ∨ (Odd n ∧ ∃ hn : 2 ≤ n, c = Nat.Partition.twoRow n 1 hn) := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [isRSKCompleteCycleType_iff_of_even heven hne2]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨ho, _⟩ ↦ absurd ho (Nat.not_odd_iff_even.mpr heven)⟩
  · rw [isRSKCompleteCycleType_iff_of_odd hodd]
    exact ⟨fun h ↦ h.elim Or.inl fun h2 ↦ Or.inr ⟨hodd, h2⟩,
      fun h ↦ h.elim Or.inl fun ⟨_, h2⟩ ↦ Or.inr h2⟩

end Papers.arxiv_2301_07216
