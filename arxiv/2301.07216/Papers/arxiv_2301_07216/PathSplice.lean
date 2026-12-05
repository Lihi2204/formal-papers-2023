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

public import Papers.arxiv_2301_07216.TailMonotone

/-!
# Path Sequences and the `k`-Column Splicing Operator `A(σ, k)`

This module formalizes the path building blocks and splicing construction from Sections 3–4 of
Agastya Goel and Simon Rubinstein-Salzedo, *RSK-complete Cycle Decompositions* (`arXiv:2301.07216`):

1. **Descending gap sequence `L(n)` (Definition 3.2 & Lemma 3.3)**: `descGapSeq n`, which omits
   `⌈n / 2⌉` from `(n, n - 1, …, 1)`, together with its explicit bipartite path ordering
   `descGapPathIdx n` from `⌈n / 2⌉` to `1` proving `IsSeqPath (descGapSeq n)` for `n ≥ 2`.
2. **Almost-cyclic gap sequence `L'(n)` (Definition 4.4 & Lemma 4.5)**: `almostCyclicGapSeq n`,
   which omits `w = ⌊n / 2⌋ + 2 (n mod 2)` from `(n, n - 1, …, 1)`, together with the decomposition
   of `(t) ⊕ L'(n)` on `{1, …, n}` into the unique self-loop at `⌊n / 2⌋ + 1` and a directed path
   `almostCyclicPathIdx n` from `w` to `1`.
3. **The `k`-add splicing construction `A(σ, k)` (Definition 3.11, Lemma 3.12 & Lemma 3.13)**:
   `kAddWord` and `kAddPerm`, which splice `{n + 1, …, n + k}` into the cycle containing `n`,
   forming a shifted path on `[n + 1, n + k]`, preserving cyclicity (and almost-cyclicity whenever
   `σ(n) ≠ n`) while adding `(1^k)` to the RSK shape.

## Main declarations

* `Papers.arxiv_2301_07216.descGapSeq`, `Papers.arxiv_2301_07216.descGapPathIdx`,
  `Papers.arxiv_2301_07216.isSeqPath_descGapSeq`,
  `Papers.arxiv_2301_07216.descGapSeq_seven_example`.
* `Papers.arxiv_2301_07216.almostCyclicGapW`, `Papers.arxiv_2301_07216.almostCyclicGapSeq`,
  `Papers.arxiv_2301_07216.almostCyclicPathIdx`,
  `Papers.arxiv_2301_07216.almostCyclicGapSeq_fixed_and_path`,
  `Papers.arxiv_2301_07216.almostCyclicGapSeq_seven_example`.
* `Papers.arxiv_2301_07216.kAddWord`, `Papers.arxiv_2301_07216.kAddWord_perm_range'`,
  `Papers.arxiv_2301_07216.kAddPerm`, `Papers.arxiv_2301_07216.isShiftedPath_kAddWord`,
  `Papers.arxiv_2301_07216.isCyclicPerm_kAddPerm`,
  `Papers.arxiv_2301_07216.isAlmostCyclicPerm_kAddPerm`,
  `Papers.arxiv_2301_07216.rowLens_ofPartition_rskShape_kAddPerm`.

## Source correspondence

Source file: `main.tex`
(`arXiv:2301.07216`, `sec:cyclic`, `sec:almost`)

* Definition 3.2 (`L(n)`) and Lemma 3.3 (`Descending Sequence Path`): `descGapSeq`,
  `descGapPathIdx`, `isSeqPath_descGapSeq`, `descGapSeq_seven_example`.
* Definition 4.4 (`L'(n)`) and Lemma 4.5 (`Almost Cyclic Path P1`): `almostCyclicGapW`,
  `almostCyclicGapSeq`, `almostCyclicPathIdx`, `almostCyclicGapSeq_fixed_and_path`,
  `almostCyclicGapSeq_seven_example`.
* Definition 3.11 (`A(σ, k)`), Lemma 3.12, and Lemma 3.13 (`K-Add Construction validity`):
  `kAddWord`, `kAddWord_perm_range'`, `kAddPerm`, `isShiftedPath_kAddWord`,
  `isCyclicPerm_kAddPerm`, `isAlmostCyclicPerm_kAddPerm`, `rowLens_ofPartition_rskShape_kAddPerm`.

## Formalization Notes

None in this module.
-/

public section

open scoped List Finset

namespace Papers.arxiv_2301_07216

open List Equiv.Perm YoungDiagram TauCeti Schensted

/-! ### Descending gap sequence `L(n)` and its path structure -/

/-- The descending sequence `L(n) = (n, n - 1, …, ⌈n / 2⌉ + 1, ⌈n / 2⌉ - 1, …, 2, 1)` of length
`n - 1` omitting `⌈n / 2⌉ = (n + 1) / 2`. -/
def descGapSeq (n : ℕ) : List ℕ :=
  (List.range' ((n + 1) / 2 + 1) (n - (n + 1) / 2)).reverse ++
    (List.range' 1 ((n + 1) / 2 - 1)).reverse

/-- Explicit concatenation formula for `descGapSeq`. -/
theorem descGapSeq_def (n : ℕ) : descGapSeq n =
    (List.range' ((n + 1) / 2 + 1) (n - (n + 1) / 2)).reverse ++
      (List.range' 1 ((n + 1) / 2 - 1)).reverse := by rfl

@[simp, grind =] theorem length_descGapSeq (n : ℕ) (hn : 1 ≤ n) :
    (descGapSeq n).length = n - 1 := by
  simp only [descGapSeq, List.length_append, List.length_reverse, List.length_range']
  omega

/-- Piecewise closed formula for the `j`-th entry (`0`-indexed) of `descGapSeq n`. -/
theorem getElem_descGapSeq {n j : ℕ} (hn : 1 ≤ n) (hj : j < (descGapSeq n).length) :
    (descGapSeq n)[j] = if j < n / 2 then n - j else n - 1 - j := by
  have hj' : j < n - 1 := by rwa [length_descGapSeq n hn] at hj
  revert hj; rw [descGapSeq_def]; intro hj
  have hlen1' : (List.range' ((n + 1) / 2 + 1) (n - (n + 1) / 2)).reverse.length =
      n - (n + 1) / 2 := by simp
  by_cases hlt : j < n / 2
  · have hlen1 : j < (List.range' ((n + 1) / 2 + 1) (n - (n + 1) / 2)).reverse.length := by
      rw [hlen1']; omega
    rw [List.getElem_append_left hlen1, List.getElem_reverse, List.getElem_range']
    simp only [hlt, ↓reduceIte, List.length_range']; omega
  · have hlen1 : (List.range' ((n + 1) / 2 + 1) (n - (n + 1) / 2)).reverse.length ≤ j := by
      rw [hlen1']; omega
    rw [List.getElem_append_right hlen1, List.getElem_reverse, List.getElem_range']
    simp only [hlt, ↓reduceIte, List.length_range', hlen1']; omega

/-- Prepending the omitted middle value `(n + 1) / 2` to `descGapSeq n` gives a permutation of
`[1, …, n]`. -/
theorem cons_descGapSeq_perm_range' {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1) / 2 :: descGapSeq n).Perm (List.range' 1 n) := by
  set c := (n + 1) / 2
  have h1 : (((List.range' (c + 1) (n - c)).reverse ++ (List.range' 1 (c - 1)).reverse)).Perm
      (List.range' 1 (c - 1) ++ List.range' (c + 1) (n - c)) :=
    (List.perm_append_comm).trans
      ((List.reverse_perm _).append (List.reverse_perm _))
  have h2 : (c :: (List.range' 1 (c - 1) ++ List.range' (c + 1) (n - c))).Perm
      (List.range' 1 (c - 1) ++ (c :: List.range' (c + 1) (n - c))) :=
    List.perm_middle.symm
  have hsplit : List.range' 1 n =
      List.range' 1 (c - 1) ++ (c :: List.range' (c + 1) (n - c)) := by
    have h1' : List.range' 1 n = List.range' 1 ((c - 1) + (n - (c - 1))) := by congr 1; omega
    rw [h1', ← List.range'_append]
    have h2' : List.range' (1 + 1 * (c - 1)) (n - (c - 1)) =
        c :: List.range' (c + 1) (n - c) := by
      rw [show 1 + 1 * (c - 1) = c by omega, show n - (c - 1) = (n - c) + 1 by omega,
        List.range'_succ]
    rw [h2']
  rw [descGapSeq_def, hsplit]
  exact (h1.cons c).trans h2

/-- `descGapSeq n` is strictly decreasing. -/
theorem sortedGT_descGapSeq (n : ℕ) : (descGapSeq n).SortedGT := by
  refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).sortedGT
  have hn : 1 ≤ n := by
    by_contra h0; push Not at h0; interval_cases n; simp [descGapSeq] at hj
  rw [getElem_descGapSeq hn hi, getElem_descGapSeq hn hj]
  rw [length_descGapSeq n hn] at hi hj
  split_ifs <;> omega

/-- Every entry of `descGapSeq n` lies in `{1, …, n}`. -/
theorem mem_descGapSeq_bounds {n x : ℕ} (hn : 1 ≤ n) (hx : x ∈ descGapSeq n) :
    1 ≤ x ∧ x ≤ n := by
  have hmem := (cons_descGapSeq_perm_range' hn).mem_iff.mp (List.mem_cons_of_mem _ hx)
  obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hmem
  omega

/-- Explicit `0`-indexed vertex order along the directed path of `L(n)` for `n ≥ 2`, starting at
`(n - 1) / 2` (1-indexed `⌈n / 2⌉`) and ending at `0` (1-indexed `1`). -/
def descGapPathIdx (n i : ℕ) : ℕ :=
  if n % 2 = 0 then
    if i % 2 = 0 then n / 2 - 1 - i / 2 else n / 2 + i / 2
  else
    if i % 2 = 0 then n / 2 + i / 2 else n / 2 - 1 - i / 2

theorem descGapPathIdx_lt {n i : ℕ} (hn : 2 ≤ n) (hi : i < n - 1) :
    descGapPathIdx n i < n - 1 := by
  dsimp only [descGapPathIdx]; split_ifs <;> omega

theorem descGapPathIdx_zero {n : ℕ} (hn : 2 ≤ n) : descGapPathIdx n 0 = (n - 1) / 2 := by
  dsimp only [descGapPathIdx]; split_ifs <;> omega

theorem descGapPathIdx_last {n : ℕ} (hn : 2 ≤ n) : descGapPathIdx n (n - 2) = 0 := by
  dsimp only [descGapPathIdx]; split_ifs <;> omega

theorem descGapPathIdx_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective fun i : Fin (n - 1) ↦ (⟨descGapPathIdx n i.val,
      descGapPathIdx_lt hn i.isLt⟩ : Fin (n - 1)) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ h
  have hval : descGapPathIdx n i = descGapPathIdx n j := congrArg Fin.val h
  dsimp only [descGapPathIdx] at hval
  ext; dsimp only
  by_cases hpar : n % 2 = 0 <;> simp only [hpar, ↓reduceIte] at hval <;> split_ifs at hval <;> omega

/-- Bundled permutation ordering the `n - 1` vertices of `descGapSeq n` into a directed path. -/
noncomputable def descGapPathPerm {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin (n - 1)) :=
  Equiv.ofBijective
    (fun i : Fin (n - 1) ↦ ⟨descGapPathIdx n i.val, descGapPathIdx_lt hn i.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨descGapPathIdx_injective hn, rfl⟩)

@[simp] theorem descGapPathPerm_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (descGapPathPerm hn i).val = descGapPathIdx n i.val := by
  simp [descGapPathPerm]

/-- Each step along `descGapPathIdx n` follows the edge `j ↦ (descGapSeq n)[j]`. -/
theorem descGapSeq_step {n i : ℕ} (hn : 2 ≤ n) (hi : i + 1 < n - 1) :
    (descGapSeq n)[descGapPathIdx n i]'(by
      rw [length_descGapSeq n (by omega)]; exact descGapPathIdx_lt hn (by omega)) =
      descGapPathIdx n (i + 1) + 1 := by
  rw [getElem_descGapSeq (by omega)]
  dsimp only [descGapPathIdx]
  by_cases hpar : n % 2 = 0 <;> simp only [hpar, ↓reduceIte] <;> split_ifs <;> omega

/-- **Descending Sequence Path**: for `n ≥ 2`, `descGapSeq n` forms a directed path on
`{1, …, n - 1}`. -/
theorem isSeqPath_descGapSeq {n : ℕ} (hn : 2 ≤ n) : IsSeqPath (descGapSeq n) := by
  have hlen : (descGapSeq n).length = n - 1 := length_descGapSeq n (by omega)
  let e : Fin (descGapSeq n).length ≃ Fin (n - 1) := finCongr hlen
  rw [isSeqPath_iff]
  refine ⟨e.trans ((descGapPathPerm hn).trans e.symm), fun i hi ↦ ?_, fun hperm ↦ ?_⟩
  · have hi' : i + 1 < n - 1 := hlen ▸ hi
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, descGapPathPerm_apply,
      finCongr_symm, Fin.cast_mk]
    exact descGapSeq_step hn hi'
  · rw [hlen] at hperm
    have hr_in : (n + 1) / 2 ∈ List.range' 1 (n - 1) :=
      List.mem_range'.mpr ⟨(n + 1) / 2 - 1, by omega, by omega⟩
    have hmem := hperm.mem_iff.mpr hr_in
    have hnodup : ((n + 1) / 2 :: descGapSeq n).Nodup :=
      (cons_descGapSeq_perm_range' (by omega)).nodup_iff.mpr List.nodup_range'
    exact (List.nodup_cons.mp hnodup).1 hmem

/-- Concrete benchmark on `L(7)`: `descGapSeq 7 = [7, 6, 5, 3, 2, 1]`. -/
theorem descGapSeq_seven_example : descGapSeq 7 = [7, 6, 5, 3, 2, 1] := by decide

/-! ### Almost-cyclic gap sequence `L'(n)` and its self-loop + path structure -/

/-- The omitted parameter `w = ⌊n / 2⌋ + 2 (n mod 2)` in `L'(n)`. -/
def almostCyclicGapW (n : ℕ) : ℕ := n / 2 + 2 * (n % 2)

/-- Explicit arithmetic formula for `almostCyclicGapW`. -/
theorem almostCyclicGapW_def (n : ℕ) : almostCyclicGapW n = n / 2 + 2 * (n % 2) := by rfl

theorem almostCyclicGapW_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ almostCyclicGapW n ∧ almostCyclicGapW n ≤ n := by
  dsimp only [almostCyclicGapW]; omega

/-- The sequence `L'(n) = (n, n - 1, …, w + 1, w - 1, …, 2, 1)` of length `n - 1` omitting `w`. -/
def almostCyclicGapSeq (n : ℕ) : List ℕ :=
  (List.range' (almostCyclicGapW n + 1) (n - almostCyclicGapW n)).reverse ++
    (List.range' 1 (almostCyclicGapW n - 1)).reverse

/-- Explicit concatenation formula for `almostCyclicGapSeq`. -/
theorem almostCyclicGapSeq_def (n : ℕ) : almostCyclicGapSeq n =
    (List.range' (almostCyclicGapW n + 1) (n - almostCyclicGapW n)).reverse ++
      (List.range' 1 (almostCyclicGapW n - 1)).reverse := by rfl

@[simp, grind =] theorem length_almostCyclicGapSeq (n : ℕ) (hn : 2 ≤ n) :
    (almostCyclicGapSeq n).length = n - 1 := by
  have hw := almostCyclicGapW_bounds hn
  simp only [almostCyclicGapSeq, List.length_append, List.length_reverse, List.length_range']
  omega

/-- Piecewise closed formula for the `j`-th entry (`0`-indexed) of `almostCyclicGapSeq n`. -/
theorem getElem_almostCyclicGapSeq {n j : ℕ} (hn : 2 ≤ n)
    (hj : j < (almostCyclicGapSeq n).length) :
    (almostCyclicGapSeq n)[j] = if j < n - almostCyclicGapW n then n - j else n - 1 - j := by
  have hw := almostCyclicGapW_bounds hn
  have hj' : j < n - 1 := by rwa [length_almostCyclicGapSeq n hn] at hj
  revert hj; rw [almostCyclicGapSeq_def]; intro hj
  have hlen1' :
      (List.range' (almostCyclicGapW n + 1) (n - almostCyclicGapW n)).reverse.length =
        n - almostCyclicGapW n := by simp
  by_cases hlt : j < n - almostCyclicGapW n
  · have hlen1 : j <
        (List.range' (almostCyclicGapW n + 1) (n - almostCyclicGapW n)).reverse.length := by
      rw [hlen1']; omega
    rw [List.getElem_append_left hlen1, List.getElem_reverse, List.getElem_range']
    simp only [hlt, ↓reduceIte, List.length_range']; omega
  · have hlen1 :
        (List.range' (almostCyclicGapW n + 1) (n - almostCyclicGapW n)).reverse.length ≤ j := by
      rw [hlen1']; omega
    rw [List.getElem_append_right hlen1, List.getElem_reverse, List.getElem_range']
    simp only [hlt, ↓reduceIte, List.length_range', hlen1']; omega

/-- Prepending `w = almostCyclicGapW n` to `almostCyclicGapSeq n` gives a permutation of
`[1, …, n]`. -/
theorem cons_almostCyclicGapSeq_perm_range' {n : ℕ} (hn : 2 ≤ n) :
    (almostCyclicGapW n :: almostCyclicGapSeq n).Perm (List.range' 1 n) := by
  have hw := almostCyclicGapW_bounds hn
  set w := almostCyclicGapW n
  have h1 : (((List.range' (w + 1) (n - w)).reverse ++ (List.range' 1 (w - 1)).reverse)).Perm
      (List.range' 1 (w - 1) ++ List.range' (w + 1) (n - w)) :=
    (List.perm_append_comm).trans
      ((List.reverse_perm _).append (List.reverse_perm _))
  have h2 : (w :: (List.range' 1 (w - 1) ++ List.range' (w + 1) (n - w))).Perm
      (List.range' 1 (w - 1) ++ (w :: List.range' (w + 1) (n - w))) :=
    List.perm_middle.symm
  have hsplit : List.range' 1 n =
      List.range' 1 (w - 1) ++ (w :: List.range' (w + 1) (n - w)) := by
    have h1' : List.range' 1 n = List.range' 1 ((w - 1) + (n - (w - 1))) := by congr 1; omega
    rw [h1', ← List.range'_append]
    have h2' : List.range' (1 + 1 * (w - 1)) (n - (w - 1)) =
        w :: List.range' (w + 1) (n - w) := by
      rw [show 1 + 1 * (w - 1) = w by omega, show n - (w - 1) = (n - w) + 1 by omega,
        List.range'_succ]
    rw [h2']
  rw [almostCyclicGapSeq_def, hsplit]
  exact (h1.cons w).trans h2

/-- `almostCyclicGapSeq n` is strictly decreasing. -/
theorem sortedGT_almostCyclicGapSeq {n : ℕ} (hn : 2 ≤ n) : (almostCyclicGapSeq n).SortedGT := by
  refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).sortedGT
  rw [getElem_almostCyclicGapSeq hn hi, getElem_almostCyclicGapSeq hn hj]
  rw [length_almostCyclicGapSeq n hn] at hi hj
  split_ifs <;> omega

/-- Explicit `0`-indexed vertex order along the directed path of `(t) ⊕ L'(n)` in `{0, …, n - 1}`,
omitting the unique self-loop at `n / 2` (1-indexed `⌊n / 2⌋ + 1`). -/
def almostCyclicPathIdx (n i : ℕ) : ℕ :=
  if n % 2 = 0 then
    if i % 2 = 0 then n / 2 - 1 - i / 2 else n / 2 + 1 + i / 2
  else
    if i % 2 = 0 then n / 2 + 1 + i / 2 else n / 2 - 1 - i / 2

theorem almostCyclicPathIdx_lt {n i : ℕ} (hn : 2 ≤ n) (hi : i < n - 1) :
    almostCyclicPathIdx n i < n := by
  dsimp only [almostCyclicPathIdx]; split_ifs <;> omega

theorem almostCyclicPathIdx_ne_half {n : ℕ} (i : ℕ) (hn : 2 ≤ n) :
    almostCyclicPathIdx n i ≠ n / 2 := by
  dsimp only [almostCyclicPathIdx]; split_ifs <;> omega

theorem almostCyclicPathIdx_zero {n : ℕ} (hn : 2 ≤ n) :
    almostCyclicPathIdx n 0 = almostCyclicGapW n - 1 := by
  dsimp only [almostCyclicPathIdx, almostCyclicGapW]; split_ifs <;> omega

theorem almostCyclicPathIdx_last {n : ℕ} (hn : 2 ≤ n) :
    almostCyclicPathIdx n (n - 2) = 0 := by
  dsimp only [almostCyclicPathIdx]; split_ifs <;> omega

theorem almostCyclicPathIdx_injective {n : ℕ} (hn : 2 ≤ n) {i j : ℕ}
    (hi : i < n - 1) (hj : j < n - 1)
    (heq : almostCyclicPathIdx n i = almostCyclicPathIdx n j) : i = j := by
  dsimp only [almostCyclicPathIdx] at heq
  by_cases hpar : n % 2 = 0 <;> simp only [hpar, ↓reduceIte] at heq <;> split_ifs at heq <;> omega

/-- **Almost Cyclic Path P1**: in `(t) ⊕ L'(n)` (`n ≥ 2`), index `n / 2` (1-indexed
`⌊n / 2⌋ + 1`) is a self-loop, and `almostCyclicPathIdx n` traverses all remaining `n - 1`
indices as a single directed path from `w` to `1`. -/
theorem almostCyclicGapSeq_fixed_and_path (t : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    let w := t :: almostCyclicGapSeq n
    (∃ hfix : n / 2 < w.length, w[n / 2]'hfix = n / 2 + 1) ∧
      ∀ (i : ℕ) (hi : i + 1 < n - 1),
        w[almostCyclicPathIdx n i]'(by
          simp only [w, List.length_cons, length_almostCyclicGapSeq n hn]
          have := almostCyclicPathIdx_lt hn (by omega : i < n - 1); omega) =
          almostCyclicPathIdx n (i + 1) + 1 := by
  intro w
  have hwlen : w.length = n := by simp [w, length_almostCyclicGapSeq n hn]; omega
  refine ⟨⟨by omega, ?_⟩, fun i hi ↦ ?_⟩
  · have hpos : 0 < n / 2 := by omega
    rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, hm⟩
    have hm_lt : m < (almostCyclicGapSeq n).length := by
      rw [length_almostCyclicGapSeq n hn]; omega
    calc w[n / 2]'(by omega)
        = (t :: almostCyclicGapSeq n)[m + 1]'(by simp [length_almostCyclicGapSeq n hn]; omega) := by
          dsimp only [w]; congr 1
      _ = (almostCyclicGapSeq n)[m]'hm_lt := List.getElem_cons_succ t _ m _
      _ = n / 2 + 1 := by
          rw [getElem_almostCyclicGapSeq hn hm_lt, almostCyclicGapW_def]
          split_ifs <;> omega
  · have hne := almostCyclicPathIdx_ne_half i hn
    have hlt := almostCyclicPathIdx_lt hn (by omega : i < n - 1)
    have hpos : 0 < almostCyclicPathIdx n i := by
      dsimp only [almostCyclicPathIdx] at hne ⊢; split_ifs at hne ⊢ <;> omega
    rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, hm⟩
    have hm_lt : m < (almostCyclicGapSeq n).length := by
      rw [length_almostCyclicGapSeq n hn]; omega
    have hget_w : w[almostCyclicPathIdx n i]'(by
        simp only [w, List.length_cons, length_almostCyclicGapSeq n hn]; omega) =
        (almostCyclicGapSeq n)[m]'hm_lt := by
      calc w[almostCyclicPathIdx n i]'(by
          simp only [w, List.length_cons, length_almostCyclicGapSeq n hn]; omega)
          = (t :: almostCyclicGapSeq n)[m + 1]'(by
              simp [length_almostCyclicGapSeq n hn]; omega) := by
            dsimp only [w]; congr 1
        _ = (almostCyclicGapSeq n)[m]'hm_lt := List.getElem_cons_succ t _ m _
    rw [hget_w, getElem_almostCyclicGapSeq hn hm_lt, almostCyclicGapW_def]
    have hm_eq : m + 1 = almostCyclicPathIdx n i := hm.symm
    dsimp only [almostCyclicPathIdx] at hm_eq ⊢
    by_cases hpar : n % 2 = 0 <;> simp only [hpar, ↓reduceIte] at hm_eq ⊢ <;>
      split_ifs at hm_eq ⊢ <;> omega

/-- Concrete benchmark on `(5) ⊕ L'(7) = [5, 7, 6, 4, 3, 2, 1]`. -/
theorem almostCyclicGapSeq_seven_example :
    5 :: almostCyclicGapSeq 7 = [5, 7, 6, 4, 3, 2, 1] := by decide

/-! ### The `k`-column splicing operator `A(σ, k)` -/

/-- The 1-indexed one-line word of `A(σ, k)`: replace `n` in `σ` with `n + ⌈k / 2⌉` and append
`I^n(L(k)) ⊕ (n)`. -/
def kAddWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : List ℕ :=
  ((oneLineWord σ).map fun x ↦ if x = n then n + (k + 1) / 2 else x) ++
    shiftSeq n (descGapSeq k) ++ [n]

/-- Explicit concatenation formula for `kAddWord`. -/
theorem kAddWord_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : kAddWord σ k =
    ((oneLineWord σ).map fun x ↦ if x = n then n + (k + 1) / 2 else x) ++
      shiftSeq n (descGapSeq k) ++ [n] := by rfl

@[simp, grind =] theorem length_kAddWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
    (kAddWord σ k).length = n + k := by
  simp [kAddWord, length_descGapSeq k hk]; omega

/-- For `1 ≤ n`, `σ : Equiv.Perm (Fin n)`, and `1 ≤ k`, `kAddWord σ k` is a permutation of
`[1, …, n + k]`. -/
theorem kAddWord_perm_range' {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
    (kAddWord σ k).Perm (List.range' 1 (n + k)) := by
  let f : ℕ → ℕ := fun x ↦ if x = n then n + (k + 1) / 2 else x
  have hsplit_n : List.range' 1 n = List.range' 1 (n - 1) ++ [n] := by
    have h1' : List.range' 1 n = List.range' 1 ((n - 1) + 1) := by congr 1; omega
    rw [h1', ← List.range'_append]
    simp only [List.range'_one, List.append_cancel_left_eq, List.cons.injEq, and_true]
    omega
  have hprefix : ((oneLineWord σ).map f).Perm (List.range' 1 (n - 1) ++ [n + (k + 1) / 2]) := by
    have h1 := (oneLineWord_perm_range' σ).map f
    have hmap1 : (List.range' 1 (n - 1)).map f = List.range' 1 (n - 1) := by
      refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_range', f]
      simp only [List.length_range'] at hi₂
      rw [ite_eq_right (by omega)]
    rw [hsplit_n, List.map_append, hmap1] at h1
    simpa [f] using h1
  have htail : ((n + (k + 1) / 2) :: shiftSeq n (descGapSeq k)).Perm (List.range' (n + 1) k) := by
    have hmap := (cons_descGapSeq_perm_range' hk).map (· + n)
    have hr : (List.range' 1 k).map (· + n) = List.range' (n + 1) k :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp; omega
    have hmid' : (k + 1) / 2 + n = n + (k + 1) / 2 := Nat.add_comm _ _
    simpa only [shiftSeq_def, List.map_cons, hr, hmid'] using hmap
  have hcomb : (kAddWord σ k).Perm
      ((List.range' 1 (n - 1) ++ [n + (k + 1) / 2]) ++ (shiftSeq n (descGapSeq k) ++ [n])) := by
    rw [kAddWord_def, List.append_assoc]
    exact hprefix.append (List.Perm.refl _)
  have hmid_perm : ((List.range' 1 (n - 1) ++ [n + (k + 1) / 2]) ++
      (shiftSeq n (descGapSeq k) ++ [n])).Perm
      ((List.range' 1 (n - 1) ++ [n]) ++
        ((n + (k + 1) / 2) :: shiftSeq n (descGapSeq k))) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine List.Perm.append_left _ ?_
    exact (List.Perm.cons _ (List.perm_append_comm)).trans List.perm_middle.symm
  have hrange : List.range' 1 (n + k) =
      (List.range' 1 (n - 1) ++ [n]) ++ List.range' (n + 1) k := by
    rw [← List.range'_append, ← hsplit_n, show 1 + 1 * n = n + 1 by omega]
  rw [hrange]
  exact hcomb.trans (hmid_perm.trans (List.Perm.append_left _ htail))

/-- Bundled permutation `A(σ, k) : Equiv.Perm (Fin (n + k))` for `1 ≤ n` and `1 ≤ k`. -/
def kAddPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
    Equiv.Perm (Fin (n + k)) :=
  ofOneLineWord (kAddWord σ k) (kAddWord_perm_range' hn σ k hk)

@[simp] theorem oneLineWord_kAddPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : 1 ≤ k) : oneLineWord (kAddPerm hn σ k hk) = kAddWord σ k :=
  oneLineWord_ofOneLineWord _ _

/-- Action of `kAddPerm` on prefix indices `i < n`. -/
theorem kAddPerm_apply_lt {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 1 ≤ k)
    (i : Fin n) :
    (kAddPerm hn σ k hk ⟨i.val, by omega⟩).val =
      if (σ i).val + 1 = n then n + (k + 1) / 2 - 1 else (σ i).val := by
  have hval := val_ofOneLineWord (kAddWord σ k) (kAddWord_perm_range' hn σ k hk) ⟨i.val, by omega⟩
  have hlen1 : i.val < ((oneLineWord σ).map
      fun x ↦ if x = n then n + (k + 1) / 2 else x).length := by simp
  have hlen12 : i.val < (((oneLineWord σ).map
      fun x ↦ if x = n then n + (k + 1) / 2 else x) ++ shiftSeq n (descGapSeq k)).length := by
    simp; omega
  have hget : (kAddWord σ k)[i.val]'(by rw [length_kAddWord σ k hk]; omega) =
      if (σ i).val + 1 = n then n + (k + 1) / 2 else (σ i).val + 1 := by
    calc (kAddWord σ k)[i.val]'(by rw [length_kAddWord σ k hk]; omega)
        = (((oneLineWord σ).map (fun x ↦ if x = n then n + (k + 1) / 2 else x) ++
            shiftSeq n (descGapSeq k)) ++ [n])[i.val]'(by
              rw [← kAddWord_def, length_kAddWord σ k hk]; omega) := rfl
      _ = ((oneLineWord σ).map (fun x ↦ if x = n then n + (k + 1) / 2 else x) ++
            shiftSeq n (descGapSeq k))[i.val]'hlen12 := List.getElem_append_left hlen12
      _ = ((oneLineWord σ).map
            (fun x ↦ if x = n then n + (k + 1) / 2 else x))[i.val]'hlen1 :=
            List.getElem_append_left hlen1
      _ = if (σ i).val + 1 = n then n + (k + 1) / 2 else (σ i).val + 1 := by
            rw [List.getElem_map, getElem_oneLineWord]
  dsimp only [kAddPerm]; rw [hval, hget]
  split_ifs with h <;> omega

/-- Action of `kAddPerm` on middle path indices `n + j` (`0 ≤ j < k - 1`). -/
theorem kAddPerm_apply_mid {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 2 ≤ k)
    {j : ℕ} (hj : j < k - 1) :
    (kAddPerm hn σ k (by omega) ⟨n + j, by omega⟩).val = n + (descGapSeq k)[j]'(by
      rw [length_descGapSeq k (by omega)]; exact hj) - 1 := by
  have hval := val_ofOneLineWord (kAddWord σ k)
    (kAddWord_perm_range' hn σ k (by omega)) ⟨n + j, by omega⟩
  have hlen1 : ((oneLineWord σ).map
      fun x ↦ if x = n then n + (k + 1) / 2 else x).length ≤ n + j := by simp
  have hlen12 : n + j < (((oneLineWord σ).map
      fun x ↦ if x = n then n + (k + 1) / 2 else x) ++ shiftSeq n (descGapSeq k)).length := by
    simp [length_descGapSeq k (by omega)]; omega
  have hget : (kAddWord σ k)[n + j]'(by rw [length_kAddWord σ k (by omega)]; omega) =
      (descGapSeq k)[j]'(by rw [length_descGapSeq k (by omega)]; exact hj) + n := by
    calc (kAddWord σ k)[n + j]'(by rw [length_kAddWord σ k (by omega)]; omega)
        = (((oneLineWord σ).map (fun x ↦ if x = n then n + (k + 1) / 2 else x) ++
            shiftSeq n (descGapSeq k)) ++ [n])[n + j]'(by
              rw [← kAddWord_def, length_kAddWord σ k (by omega)]; omega) := rfl
      _ = ((oneLineWord σ).map (fun x ↦ if x = n then n + (k + 1) / 2 else x) ++
            shiftSeq n (descGapSeq k))[n + j]'hlen12 := List.getElem_append_left hlen12
      _ = (shiftSeq n (descGapSeq k))[n + j - ((oneLineWord σ).map
            fun x ↦ if x = n then n + (k + 1) / 2 else x).length]'(by
              simp [length_descGapSeq k (by omega)]; omega) :=
            List.getElem_append_right hlen1
      _ = (descGapSeq k)[j]'(by rw [length_descGapSeq k (by omega)]; exact hj) + n := by
            simp [getElem_shiftSeq]
  dsimp only [kAddPerm]; rw [hval, hget]; omega

/-- Action of `kAddPerm` on the final index `n + k - 1`, sending it to `n - 1`. -/
theorem kAddPerm_apply_last {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
    (kAddPerm hn σ k hk ⟨n + k - 1, by omega⟩).val = n - 1 := by
  have hval := val_ofOneLineWord (kAddWord σ k)
    (kAddWord_perm_range' hn σ k hk) ⟨n + k - 1, by omega⟩
  have hlen12 : (((oneLineWord σ).map
      fun x ↦ if x = n then n + (k + 1) / 2 else x) ++ shiftSeq n (descGapSeq k)).length ≤
      n + k - 1 := by
    simp [length_descGapSeq k hk]; omega
  have hget : (kAddWord σ k)[n + k - 1]'(by rw [length_kAddWord σ k hk]; omega) = n := by
    calc (kAddWord σ k)[n + k - 1]'(by rw [length_kAddWord σ k hk]; omega)
        = (((oneLineWord σ).map (fun x ↦ if x = n then n + (k + 1) / 2 else x) ++
            shiftSeq n (descGapSeq k)) ++ [n])[n + k - 1]'(by
              rw [← kAddWord_def, length_kAddWord σ k hk]; omega) := rfl
      _ = [n][n + k - 1 - (((oneLineWord σ).map
            fun x ↦ if x = n then n + (k + 1) / 2 else x) ++
            shiftSeq n (descGapSeq k)).length]'(by
              simp [length_descGapSeq k hk]; omega) :=
            List.getElem_append_right hlen12
      _ = n := by simp
  dsimp only [kAddPerm]; rw [hval, hget]

private theorem zpow_mod_orderOf {α : Type*} (τ : Equiv.Perm α) (x : α) {d : ℕ} (hd : 1 ≤ d)
    (hord : orderOf τ = d) (z : ℤ) : ∃ r : ℕ, r < d ∧ (τ ^ r) x = (τ ^ z) x := by
  let r : ℕ := (z % (d : ℤ)).toNat
  have hr_nonneg : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (by positivity)
  have hr_lt : z % (d : ℤ) < d := Int.emod_lt_of_pos z (by positivity)
  have hr_coe : (r : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg hr_nonneg
  refine ⟨r, by omega, ?_⟩
  have hz : z = (d : ℤ) * (z / (d : ℤ)) + (r : ℤ) := by
    rw [hr_coe]; exact (Int.mul_ediv_add_emod z d).symm
  have hpow_d : (τ ^ d : Equiv.Perm α) = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one τ
  conv_rhs =>
    rw [hz, zpow_add, zpow_mul, zpow_natCast, hpow_d, one_zpow, one_mul, zpow_natCast]

private theorem kAddPerm_pow_prefix {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : 1 ≤ k) (a : Fin n) :
    ∀ r : ℕ, (∀ s < r, ((σ ^ (s + 1)) a).val + 1 ≠ n) →
      ((kAddPerm hn σ k hk) ^ r) ⟨a.val, by omega⟩ = ⟨((σ ^ r) a).val, by omega⟩
  | 0, _ => by simp
  | r + 1, hneq => by
    rw [pow_succ', Equiv.Perm.mul_apply,
      kAddPerm_pow_prefix hn σ k hk a r (fun s hs ↦ hneq s (Nat.lt_succ_of_lt hs))]
    apply Fin.ext
    rw [kAddPerm_apply_lt]
    have hcond : (σ ((σ ^ r) a)).val + 1 ≠ n := by
      simpa only [pow_succ', Equiv.Perm.mul_apply] using hneq r (Nat.lt_succ_self r)
    rw [ite_eq_right hcond]
    simp [pow_succ', Equiv.Perm.mul_apply]

private theorem kAddPerm_pow_mid {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : 2 ≤ k) :
    ∀ (i : ℕ) (hi : i < k - 1),
      ((kAddPerm hn σ k (by omega)) ^ i) ⟨n + (k + 1) / 2 - 1, by omega⟩ =
        ⟨n + descGapPathIdx k i, by have := descGapPathIdx_lt hk hi; omega⟩
  | 0, hi => by
    apply Fin.ext
    simp only [pow_zero, Equiv.Perm.one_apply, descGapPathIdx_zero hk]
    omega
  | i + 1, hi => by
    rw [pow_succ', Equiv.Perm.mul_apply, kAddPerm_pow_mid hn σ k hk i (by omega)]
    apply Fin.ext
    rw [kAddPerm_apply_mid hn σ k hk (descGapPathIdx_lt hk (by omega)), descGapSeq_step hk hi]
    dsimp only; omega

/-- **Shifted path in `A(σ, k)`**: for `1 ≤ n`, `σ : Equiv.Perm (Fin n)`, and `2 ≤ k`, the
suffix `[n + 1, n + k]` of `kAddWord σ k` forms a shifted path. -/
theorem isShiftedPath_kAddWord {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : 2 ≤ k) : IsShiftedPath (kAddWord σ k) (n + 1) (n + k) := by
  rw [isShiftedPath_iff]
  refine ⟨by omega, by omega, by rw [length_kAddWord σ k (by omega)], ?_⟩
  let f : Set.Icc (n + 1) (n + k) → Set.Icc (n + 1) (n + k) := fun i ↦
    if hi : i.val < n + k then
      ⟨n + 1 + descGapPathIdx k (i.val - (n + 1)), by
        have := i.2.1
        have := descGapPathIdx_lt hk (by omega : i.val - (n + 1) < k - 1)
        exact ⟨by omega, by omega⟩⟩
    else ⟨n + k, ⟨by omega, le_rfl⟩⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have ha1 := a.2.1; have ha2 := a.2.2; have hb1 := b.2.1; have hb2 := b.2.2
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · have hval : descGapPathIdx k (a.val - (n + 1)) = descGapPathIdx k (b.val - (n + 1)) := by
        have := congrArg Subtype.val hab; dsimp only at this; omega
      have hidx : (⟨a.val - (n + 1), by omega⟩ : Fin (k - 1)) = ⟨b.val - (n + 1), by omega⟩ :=
        descGapPathIdx_injective hk (Fin.ext (by dsimp only; exact hval))
      have := congrArg Fin.val hidx; dsimp only at this; exact Subtype.ext (by omega)
    · have hval := congrArg Subtype.val hab; dsimp only at hval
      have := descGapPathIdx_lt hk (by omega : a.val - (n + 1) < k - 1); omega
    · have hval := congrArg Subtype.val hab; dsimp only at hval
      have := descGapPathIdx_lt hk (by omega : b.val - (n + 1) < k - 1); omega
    · exact Subtype.ext (by omega)
  let π : Equiv.Perm (Set.Icc (n + 1) (n + k)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨π, fun i hℓ hr ↦ ?_⟩
  have hπi : (π ⟨i, ⟨hℓ, hr.le⟩⟩).val = n + 1 + descGapPathIdx k (i - (n + 1)) := by
    simp only [π, Equiv.ofBijective_apply, f, hr, ↓reduceDIte]
  have hj_lt : descGapPathIdx k (i - (n + 1)) < k - 1 := descGapPathIdx_lt hk (by omega)
  have hval := kAddPerm_apply_mid hn σ k hk (j := descGapPathIdx k (i - (n + 1))) hj_lt
  have hval' := val_ofOneLineWord_apply (kAddWord σ k) (kAddWord_perm_range' hn σ k (by omega))
    ⟨n + descGapPathIdx k (i - (n + 1)), by omega⟩
  dsimp only [kAddPerm] at hval hval'
  have hidx_eq : (π ⟨i, ⟨hℓ, hr.le⟩⟩).val - 1 = n + descGapPathIdx k (i - (n + 1)) := by
    rw [hπi]; omega
  have hcongr : (kAddWord σ k)[(π ⟨i, ⟨hℓ, hr.le⟩⟩).val - 1]'(by
      have := (π ⟨i, ⟨hℓ, hr.le⟩⟩).2.2
      rw [length_kAddWord σ k (by omega)]; omega) =
      (kAddWord σ k)[n + descGapPathIdx k (i - (n + 1))]'(by
        rw [length_kAddWord σ k (by omega)]; omega) := by congr 1
  rw [hcongr]
  have hw_eq : (kAddWord σ k)[n + descGapPathIdx k (i - (n + 1))]'(by
      rw [length_kAddWord σ k (by omega)]; omega) =
      n + (descGapSeq k)[descGapPathIdx k (i - (n + 1))]'(by
        rw [length_descGapSeq k (by omega)]; exact hj_lt) := by omega
  rw [hw_eq]
  by_cases hi1 : i + 1 < n + k
  · have hπi1 : (π ⟨i + 1, ⟨by omega, by omega⟩⟩).val =
        n + 1 + descGapPathIdx k (i + 1 - (n + 1)) := by
      simp only [π, Equiv.ofBijective_apply, f, hi1, ↓reduceDIte]
    rw [hπi1, descGapSeq_step hk (by omega : i - (n + 1) + 1 < k - 1),
      show i + 1 - (n + 1) = i - (n + 1) + 1 by omega]
    omega
  · have hi_last : i - (n + 1) = k - 2 := by omega
    have hπi1 : (π ⟨i + 1, ⟨by omega, by omega⟩⟩).val = n + k := by
      simp only [π, Equiv.ofBijective_apply, f, hi1, ↓reduceDIte]
    have h0_idx : descGapPathIdx k (i - (n + 1)) = 0 := by
      rw [hi_last, descGapPathIdx_last hk]
    have hget0 : (descGapSeq k)[descGapPathIdx k (i - (n + 1))]'(by
        rw [length_descGapSeq k (by omega)]; exact hj_lt) =
        (descGapSeq k)[0]'(by rw [length_descGapSeq k (by omega)]; omega) := by congr 1
    rw [hπi1, hget0,
      getElem_descGapSeq (by omega) (by rw [length_descGapSeq k (by omega)]; omega),
      ite_eq_left (by omega : 0 < k / 2)]
    omega

/-- **K-Add Construction validity (cyclicity)**: if `σ : Equiv.Perm (Fin n)` (`1 ≤ n`) is cyclic
and `1 ≤ k`, then `kAddPerm hn σ k hk` is cyclic. -/
theorem isCyclicPerm_kAddPerm {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : IsCyclicPerm σ) (k : ℕ) (hk : 1 ≤ k) :
    IsCyclicPerm (kAddPerm hn σ k hk) := by
  let τ := kAddPerm hn σ k hk
  change IsCyclicPerm τ
  let x₀ : Fin (n + k) := ⟨n - 1, by omega⟩
  have hmove : τ x₀ ≠ x₀ := by
    intro hfix
    have hval := congrArg Fin.val hfix
    have hklt := kAddPerm_apply_lt hn σ k hk ⟨n - 1, by omega⟩
    have hx₀ : (⟨n - 1, by omega⟩ : Fin (n + k)) = x₀ := rfl
    dsimp only [τ] at hval; rw [← hx₀, hklt] at hval
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have h0 : (σ ⟨1 - 1, by omega⟩).val + 1 = 1 := by omega
      rw [ite_eq_left h0] at hval; dsimp only [x₀] at hval; omega
    · obtain ⟨hcyc, hsupp⟩ := (isCyclicPerm_iff_isCycle_and_card_support hn2 σ).mp hσ
      have huniv : σ.support = Finset.univ :=
        Finset.eq_univ_of_card _ (hsupp.trans (Fintype.card_fin n).symm)
      have hne_last : (σ ⟨n - 1, by omega⟩).val + 1 ≠ n := by
        intro heq
        have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ σ.support := by
          rw [huniv]; exact Finset.mem_univ _
        exact Equiv.Perm.mem_support.mp hmem (Fin.ext (by dsimp; omega))
      rw [ite_eq_right hne_last] at hval; dsimp only [x₀] at hval; omega
  have hreach_n : (τ ^ n) x₀ = ⟨n + (k + 1) / 2 - 1, by omega⟩ := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · apply Fin.ext
      have hklt := kAddPerm_apply_lt hn σ k hk ⟨0, by omega⟩
      have hx₀ : x₀ = ⟨0, by omega⟩ := rfl
      have h0 : (σ ⟨0, by omega⟩).val + 1 = 1 := by omega
      dsimp only [τ]; rw [pow_one, hx₀, hklt, ite_eq_left h0]
    · obtain ⟨hcyc, hsupp⟩ := (isCyclicPerm_iff_isCycle_and_card_support hn2 σ).mp hσ
      have hord : orderOf σ = n := by rw [hcyc.orderOf, hsupp]
      have huniv : σ.support = Finset.univ :=
        Finset.eq_univ_of_card _ (hsupp.trans (Fintype.card_fin n).symm)
      have hneq_prev : ∀ s < n - 1, ((σ ^ (s + 1)) ⟨n - 1, by omega⟩).val + 1 ≠ n := by
        intro s hs heq
        have hfix_s : (σ ^ (s + 1)) ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hpow_one : σ ^ (s + 1) = 1 := Equiv.ext fun y ↦ by
          have hx_supp : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ :=
            Equiv.Perm.mem_support.mp (by rw [huniv]; exact Finset.mem_univ _)
          have hy_supp : σ y ≠ y :=
            Equiv.Perm.mem_support.mp (by rw [huniv]; exact Finset.mem_univ _)
          obtain ⟨z, hz⟩ := hcyc.sameCycle hx_supp hy_supp
          rw [← hz, ← zpow_natCast σ (s + 1), ← Equiv.Perm.mul_apply, ← zpow_add,
            add_comm ((s + 1 : ℕ) : ℤ) z, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hfix_s,
            Equiv.Perm.one_apply]
        have hdvd : n ∣ s + 1 := hord ▸ orderOf_dvd_of_pow_eq_one hpow_one
        exact absurd (Nat.le_of_dvd (Nat.succ_pos s) hdvd) (by omega)
      have h_n1 : (τ ^ (n - 1)) x₀ = ⟨((σ ^ (n - 1)) ⟨n - 1, by omega⟩).val, by omega⟩ :=
        kAddPerm_pow_prefix hn σ k hk ⟨n - 1, by omega⟩ (n - 1) hneq_prev
      have hlast_step : σ ((σ ^ (n - 1)) ⟨n - 1, by omega⟩) = ⟨n - 1, by omega⟩ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show n - 1 + 1 = n by omega]
        have hpow_n : σ ^ n = 1 := by simpa only [← hord] using pow_orderOf_eq_one σ
        rw [hpow_n, Equiv.Perm.one_apply]
      have hsplit_n : (τ ^ n) x₀ = τ ((τ ^ (n - 1)) x₀) := by
        have heq_n : n = (n - 1) + 1 := by omega
        calc (τ ^ n) x₀ = (τ ^ ((n - 1) + 1)) x₀ := by rw [← heq_n]
          _ = τ ((τ ^ (n - 1)) x₀) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hsplit_n, h_n1]
      apply Fin.ext
      have hklt := kAddPerm_apply_lt hn σ k hk ((σ ^ (n - 1)) ⟨n - 1, by omega⟩)
      dsimp only [τ]; rw [hklt]
      have hcond : (σ ((σ ^ (n - 1)) ⟨n - 1, by omega⟩)).val + 1 = n := by
        have := congrArg Fin.val hlast_step; dsimp only at this; omega
      rw [ite_eq_left hcond]
  have horbit : ∀ y : Fin (n + k), ∃ m : ℕ, (τ ^ m) x₀ = y := by
    intro y
    by_cases hy : y.val < n
    · rcases eq_or_lt_of_le hn with rfl | hn2
      · exact ⟨0, Fin.ext (by simp only [pow_zero, Equiv.Perm.one_apply, x₀]; omega)⟩
      · obtain ⟨hcyc, hsupp⟩ := (isCyclicPerm_iff_isCycle_and_card_support hn2 σ).mp hσ
        have hord : orderOf σ = n := by rw [hcyc.orderOf, hsupp]
        have huniv : σ.support = Finset.univ :=
          Finset.eq_univ_of_card _ (hsupp.trans (Fintype.card_fin n).symm)
        have hx_supp : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ :=
          Equiv.Perm.mem_support.mp (by rw [huniv]; exact Finset.mem_univ _)
        have hy_supp : σ ⟨y.val, hy⟩ ≠ ⟨y.val, hy⟩ :=
          Equiv.Perm.mem_support.mp (by rw [huniv]; exact Finset.mem_univ _)
        obtain ⟨z, hz⟩ := hcyc.sameCycle hx_supp hy_supp
        obtain ⟨r, _, hr_eq⟩ := zpow_mod_orderOf σ ⟨n - 1, by omega⟩ (by omega) hord z
        have hex : ∃ s : ℕ, (σ ^ s) ⟨n - 1, by omega⟩ = ⟨y.val, hy⟩ := ⟨r, hr_eq.trans hz⟩
        classical
        let r₀ := Nat.find hex
        have hr₀_eq : (σ ^ r₀) ⟨n - 1, by omega⟩ = ⟨y.val, hy⟩ := Nat.find_spec hex
        refine ⟨r₀, ?_⟩
        have hno_hit : ∀ s < r₀, ((σ ^ (s + 1)) ⟨n - 1, by omega⟩).val + 1 ≠ n := by
          intro s hs heq
          have hfix_s : (σ ^ (s + 1)) ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hsub_eq : (σ ^ (r₀ - (s + 1))) ⟨n - 1, by omega⟩ = ⟨y.val, hy⟩ := by
            conv_lhs => rw [← hfix_s]
            rw [← Equiv.Perm.mul_apply, ← pow_add, show r₀ - (s + 1) + (s + 1) = r₀ by omega,
              hr₀_eq]
          exact Nat.find_min hex (show r₀ - (s + 1) < r₀ by omega) hsub_eq
        refine (kAddPerm_pow_prefix hn σ k hk ⟨n - 1, by omega⟩ r₀ hno_hit).trans ?_
        exact Fin.ext (by simp [hr₀_eq])
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · refine ⟨n, ?_⟩
        rw [hreach_n]; apply Fin.ext; dsimp only; omega
      · by_cases hlast : y.val = n + k - 1
        · refine ⟨n + (k - 1), ?_⟩
          have hstep : (τ ^ (n + (k - 1))) x₀ = τ ((τ ^ (k - 2)) ((τ ^ n) x₀)) := by
            rw [show n + (k - 1) = 1 + (k - 2) + n by omega, pow_add, pow_add, pow_one,
              Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          have hz0 : (τ ^ (k - 2)) ((τ ^ n) x₀) = ⟨n + 0, by omega⟩ := by
            rw [hreach_n, kAddPerm_pow_mid hn σ k hk2 (k - 2) (by omega)]
            exact Fin.ext (by simp [descGapPathIdx_last hk2])
          rw [hstep, hz0]
          apply Fin.ext
          dsimp only [τ]
          rw [kAddPerm_apply_mid hn σ k hk2 (j := 0) (by omega),
            getElem_descGapSeq (by omega) (by rw [length_descGapSeq k (by omega)]; omega),
            ite_eq_left (by omega : 0 < k / 2), Nat.sub_zero]
          omega
        · obtain ⟨i, hi⟩ := (descGapPathPerm hk2).surjective ⟨y.val - n, by omega⟩
          refine ⟨n + i.val, ?_⟩
          rw [add_comm n i.val, pow_add, Equiv.Perm.mul_apply, hreach_n,
            kAddPerm_pow_mid hn σ k hk2 i.val i.isLt]
          apply Fin.ext
          have hival : descGapPathIdx k i.val = y.val - n := by
            simpa only [descGapPathPerm_apply] using congrArg Fin.val hi
          dsimp only; omega
  rw [isCyclicPerm_iff_isCycle_and_card_support (by omega : 2 ≤ n + k)]
  refine ⟨⟨x₀, hmove, fun y _ ↦ ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ := horbit y
    exact ⟨m, by rw [zpow_natCast]⟩
  · have huniv : τ.support = Finset.univ := Finset.eq_univ_of_forall fun y ↦
      Equiv.Perm.mem_support.mpr fun hfix ↦ by
        obtain ⟨m, rfl⟩ := horbit y
        apply hmove
        apply (τ ^ m).injective
        rwa [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
    rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- **K-Add Construction validity (almost-cyclic variant)**: if `σ : Equiv.Perm (Fin n)` (`3 ≤ n`)
is almost cyclic and does not fix `n - 1`, then `kAddPerm (by omega) σ k hk` is almost cyclic for
every `1 ≤ k`. -/
theorem isAlmostCyclicPerm_kAddPerm {n : ℕ} (hn : 3 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : IsAlmostCyclicPerm σ) (hne_fix : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩)
    (k : ℕ) (hk : 1 ≤ k) :
    IsAlmostCyclicPerm (kAddPerm (by omega) σ k hk) := by
  let τ := kAddPerm (by omega) σ k hk
  change IsAlmostCyclicPerm τ
  let x₀ : Fin (n + k) := ⟨n - 1, by omega⟩
  obtain ⟨hcyc, hsupp⟩ := (isAlmostCyclicPerm_iff_isCycle_and_card_support hn σ).mp hσ
  have hord : orderOf σ = n - 1 := by rw [hcyc.orderOf, hsupp]
  have hcard_lt : #σ.support < #(Finset.univ : Finset (Fin n)) := by
    rw [hsupp, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨f, _, hf_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hfix_f : σ f = f := Classical.not_not.mp (mt Equiv.Perm.mem_support.mpr hf_notMem)
  have hf_ne_last : f ≠ ⟨n - 1, by omega⟩ := fun h ↦ hne_fix (h ▸ hfix_f)
  have hsupp_eq : σ.support = Finset.univ.erase f := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxf ↦ hf_notMem (hxf ▸ hx), Finset.mem_univ x⟩) ?_
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ, Fintype.card_fin]
  have hτ_fix : τ ⟨f.val, by omega⟩ = ⟨f.val, by omega⟩ := by
    apply Fin.ext
    dsimp only [τ]
    rw [kAddPerm_apply_lt]
    have hcond : (σ f).val + 1 ≠ n := by
      rw [hfix_f]; intro heq; exact hf_ne_last (Fin.ext (by dsimp; omega))
    rw [ite_eq_right hcond, hfix_f]
  have hmove : τ x₀ ≠ x₀ := by
    intro hfix
    have hval := congrArg Fin.val hfix
    have hklt := kAddPerm_apply_lt (by omega) σ k hk ⟨n - 1, by omega⟩
    have hx₀ : (⟨n - 1, by omega⟩ : Fin (n + k)) = x₀ := rfl
    dsimp only [τ] at hval; rw [← hx₀, hklt] at hval
    have hcond : (σ ⟨n - 1, by omega⟩).val + 1 ≠ n := fun heq ↦
      hne_fix (Fin.ext (by dsimp; omega))
    rw [ite_eq_right hcond] at hval
    exact hne_fix (Fin.ext (by dsimp [x₀] at hval ⊢; omega))
  have hpow_f : ∀ t : ℕ, (σ ^ t) f = f := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix_f]
  have hreach_n1 : (τ ^ (n - 1)) x₀ = ⟨n + (k + 1) / 2 - 1, by omega⟩ := by
    have hneq_prev : ∀ s < n - 2, ((σ ^ (s + 1)) ⟨n - 1, by omega⟩).val + 1 ≠ n := by
      intro s hs heq
      have hfix_s : (σ ^ (s + 1)) ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hpow_one : σ ^ (s + 1) = 1 := Equiv.ext fun y ↦ by
        by_cases hyf : y = f
        · subst hyf; exact hpow_f (s + 1)
        · have hy_mem : y ∈ σ.support := by
            rw [hsupp_eq]; exact Finset.mem_erase.mpr ⟨hyf, Finset.mem_univ y⟩
          have hx_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ σ.support := by
            rw [hsupp_eq]; exact Finset.mem_erase.mpr ⟨hf_ne_last.symm, Finset.mem_univ _⟩
          have hy_supp : σ y ≠ y := Equiv.Perm.mem_support.mp hy_mem
          have hx_supp : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ :=
            Equiv.Perm.mem_support.mp hx_mem
          obtain ⟨z, hz⟩ := hcyc.sameCycle hx_supp hy_supp
          rw [← hz, ← zpow_natCast σ (s + 1), ← Equiv.Perm.mul_apply, ← zpow_add,
            add_comm ((s + 1 : ℕ) : ℤ) z, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hfix_s,
            Equiv.Perm.one_apply]
      have hdvd : n - 1 ∣ s + 1 := hord ▸ orderOf_dvd_of_pow_eq_one hpow_one
      exact absurd (Nat.le_of_dvd (Nat.succ_pos s) hdvd) (by omega)
    have h_n2 : (τ ^ (n - 2)) x₀ = ⟨((σ ^ (n - 2)) ⟨n - 1, by omega⟩).val, by omega⟩ :=
      kAddPerm_pow_prefix (by omega) σ k hk ⟨n - 1, by omega⟩ (n - 2) hneq_prev
    have hlast_step : σ ((σ ^ (n - 2)) ⟨n - 1, by omega⟩) = ⟨n - 1, by omega⟩ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show n - 2 + 1 = n - 1 by omega]
      have hpow_n1 : σ ^ (n - 1) = 1 := by simpa only [← hord] using pow_orderOf_eq_one σ
      rw [hpow_n1, Equiv.Perm.one_apply]
    have hsplit_n1 : (τ ^ (n - 1)) x₀ = τ ((τ ^ (n - 2)) x₀) := by
      have heq_n1 : n - 1 = (n - 2) + 1 := by omega
      calc (τ ^ (n - 1)) x₀ = (τ ^ ((n - 2) + 1)) x₀ := by rw [← heq_n1]
        _ = τ ((τ ^ (n - 2)) x₀) := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hsplit_n1, h_n2]
    apply Fin.ext
    have hklt := kAddPerm_apply_lt (by omega) σ k hk ((σ ^ (n - 2)) ⟨n - 1, by omega⟩)
    dsimp only [τ]; rw [hklt]
    have hcond : (σ ((σ ^ (n - 2)) ⟨n - 1, by omega⟩)).val + 1 = n := by
      have := congrArg Fin.val hlast_step; dsimp only at this; omega
    rw [ite_eq_left hcond]
  have horbit : ∀ y : Fin (n + k), y ≠ ⟨f.val, by omega⟩ → ∃ m : ℕ, (τ ^ m) x₀ = y := by
    intro y hyf
    by_cases hy : y.val < n
    · have hy_ne_f : (⟨y.val, hy⟩ : Fin n) ≠ f := fun h ↦
        hyf (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega))
      have hy_mem : (⟨y.val, hy⟩ : Fin n) ∈ σ.support := by
        rw [hsupp_eq]; exact Finset.mem_erase.mpr ⟨hy_ne_f, Finset.mem_univ _⟩
      have hx_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ σ.support := by
        rw [hsupp_eq]; exact Finset.mem_erase.mpr ⟨hf_ne_last.symm, Finset.mem_univ _⟩
      have hy_supp : σ ⟨y.val, hy⟩ ≠ ⟨y.val, hy⟩ := Equiv.Perm.mem_support.mp hy_mem
      have hx_supp : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ :=
        Equiv.Perm.mem_support.mp hx_mem
      obtain ⟨z, hz⟩ := hcyc.sameCycle hx_supp hy_supp
      obtain ⟨r, _, hr_eq⟩ := zpow_mod_orderOf σ ⟨n - 1, by omega⟩ (by omega) hord z
      have hex : ∃ s : ℕ, (σ ^ s) ⟨n - 1, by omega⟩ = ⟨y.val, hy⟩ := ⟨r, hr_eq.trans hz⟩
      classical
      let r₀ := Nat.find hex
      have hr₀_eq : (σ ^ r₀) ⟨n - 1, by omega⟩ = ⟨y.val, hy⟩ := Nat.find_spec hex
      refine ⟨r₀, ?_⟩
      have hno_hit : ∀ s < r₀, ((σ ^ (s + 1)) ⟨n - 1, by omega⟩).val + 1 ≠ n := by
        intro s hs heq
        have hfix_s : (σ ^ (s + 1)) ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hsub_eq : (σ ^ (r₀ - (s + 1))) ⟨n - 1, by omega⟩ = ⟨y.val, hy⟩ := by
          conv_lhs => rw [← hfix_s]
          rw [← Equiv.Perm.mul_apply, ← pow_add, show r₀ - (s + 1) + (s + 1) = r₀ by omega,
            hr₀_eq]
        exact Nat.find_min hex (show r₀ - (s + 1) < r₀ by omega) hsub_eq
      refine (kAddPerm_pow_prefix (by omega) σ k hk ⟨n - 1, by omega⟩ r₀ hno_hit).trans ?_
      exact Fin.ext (by simp [hr₀_eq])
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · refine ⟨n - 1, ?_⟩
        rw [hreach_n1]; apply Fin.ext; dsimp only; omega
      · by_cases hlast : y.val = n + k - 1
        · refine ⟨(n - 1) + (k - 1), ?_⟩
          have hstep : (τ ^ ((n - 1) + (k - 1))) x₀ = τ ((τ ^ (k - 2)) ((τ ^ (n - 1)) x₀)) := by
            rw [show (n - 1) + (k - 1) = 1 + (k - 2) + (n - 1) by omega, pow_add, pow_add,
              pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          have hz0 : (τ ^ (k - 2)) ((τ ^ (n - 1)) x₀) = ⟨n + 0, by omega⟩ := by
            rw [hreach_n1, kAddPerm_pow_mid (by omega) σ k hk2 (k - 2) (by omega)]
            exact Fin.ext (by simp [descGapPathIdx_last hk2])
          rw [hstep, hz0]
          apply Fin.ext
          dsimp only [τ]
          rw [kAddPerm_apply_mid (by omega) σ k hk2 (j := 0) (by omega),
            getElem_descGapSeq (by omega) (by rw [length_descGapSeq k (by omega)]; omega),
            ite_eq_left (by omega : 0 < k / 2), Nat.sub_zero]
          omega
        · obtain ⟨i, hi⟩ := (descGapPathPerm hk2).surjective ⟨y.val - n, by omega⟩
          refine ⟨(n - 1) + i.val, ?_⟩
          rw [add_comm (n - 1) i.val, pow_add, Equiv.Perm.mul_apply, hreach_n1,
            kAddPerm_pow_mid (by omega) σ k hk2 i.val i.isLt]
          apply Fin.ext
          have hival : descGapPathIdx k i.val = y.val - n := by
            simpa only [descGapPathPerm_apply] using congrArg Fin.val hi
          dsimp only; omega
  rw [isAlmostCyclicPerm_iff_isCycle_and_card_support (by omega : 3 ≤ n + k)]
  refine ⟨⟨x₀, hmove, fun y hy ↦ ?_⟩, ?_⟩
  · have hyf : y ≠ ⟨f.val, by omega⟩ := fun h ↦ hy (h ▸ hτ_fix)
    obtain ⟨m, rfl⟩ := horbit y hyf
    exact ⟨m, by rw [zpow_natCast]⟩
  · have hsupp_τ : τ.support = Finset.univ.erase ⟨f.val, by omega⟩ := by
      ext y
      simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hne hyeq; exact hne (hyeq ▸ hτ_fix)
      · intro hyf hfix
        obtain ⟨m, rfl⟩ := horbit y hyf
        apply hmove
        apply (τ ^ m).injective
        rwa [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
    rw [hsupp_τ, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- **K-Add Construction validity (RSK shape)**: for `1 ≤ n`, `σ : Equiv.Perm (Fin n)`, and
`2 ≤ k`, `kAddPerm hn σ k (by omega)` adds `1` to the length of each of the first `k` rows of
`rskShape σ`. -/
theorem rowLens_ofPartition_rskShape_kAddPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : 2 ≤ k) :
    (ofPartition (rskShape (kAddPerm hn σ k (by omega)))).rowLens =
      addRowLens (ofPartition (rskShape σ)).rowLens (List.replicate k 1) := by
  let τ := kAddPerm hn σ k (by omega)
  let f : ℕ → ℕ := fun x ↦ if x = n then n + (k + 1) / 2 else x
  have htake : (oneLineWord τ).take n = (oneLineWord σ).map f := by
    rw [oneLineWord_kAddPerm, kAddWord_def, List.append_assoc, List.take_left' (by simp)]
  have hdrop : (oneLineWord τ).drop n = shiftSeq n (descGapSeq k) ++ [n] := by
    rw [oneLineWord_kAddPerm, kAddWord_def, List.append_assoc, List.drop_left' (by simp)]
  have hdrop_gt : ((oneLineWord τ).drop n).SortedGT := by
    rw [hdrop, List.sortedGT_append]
    refine ⟨?_, List.sortedGT_cons.mpr ⟨by simp, List.sortedGT_nil⟩, fun a ha b hb ↦ ?_⟩
    · rw [shiftSeq_def, List.sortedGT_iff_pairwise, List.pairwise_map]
      exact (sortedGT_descGapSeq k).pairwise.imp fun h ↦ Nat.add_lt_add_right h n
    · rw [List.mem_singleton.mp hb]
      obtain ⟨y, hy, rfl⟩ := mem_shiftSeq_iff.mp ha
      have := (mem_descGapSeq_bounds (by omega) hy).1; omega
  have hfirst_n : (τ ⟨n, by omega⟩).val + 1 = n + k := by
    dsimp only [τ]
    have h0 := kAddPerm_apply_mid hn σ k hk (j := 0) (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, getElem_descGapSeq (by omega) (by rw [length_descGapSeq k (by omega)]; omega)]
    simp only [show 0 < k / 2 by omega, ↓reduceIte, Nat.sub_zero]; omega
  have hcard1 : ((Finset.univ : Finset (Fin (n + k))).filter
      (fun i ↦ i.val < n ∧ n < (τ i).val + 1)).card ≤ 1 := by
    have hsub : ((Finset.univ : Finset (Fin (n + k))).filter
        (fun i ↦ i.val < n ∧ n < (τ i).val + 1)) ⊆
        {⟨(σ.symm ⟨n - 1, by omega⟩).val, by omega⟩} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_singleton]
      have hval := kAddPerm_apply_lt hn σ k (by omega) ⟨i.val, hi.1⟩
      have hi_eq : (⟨i.val, by omega⟩ : Fin (n + k)) = i := rfl
      rw [hi_eq] at hval
      have hgt : n < (kAddPerm hn σ k (by omega) i).val + 1 := hi.2
      by_cases hcond : (σ ⟨i.val, hi.1⟩).val + 1 = n
      · have heq_last : σ ⟨i.val, hi.1⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hsymm := congrArg σ.symm heq_last
        rw [Equiv.symm_apply_apply] at hsymm
        exact Fin.ext (by have := congrArg Fin.val hsymm; dsimp only at this ⊢; exact this)
      · rw [ite_eq_right hcond] at hval
        have hlt_n := (σ ⟨i.val, hi.1⟩).isLt
        omega
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  have htm : IsTailMonotone n k τ :=
    isTailMonotone_iff.mpr ⟨rfl, by omega, hdrop_gt, ⟨by omega, hfirst_n⟩, hcard1⟩
  have hbound : ∀ hlt : n + k - 1 < n + k, n ≤ (τ ⟨n + k - 1, hlt⟩).val + 1 := by
    intro _
    dsimp only [τ]
    rw [kAddPerm_apply_last hn σ k (by omega)]
    omega
  rw [rowLens_ofPartition_rskShape_tailMonotone_replicate htm hbound, htake,
    rowLens_ofPartition_rskShape_eq_oneLineWord]
  congr 1
  refine map_length_robinsonSchensted_fst_map_of_strictMonoOn (oneLineWord σ)
    (s := {x : ℕ | 1 ≤ x ∧ x ≤ n}) ?_ ?_
  · intro x hx y hy hxy
    dsimp only [f]
    have hy_le : y ≤ n := hy.2
    have hx_ne : x ≠ n := by omega
    rw [ite_eq_right hx_ne]
    split_ifs <;> omega
  · intro x hx
    exact (mem_oneLineWord_iff σ).mp hx

end Papers.arxiv_2301_07216

