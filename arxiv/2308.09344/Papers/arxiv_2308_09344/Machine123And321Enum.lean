module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Bao, Giulio Cerbai, Yunseo
   Choi, Katelyn Gan, Owen Zhang, "On a conjecture on pattern-avoiding machines",
   arXiv:2308.09344 (v1), https://arxiv.org/abs/2308.09344. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09344.Machine123And321Swap

/-!
# Enumeration of `Sort_n(123, 321)` and the Equidistribution Conjecture

Formalizes the `inc`-extension characterization, the doubling recurrence and closed-form
enumeration of `Sort_n(123, 321)`, and the Section 5 equidistribution conjecture of Bao, Cerbai,
Choi, Gan, and Zhang (`arXiv:2308.09344v1`) under standard Lean axioms. Continues
`Papers/arxiv-2308.09344/Machine123And321Swap.lean`.

## Main declarations

- `Papers.«arxiv-2308.09344».incAt` and `Papers.«arxiv-2308.09344».incLast`: insertion of minimum
  value `0` (1-indexed `1`) at site `i` or at the last site `Fin.last n`, shifting existing values
  by `Fin.succ`.
- `Papers.«arxiv-2308.09344».incLast_mem_sort123_321_iff`: for all `n : ℕ` and
  `ω : Equiv.Perm (Fin n)`, `ω ∈ Sort_n(123, 321)` iff `incLast ω ∈ Sort_{n+1}(123, 321)`.
- `Papers.«arxiv-2308.09344».card_sort123_321_recurrence`: for `n ≥ 5`,
  `|Sort_n(123, 321)| = 2 · |Sort_{n-1}(123, 321)|`.
- `Papers.«arxiv-2308.09344».card_sort123_321_small`,
  `Papers.«arxiv-2308.09344».card_sort123_321_le_three`, and
  `Papers.«arxiv-2308.09344».theorem_secondary`: `|Sort_n(123, 321)| = 2^{n - 1}` for
  `1 ≤ n ≤ 3` and `|Sort_n(123, 321)| = 7 · 2^{n - 4}` for `n ≥ 4`.
- `Papers.«arxiv-2308.09344».BaoCerbaiChoiGanZhangConjecture`,
  `Papers.«arxiv-2308.09344».baoCerbaiChoiGanZhangConjecture_le_three`,
  `Papers.«arxiv-2308.09344».not_baoCerbaiChoiGanZhangConjecture`,
  `Papers.«arxiv-2308.09344».firstEntry_equidist_le_four`, and
  `Papers.«arxiv-2308.09344».firstEntry_equidist_imp_barilCerbaiKhalilVajnovszkiConjecture`:
  formalization and small-`n` analysis of the Section 5 equidistribution conjecture refining the
  Baril–Cerbai–Khalil–Vajnovszki conjecture.

## Source correspondence

- Definition of `\mathrm{inc}_i` (`paper_single_file.tex` lines 841–845) corresponds to `incAt` and
  `incLast`.
- Proposition 4.7 (`\label{extend}`, `paper_single_file.tex` lines 854–861) corresponds to
  `incLast_mem_sort123_321_iff` (proved unconditionally for all `n : ℕ`).
- Initial counts (`paper_single_file.tex` line 789) and Table 2 (`\label{iplenum}`, line 308)
  correspond to `card_sort123_321_small` and `card_sort123_321_le_three`.
- Section 4 doubling recursion (`paper_single_file.tex` lines 790–792, 865–867) and Theorem 1.2
  (`\label{secondary}`, lines 323–325) correspond to `card_sort123_321_recurrence` and
  `theorem_secondary`.
- Conjecture 5.1 (`paper_single_file.tex` lines 873–880) corresponds to
  `BaoCerbaiChoiGanZhangConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09344

open Equiv.Perm PatternPerm

private theorem disjoint_of_nodup_append {l₁ l₂ : List ℕ} (h : (l₁ ++ l₂).Nodup)
    {x : ℕ} (hx₁ : x ∈ l₁) (hx₂ : x ∈ l₂) : False :=
  (List.nodup_append.mp h).2.2 x hx₁ x hx₂ rfl

private theorem split_at_index {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    ∃ (pref suf : List ℕ) (x : ℕ), pref.length = i ∧ x = l[i] ∧ l = pref ++ x :: suf := by
  refine ⟨l.take i, l.drop (i + 1), l[i], List.length_take_of_le (by omega), rfl, ?_⟩
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons hi]

private theorem ofFn_nodup {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (List.ofFn fun j : Fin n ↦ (ω j).val).Nodup :=
  List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)

/-! ### Order-preserving shift helpers for stack-sorting -/

private theorem listContainsPattern_map_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f)
    (π : PatternPerm) (l : List ℕ) :
    List.ListContainsPattern π (l.map f) ↔ List.ListContainsPattern π l := by
  simp only [List.listContainsPattern_def]
  refine ⟨fun ⟨g, hg, hiso⟩ ↦ ⟨fun i ↦ ⟨(g i).val, by simpa using (g i).isLt⟩, hg,
    fun a b ↦ ?_⟩, fun ⟨g, hg, hiso⟩ ↦ ⟨fun i ↦ ⟨(g i).val, by simp⟩, hg,
    fun a b ↦ ?_⟩⟩
  · have hget : ∀ c : Fin π.size, (l.map f)[(g c).val]'(g c).isLt =
        f (l[(g c).val]'(by simpa using (g c).isLt)) := fun _ ↦ List.getElem_map _
    simpa only [hget, hf.lt_iff_lt] using hiso a b
  · have hget : ∀ c : Fin π.size, (l.map f)[(g c).val]'(by simp) =
        f (l[(g c).val]'(g c).isLt) := fun _ ↦ List.getElem_map _
    simpa only [hget, hf.lt_iff_lt] using hiso a b

private theorem listAvoidsPattern_map_succ_iff (π : PatternPerm) (l : List ℕ) :
    List.ListAvoidsPattern π (l.map (· + 1)) ↔ List.ListAvoidsPattern π l := by
  simp only [List.listAvoidsPattern_iff, not_iff_not]
  exact listContainsPattern_map_of_strictMono (fun _ _ h ↦ Nat.succ_lt_succ h) π l

private theorem stackSortWithAux_map_succ (T : Finset PatternPerm) :
    ∀ {fuel : ℕ} (rem stk : List ℕ), 2 * rem.length + stk.length ≤ fuel →
      List.stackSortWithAux T (rem.map (· + 1)) (stk.map (· + 1)) =
        (List.stackSortWithAux T rem stk).map (· + 1)
  | 0, rem, stk, hf => by
    have hr : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs : stk = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr; subst hs; rfl
  | fuel + 1, [], stk, _ => by simp [List.stackSortWithAux_nil]
  | fuel + 1, x :: rem', stk, hf => by
    have hcond_iff :
        (stk.map (· + 1) = [] ∨
          ∀ π ∈ T, List.ListAvoidsPattern π ((x + 1) :: stk.map (· + 1))) ↔
        (stk = [] ∨ ∀ π ∈ T, List.ListAvoidsPattern π (x :: stk)) := by
      refine or_congr (by simp) ⟨fun h π hπ ↦ ?_, fun h π hπ ↦ ?_⟩
      · exact (listAvoidsPattern_map_succ_iff π (x :: stk)).mp (h π hπ)
      · exact (listAvoidsPattern_map_succ_iff π (x :: stk)).mpr (h π hπ)
    by_cases hcond : stk = [] ∨ ∀ π ∈ T, List.ListAvoidsPattern π (x :: stk)
    · have hcond' := hcond_iff.mpr hcond
      simp only [List.map_cons]
      rw [List.stackSortWithAux_cons_of_push T (x + 1) (rem'.map (· + 1)) (stk.map (· + 1)) hcond',
        List.stackSortWithAux_cons_of_push T x rem' stk hcond]
      simpa using stackSortWithAux_map_succ T (fuel := fuel) rem' (x :: stk)
        (by simp only [List.length_cons] at hf ⊢; omega)
    · cases stk with
      | nil => exact absurd (Or.inl rfl) hcond
      | cons y stk₁ =>
        have hnot : ¬ ∀ π ∈ T, List.ListAvoidsPattern π (x :: y :: stk₁) := fun h ↦ hcond (Or.inr h)
        have hnot' : ¬ ∀ π ∈ T, List.ListAvoidsPattern π ((x + 1) :: (y + 1) :: stk₁.map (· + 1)) :=
          fun h ↦ hcond (hcond_iff.mp (Or.inr h))
        simp only [List.map_cons]
        rw [List.stackSortWithAux_cons_of_pop T (x + 1) (y + 1) (rem'.map (· + 1))
            (stk₁.map (· + 1)) hnot',
          List.stackSortWithAux_cons_of_pop T x y rem' stk₁ hnot, List.map_cons]
        congr 1
        exact stackSortWithAux_map_succ T (fuel := fuel) (x :: rem') stk₁
          (by simp only [List.length_cons] at hf ⊢; omega)

private theorem stackSortReachable_map_succ {T : Finset PatternPerm}
    {s₁ s₂ : List ℕ × List ℕ} (hr : List.StackSortReachable T s₁ s₂) :
    List.StackSortReachable T (s₁.1.map (· + 1), s₁.2.map (· + 1))
      (s₂.1.map (· + 1), s₂.2.map (· + 1)) := by
  induction hr with
  | refl r s => exact List.StackSortReachable.refl (r.map (· + 1)) (s.map (· + 1))
  | @push x rem' stk hcond =>
    have hcond' : stk.map (· + 1) = [] ∨
        ∀ π ∈ T, List.ListAvoidsPattern π ((x + 1) :: stk.map (· + 1)) := by
      rcases hcond with rfl | hall
      · exact Or.inl rfl
      · exact Or.inr fun π hπ ↦ (listAvoidsPattern_map_succ_iff π (x :: stk)).mpr (hall π hπ)
    simpa only [List.map_cons] using List.StackSortReachable.push hcond'
  | @pop x y rem' stk' hnot =>
    have hnot' : ¬ ∀ π ∈ T, List.ListAvoidsPattern π
        ((x + 1) :: (y + 1) :: stk'.map (· + 1)) := fun hall ↦
      hnot fun π hπ ↦ (listAvoidsPattern_map_succ_iff π (x :: y :: stk')).mp (hall π hπ)
    simpa only [List.map_cons] using List.StackSortReachable.pop hnot'
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem stackSortWithAux_eq_and_append_of_reachable {T : Finset PatternPerm}
    {s₁ s₂ : List ℕ × List ℕ} (hr : List.StackSortReachable T s₁ s₂) (suf : List ℕ) :
    ∃ out : List ℕ,
      List.stackSortWithAux T s₁.1 s₁.2 = out ++ List.stackSortWithAux T s₂.1 s₂.2 ∧
      List.stackSortWithAux T (s₁.1 ++ suf) s₁.2 =
        out ++ List.stackSortWithAux T (s₂.1 ++ suf) s₂.2 := by
  induction hr with
  | refl _ _ => exact ⟨[], rfl, rfl⟩
  | push h =>
    exact ⟨[], List.stackSortWithAux_cons_of_push T _ _ _ h,
      List.stackSortWithAux_cons_of_push T _ _ _ h⟩
  | pop h =>
    exact ⟨[_], List.stackSortWithAux_cons_of_pop T _ _ _ _ h,
      List.stackSortWithAux_cons_of_pop T _ _ _ _ h⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨out₁, h₁, h₁'⟩; rcases ih₂ with ⟨out₂, h₂, h₂'⟩
    exact ⟨out₁ ++ out₂, by rw [h₁, h₂, List.append_assoc], by rw [h₁', h₂', List.append_assoc]⟩

private theorem listAvoidsPattern_perm231_of_strictAnti_insert_zero {l₁ l₂ : List ℕ}
    (hpos₂ : ∀ x ∈ l₂, 0 < x)
    (hanti : l₁.Pairwise (· > ·))
    (hav : List.ListAvoidsPattern perm231 (l₁ ++ l₂)) :
    List.ListAvoidsPattern perm231 (l₁ ++ 0 :: l₂) := by
  rw [List.listAvoidsPattern_iff, listContainsPattern_perm231_iff] at hav ⊢
  rintro ⟨i, j, k, hij, hjk, h1, h2⟩
  have hij_lt : i.val < j.val := hij
  have hjk_lt : j.val < k.val := hjk
  have hk_lt : k.val < l₁.length + 1 + l₂.length := by
    have := k.isLt; simp only [List.length_append, List.length_cons] at this; omega
  have hsub : ∀ {r : ℕ} (hr : r < (l₁ ++ 0 :: l₂).length) (hgt : l₁.length < r),
      (l₁ ++ 0 :: l₂)[r] = (l₁ ++ l₂)[r - 1]'(by simp at hr ⊢; omega) := by
    intro r hr hgt
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have hidx : r - l₁.length = (r - 1 - l₁.length) + 1 := by omega
    simp [hidx]
  by_cases hi : i.val < l₁.length
  · by_cases hj : j.val < l₁.length
    · have hb_gt_ja : l₁[j.val] < l₁[i.val] :=
        List.pairwise_iff_getElem.mp hanti i.val j.val hi hj hij_lt
      have hi_eq : (l₁ ++ 0 :: l₂)[i.val] = l₁[i.val] := List.getElem_append_left hi
      have hj_eq : (l₁ ++ 0 :: l₂)[j.val] = l₁[j.val] := List.getElem_append_left hj
      omega
    · have hj_gt : l₁.length < j.val := by
        refine lt_of_le_of_ne (by omega) fun hjeq ↦ ?_
        have hj0 : (l₁ ++ 0 :: l₂)[j.val] = 0 := by
          simp [hjeq]
        omega
      refine hav ⟨⟨i.val, by simp; omega⟩, ⟨j.val - 1, by simp; omega⟩,
        ⟨k.val - 1, by simp; omega⟩, by simp [Fin.lt_def]; omega,
        by simp [Fin.lt_def]; omega, ?_, ?_⟩
      · dsimp only
        rw [← hsub k.isLt (by omega), List.getElem_append_left hi, ← List.getElem_append_left hi]
        exact h1
      · dsimp only
        rw [← hsub j.isLt hj_gt, List.getElem_append_left hi, ← List.getElem_append_left hi]
        exact h2
  · have hi_gt : l₁.length < i.val := by
      refine lt_of_le_of_ne (by omega) fun hieq ↦ ?_
      have hi0 : (l₁ ++ 0 :: l₂)[i.val] = 0 := by
        simp [hieq]
      have hk_mem : (l₁ ++ 0 :: l₂)[k.val] ∈ l₂ := by
        rw [hsub k.isLt (by omega), List.getElem_append_right (by omega)]
        exact List.getElem_mem _
      have := hpos₂ _ hk_mem; omega
    refine hav ⟨⟨i.val - 1, by simp; omega⟩, ⟨j.val - 1, by simp; omega⟩,
      ⟨k.val - 1, by simp; omega⟩, by simp [Fin.lt_def]; omega,
      by simp [Fin.lt_def]; omega, ?_, ?_⟩
    · dsimp only; rw [← hsub k.isLt (by omega), ← hsub i.isLt hi_gt]; exact h1
    · dsimp only; rw [← hsub i.isLt hi_gt, ← hsub j.isLt (by omega)]; exact h2

/-! ### Value-insertion maps `incAt` and `incLast` -/

/-- Insert `0` (1-indexed `1`) at site `i : Fin (n + 1)` into `ω : Equiv.Perm (Fin n)` and shift all
existing values by `Fin.succ` (`\mathrm{inc}_{i+1}(ω)`). -/
def incAt {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := i.succAboveCases 0 fun j ↦ (ω j).succ
  invFun := Fin.cases i fun v ↦ i.succAbove (ω.symm v)
  left_inv x := Fin.succAboveCases i (by simp) (fun j ↦ by simp) x
  right_inv y := Fin.cases (by simp) (fun v ↦ by simp) y

@[simp, grind =] theorem incAt_apply_self {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    incAt ω i i = 0 := by simp [incAt]

@[simp, grind =] theorem incAt_apply_succAbove {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin (n + 1))
    (j : Fin n) : incAt ω i (i.succAbove j) = (ω j).succ := by simp [incAt]

@[simp, grind =] theorem incAt_symm_zero {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    (incAt ω i).symm 0 = i := by simp [incAt]

@[simp, grind =] theorem incAt_symm_succ {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : Fin (n + 1))
    (v : Fin n) : (incAt ω i).symm v.succ = i.succAbove (ω.symm v) := by simp [incAt]

/-- Append `0` (1-indexed `1`) at the end of `ω : Equiv.Perm (Fin n)` and shift existing values by
`Fin.succ` (`\mathrm{inc}_{n+1}(ω)`). -/
def incLast {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  incAt ω (Fin.last n)

theorem incLast_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    incLast ω = incAt ω (Fin.last n) := rfl

@[simp, grind =] theorem incLast_apply_last {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    incLast ω (Fin.last n) = 0 :=
  incAt_apply_self ω (Fin.last n)

@[simp, grind =] theorem incLast_apply_castSucc {n : ℕ} (ω : Equiv.Perm (Fin n)) (j : Fin n) :
    incLast ω j.castSucc = (ω j).succ := by
  rw [incLast_def, ← Fin.succAbove_last, incAt_apply_succAbove]

theorem incLast_injective (n : ℕ) : Function.Injective (incLast (n := n)) := by
  intro ω₁ ω₂ h; ext j
  simpa using congrArg (fun τ : Equiv.Perm (Fin (n + 1)) ↦ (τ j.castSucc).val) h

private theorem ofFn_incLast_eq {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (List.ofFn fun j : Fin (n + 1) ↦ (incLast ω j).val) =
      (List.ofFn fun j : Fin n ↦ (ω j).val).map (· + 1) ++ [0] := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  rw [List.getElem_ofFn]
  by_cases hlt : i < n
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_ofFn]
    have hcast : (⟨i, hi₁⟩ : Fin (n + 1)) = (⟨i, hlt⟩ : Fin n).castSucc := rfl
    rw [hcast, incLast_apply_castSucc]; simp
  · have heq : i = n := by omega
    rcases heq with rfl
    have hlast : (⟨i, hi₁⟩ : Fin (i + 1)) = Fin.last i := rfl
    rw [hlast, incLast_apply_last, List.getElem_append_right (by simp)]
    simp

private theorem incLast_mem_sort123_321_of_le_four {n : ℕ} (hn : n ≤ 4)
    {ω : Equiv.Perm (Fin n)}
    (hav : List.ListAvoidsPattern perm231
      (List.stackSortWith T123_321 (List.ofFn fun j : Fin n ↦ (ω j).val))) :
    List.ListAvoidsPattern perm231
      (List.stackSortWith T123_321
        ((List.ofFn fun j : Fin n ↦ (ω j).val).map (· + 1) ++ [0])) := by
  rw [List.listAvoidsPattern_iff, listContainsPattern_perm231_iff] at hav ⊢
  revert hav; revert ω
  rcases n with _ | _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · decide
  · omega

/-- A permutation `ω : Equiv.Perm (Fin n)` belongs to `Sort_n(123, 321)` if and only if
`incLast ω` belongs to `Sort_{n+1}(123, 321)`. -/
theorem incLast_mem_sort123_321_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω ∈ pairMachineSortable n perm123 perm321 ↔
      incLast ω ∈ pairMachineSortable (n + 1) perm123 perm321 := by
  let l := List.ofFn fun j : Fin n ↦ (ω j).val
  let s := List.stackSortWith T123_321 l
  have hav_iff : ω ∈ pairMachineSortable n perm123 perm321 ↔
      List.ListAvoidsPattern perm231 s := by
    rw [mem_pairMachineSortable_iff, ← List.listAvoidsPattern_ofFn_iff]
    convert Iff.rfl using 2
    refine List.ext_getElem (by simp [s, l]) fun i _ _ ↦ ?_
    rw [List.getElem_ofFn, val_stackSortWith]
  have hav_inc_iff : incLast ω ∈ pairMachineSortable (n + 1) perm123 perm321 ↔
      List.ListAvoidsPattern perm231 (List.stackSortWith T123_321 (l.map (· + 1) ++ [0])) := by
    rw [mem_pairMachineSortable_iff, ← List.listAvoidsPattern_ofFn_iff, ← ofFn_incLast_eq]
    convert Iff.rfl using 2
    refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
    rw [List.getElem_ofFn, val_stackSortWith]
  refine ⟨fun hω ↦ ?_, fun hinc ↦ ?_⟩
  · by_cases hn4 : n ≤ 4
    · exact hav_inc_iff.mpr (incLast_mem_sort123_321_of_le_four hn4 (hav_iff.mp hω))
    · have hn5 : 5 ≤ n := by omega
      have hs231 : List.ListAvoidsPattern perm231 s := hav_iff.mp hω
      rcases stackSortWith_ofFn_eq_pair10 hn5 hω with
        ⟨pref_s, bot, hbot_shape, hs_pair, _, hr_end⟩
      have hs_pair' : s = pref_s ++ 1 :: 0 :: bot := hs_pair
      have hnod_s : s.Nodup := (ofFn_nodup ω).stackSortWith
      have hs_map : List.stackSortWithAux T123_321 (l.map (· + 1)) [] =
          (pref_s.map (· + 1) ++ [2, 1]) ++ bot.map (· + 1) := by
        have h1 := stackSortWithAux_map_succ T123_321 l [] le_rfl
        simp only [List.map_nil] at h1
        rw [h1, show List.stackSortWithAux T123_321 l [] = s from rfl, hs_pair']
        simp [List.append_assoc]
      have hbot_ok0 : ∀ π ∈ T123_321, List.ListAvoidsPattern π (0 :: bot.map (· + 1)) := by
        rcases hbot_shape with rfl | rfl | rfl
        · exact listAvoidsPattern_T123_321_of_le_two (by simp)
        · exact listAvoidsPattern_T123_321_of_le_two (by simp)
        · dsimp only [List.map]; exact avoids_T123_321_triple_of_not_mono (by omega) (by omega)
      have hbot_head : ∃ c bot', bot.map (· + 1) = c :: bot' ∧ 4 ≤ c := by
        rcases hbot_shape with rfl | rfl | rfl
        · exact ⟨n - 1 + 1, [], rfl, by omega⟩
        · exact ⟨n - 2 + 1, [], rfl, by omega⟩
        · exact ⟨n - 1 + 1, [n - 2 + 1], rfl, by omega⟩
      rcases hbot_head with ⟨c, bot', hc_eq, hc4⟩
      have hnot_01 : ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (0 :: 1 :: bot.map (· + 1)) :=
        fun hall ↦ hall perm123 (by decide)
          ((listContainsPattern_perm123_triple (by decide : 0 < 1) (by omega : 1 < c)).of_sublist
            (by rw [hc_eq]; exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons 1
              (List.Sublist.cons_cons c (List.nil_sublist _)))))
      have hs_inc_eq : List.stackSortWith T123_321 (l.map (· + 1) ++ [0]) =
          (pref_s.map (· + 1) ++ [2, 1]) ++ 0 :: bot.map (· + 1) := by
        rw [List.stackSortWith_def]
        rcases hr_end with hr0 | hr10
        · have hr0_map : List.StackSortReachable T123_321
              (l.map (· + 1), []) ([], 1 :: bot.map (· + 1)) := by
            simpa only [List.map_nil, List.map_cons] using stackSortReachable_map_succ hr0
          rcases stackSortWithAux_eq_and_append_of_reachable hr0_map [0] with ⟨o₀, ho₀, ho₀'⟩
          dsimp only at ho₀ ho₀'
          rw [List.stackSortWithAux_nil] at ho₀
          simp only [List.nil_append] at ho₀'
          have ho₀_eq : o₀ = pref_s.map (· + 1) ++ [2] := by
            have hcmp : o₀ ++ (1 :: bot.map (· + 1)) =
                (pref_s.map (· + 1) ++ [2]) ++ (1 :: bot.map (· + 1)) := by
              rw [← ho₀, hs_map]; simp [List.append_assoc]
            exact List.append_inj_left' hcmp rfl
          rw [ho₀', ho₀_eq,
            List.stackSortWithAux_cons_of_pop T123_321 0 1 [] (bot.map (· + 1)) hnot_01,
            List.stackSortWithAux_cons_of_push T123_321 0 [] (bot.map (· + 1)) (Or.inr hbot_ok0),
            List.stackSortWithAux_nil]
          simp [List.append_assoc]
        · have hr10_map : List.StackSortReachable T123_321
              (l.map (· + 1), []) ([], 2 :: 1 :: bot.map (· + 1)) := by
            simpa only [List.map_nil, List.map_cons] using stackSortReachable_map_succ hr10
          rcases stackSortWithAux_eq_and_append_of_reachable hr10_map [0] with ⟨o₁, ho₁, ho₁'⟩
          dsimp only at ho₁ ho₁'
          rw [List.stackSortWithAux_nil] at ho₁
          simp only [List.nil_append] at ho₁'
          have ho₁_eq : o₁ = pref_s.map (· + 1) := by
            have hcmp : o₁ ++ (2 :: 1 :: bot.map (· + 1)) =
                pref_s.map (· + 1) ++ (2 :: 1 :: bot.map (· + 1)) := by
              rw [← ho₁, hs_map]; simp [List.append_assoc]
            exact List.append_inj_left' hcmp rfl
          have hnot_02 : ¬ ∀ π ∈ T123_321,
              List.ListAvoidsPattern π (0 :: 2 :: 1 :: bot.map (· + 1)) := fun hall ↦
            hall perm123 (by decide)
              ((listContainsPattern_perm123_triple (by decide : 0 < 2)
                (by omega : 2 < c)).of_sublist
                (by rw [hc_eq]; exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons 2
                  (List.Sublist.cons 1 (List.Sublist.cons_cons c (List.nil_sublist _))))))
          rw [ho₁', ho₁_eq,
            List.stackSortWithAux_cons_of_pop T123_321 0 2 [] (1 :: bot.map (· + 1)) hnot_02,
            List.stackSortWithAux_cons_of_pop T123_321 0 1 [] (bot.map (· + 1)) hnot_01,
            List.stackSortWithAux_cons_of_push T123_321 0 [] (bot.map (· + 1)) (Or.inr hbot_ok0),
            List.stackSortWithAux_nil]
          simp [List.append_assoc]
      rw [hav_inc_iff, hs_inc_eq]
      refine listAvoidsPattern_perm231_of_strictAnti_insert_zero
        (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; omega) ?_ ?_
      · have heq_map : pref_s.map (· + 1) ++ [2, 1] = (pref_s ++ [1, 0]).map (· + 1) := by simp
        rw [heq_map, List.pairwise_map]
        refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
        have hnod_pre : (pref_s ++ [1, 0]).Nodup := by
          have hnod_all : ((pref_s ++ [1, 0]) ++ bot).Nodup := by
            simpa [List.append_assoc] using (hs_pair' ▸ hnod_s)
          exact (List.nodup_append.mp hnod_all).1
        have hne : (pref_s ++ [1, 0])[i] ≠ (pref_s ++ [1, 0])[j] :=
          fun h ↦ absurd ((List.Nodup.getElem_inj_iff hnod_pre).mp h) (by omega)
        refine Nat.succ_lt_succ (lt_of_le_of_ne (Nat.not_lt.mp fun hlt ↦ ?_) hne.symm)
        simp only [List.length_append, List.length_cons, List.length_nil] at hi hj
        by_cases hj_last : j = pref_s.length + 1
        · subst hj_last
          have hlast0 : (pref_s ++ [1, 0])[pref_s.length + 1] = 0 := by
            rw [List.getElem_append_right (by omega)]; simp
          rw [hlast0] at hlt; omega
        · by_cases hj_pen : j = pref_s.length
          · subst hj_pen
            have hpen1 : (pref_s ++ [1, 0])[pref_s.length] = 1 := by
              rw [List.getElem_append_right (le_refl _)]; simp
            rw [List.getElem_append_left (by omega), hpen1, Nat.lt_one_iff] at hlt
            exact disjoint_of_nodup_append (hs_pair' ▸ hnod_s)
              (hlt ▸ List.getElem_mem (by omega)) (List.mem_cons_of_mem 1 List.mem_cons_self)
          · have hi' : i < pref_s.length := by omega
            have hj' : j < pref_s.length := by omega
            rw [List.getElem_append_left hi', List.getElem_append_left hj'] at hlt
            rcases split_at_index hi' with ⟨p₁, r₁, a, hlen_p₁, ha_eq, hp_split₁⟩
            have hj_sub : j - (i + 1) < r₁.length := by
              have := congrArg List.length hp_split₁; simp [hlen_p₁] at this; omega
            rcases split_at_index hj_sub with ⟨p₂, p₃, b, hlen_p₂, hb_eq, hp_split₂⟩
            have hb_val : b = pref_s[j] := by
              have h2' : pref_s[(p₁ ++ a :: p₂).length]'(by simp; omega) = b := by
                simp [hp_split₁, hp_split₂]
              have hidx : (p₁ ++ a :: p₂).length = j := by simp [hlen_p₁, hlen_p₂]; omega
              simp only [hidx] at h2'; exact h2'.symm
            have ha_pos : 0 < a := by
              have hne0 : a ≠ 0 := fun h ↦ disjoint_of_nodup_append (hs_pair' ▸ hnod_s)
                (h ▸ hp_split₁ ▸ by simp) (List.mem_cons_of_mem 1 List.mem_cons_self)
              omega
            have hp_full : pref_s = p₁ ++ a :: p₂ ++ b :: p₃ := by
              rw [hp_split₁, hp_split₂]; simp [List.append_assoc]
            have hs_eq_full : s = p₁ ++ a :: p₂ ++ b :: (p₃ ++ [1]) ++ 0 :: bot := by
              rw [hs_pair', hp_full]; simp [List.append_assoc]
            exact hs231 (hs_eq_full ▸ perm231_of_append ha_pos (ha_eq ▸ hb_val ▸ hlt))
      · have hs_map_eq : (pref_s.map (· + 1) ++ [2, 1]) ++ bot.map (· + 1) = s.map (· + 1) := by
          rw [hs_pair']; simp [List.append_assoc]
        rw [hs_map_eq]
        exact (listAvoidsPattern_map_succ_iff perm231 s).mpr hs231
  · have hinc231 := hav_inc_iff.mp hinc
    rcases exists_reach_split T123_321 (l.map (· + 1)) [] [] le_rfl with ⟨_, stk₁, hr₁, _, _⟩
    simp only [List.append_nil] at hr₁
    rcases stackSortWithAux_eq_and_append_of_reachable hr₁ [0] with ⟨out₁, heq₁_nil, heq₁⟩
    dsimp only at heq₁_nil heq₁
    rw [List.stackSortWithAux_nil] at heq₁_nil
    simp only [List.nil_append] at heq₁
    rcases exists_push_step T123_321 0 [] stk₁ with ⟨pop₀, stk₂, _, heq₀, hstk₁_eq, _⟩
    have hs_inc : List.stackSortWith T123_321 (l.map (· + 1) ++ [0]) =
        (out₁ ++ pop₀) ++ 0 :: stk₂ := by
      rw [List.stackSortWith_def, heq₁, heq₀, List.stackSortWithAux_nil, List.append_assoc]
    have hs_map : s.map (· + 1) = (out₁ ++ pop₀) ++ stk₂ := by
      have h2 := stackSortWithAux_map_succ T123_321 l [] le_rfl
      simp only [List.map_nil] at h2
      rw [show s = List.stackSortWithAux T123_321 l [] from rfl, ← h2, heq₁_nil, hstk₁_eq,
        List.append_assoc]
    rw [hav_iff]
    refine (listAvoidsPattern_map_succ_iff perm231 s).mp (hs_map ▸ ?_)
    rw [hs_inc] at hinc231
    exact hinc231.of_sublist
      ((List.Sublist.refl (out₁ ++ pop₀)).append (List.Sublist.cons 0 (List.Sublist.refl stk₂)))

/-! ### Doubling recurrence and closed-form enumeration -/

/-- Doubling recurrence `|Sort_n(123, 321)| = 2 · |Sort_{n-1}(123, 321)|` for `n ≥ 5`. -/
theorem card_sort123_321_recurrence {n : ℕ} (hn : 5 ≤ n) :
    (pairMachineSortable n perm123 perm321).card =
      2 * (pairMachineSortable (n - 1) perm123 perm321).card := by
  let S := pairMachineSortable n perm123 perm321
  let S₀ := S.filter fun ω ↦ (ω ⟨n - 1, by omega⟩).val = 0
  let S₁ := S.filter fun ω ↦ (ω ⟨n - 1, by omega⟩).val = 1
  have hunion : S = S₀ ∪ S₁ := by
    ext ω; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hω ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases last_val_mem_of_mem_sort123_321 (by omega) (by omega) hω with h0 | h1
    · exact Or.inl ⟨hω, h0⟩
    · exact Or.inr ⟨hω, h1⟩
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun ω h0 h1 ↦ by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hcard_swap : S₀.card = S₁.card := by
    refine Finset.card_bij (fun ω _ ↦ swapOneTwo (by omega) ω) ?_ ?_ ?_
    · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hmem, hlast⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · have hswap := stackSortWith_swapOneTwo hn hmem
        rw [mem_pairMachineSortable_iff] at hmem ⊢; rwa [hswap]
      · have hω_last : ω ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hlast
        simp [swapOneTwo_apply, hω_last]
    · intro ω₁ _ ω₂ _ h; exact (swapOneTwo_involutive (by omega)).injective h
    · intro τ hτ; rcases Finset.mem_filter.mp hτ with ⟨hmem, hlast⟩
      refine ⟨swapOneTwo (by omega) τ, Finset.mem_filter.mpr ⟨?_, ?_⟩, swapOneTwo_swapOneTwo _ τ⟩
      · have hswap := stackSortWith_swapOneTwo hn hmem
        rw [mem_pairMachineSortable_iff] at hmem ⊢; rwa [hswap]
      · have hτ_last : τ ⟨n - 1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hlast
        simp [swapOneTwo_apply, hτ_last]
  have hcard_inc : (pairMachineSortable (n - 1) perm123 perm321).card = S₀.card := by
    rcases n with _ | m
    · omega
    · refine Finset.card_bij (fun τ _ ↦ incLast τ) ?_ ?_ ?_
      · intro τ hτ
        exact Finset.mem_filter.mpr ⟨(incLast_mem_sort123_321_iff τ).mp hτ,
          by simp [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl]⟩
      · intro τ₁ _ τ₂ _ h; exact incLast_injective m h
      · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hmem, hlast⟩
        have hω_last : ω (Fin.last m) = 0 := Fin.ext hlast
        have hne0 : ∀ j : Fin m, (ω j.castSucc).val ≠ 0 := fun j h ↦
          Fin.castSucc_ne_last j (ω.injective (Fin.ext (h.trans hlast.symm)))
        have hne_last : ∀ v : Fin m, (ω.symm v.succ).val < m := fun v ↦ by
          have hne : ω.symm v.succ ≠ Fin.last m := fun h ↦ by
            have := congrArg ω h; simp [hω_last] at this
          have := (ω.symm v.succ).isLt; simp [Fin.ext_iff] at hne; omega
        let τ : Equiv.Perm (Fin m) := {
          toFun := fun j ↦ ⟨(ω j.castSucc).val - 1, by
            have := hne0 j; have := (ω j.castSucc).isLt; omega⟩
          invFun := fun v ↦ ⟨(ω.symm v.succ).val, hne_last v⟩
          left_inv := fun j ↦ by
            ext; dsimp only
            have hsucc : (⟨(ω j.castSucc).val - 1, by
                have := hne0 j; have := (ω j.castSucc).isLt; omega⟩ : Fin m).succ =
                ω j.castSucc := by ext; simp only [Fin.val_succ]; have := hne0 j; omega
            simp [hsucc]
          right_inv := fun v ↦ by
            ext; dsimp only
            have hcast : (⟨(ω.symm v.succ).val, hne_last v⟩ : Fin m).castSucc =
                ω.symm v.succ := by ext; rfl
            simp [hcast] }
        have hinc_τ : incLast τ = ω := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [hω_last]
          · rw [incLast_apply_castSucc]
            change (ω j.castSucc).val - 1 + 1 = (ω j.castSucc).val
            have := hne0 j; omega
        exact ⟨τ, (incLast_mem_sort123_321_iff τ).mpr (hinc_τ.symm ▸ hmem), hinc_τ⟩
  rw [show S = pairMachineSortable n perm123 perm321 from rfl] at hunion
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_swap, hcard_inc]; omega

/-- Initial counts `|Sort_n(123, 321)| = 1, 2, 4, 7` for `n = 1, 2, 3, 4`. -/
theorem card_sort123_321_small :
    (pairMachineSortable 1 perm123 perm321).card = 1 ∧
      (pairMachineSortable 2 perm123 perm321).card = 2 ∧
      (pairMachineSortable 3 perm123 perm321).card = 4 ∧
      (pairMachineSortable 4 perm123 perm321).card = 7 := by
  decide

/-- Closed-form count `|Sort_n(123, 321)| = 2^{n - 1}` for `1 ≤ n ≤ 3`. -/
theorem card_sort123_321_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    (pairMachineSortable n perm123 perm321).card = 2 ^ (n - 1) := by
  rcases n with _ | _ | _ | _ | n
  · omega
  · exact card_sort123_321_small.1
  · exact card_sort123_321_small.2.1
  · exact card_sort123_321_small.2.2.1
  · omega

/-- Closed-form count `|Sort_n(123, 321)| = 7 · 2^{n - 4}` for all `n ≥ 4`. -/
theorem theorem_secondary {n : ℕ} (hn : 4 ≤ n) :
    (pairMachineSortable n perm123 perm321).card = 7 * 2 ^ (n - 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using card_sort123_321_small.2.2.2
  | succ k ih =>
    have hrec := card_sort123_321_recurrence (n := 4 + (k + 1)) (by omega)
    rw [show 4 + (k + 1) - 1 = 4 + k by omega] at hrec
    rw [hrec, ih (by omega), show 4 + (k + 1) - 4 = (4 + k - 4) + 1 by omega, pow_succ]
    ring

/-! ### Equidistribution on `Sort_n(132, 213)` and `Sort_n(213, 312)` -/

/-- Joint equidistribution statement asserting that for every `n : ℕ` and `i : Fin n`, the sets
`Sort_n(132, 213)` and `Sort_n(213, 312)` have equal counts both of permutations with first entry
`i` and of permutations having maximum value `n - 1` at position `i`. -/
def BaoCerbaiChoiGanZhangConjecture : Prop :=
  ∀ (n : ℕ) (i : Fin n),
    ((pairMachineSortable n perm132 perm213).filter fun ω ↦ (ω ⟨0, i.pos⟩).val = i.val).card =
        ((pairMachineSortable n perm213 perm312).filter fun ω ↦ (ω ⟨0, i.pos⟩).val = i.val).card ∧
      ((pairMachineSortable n perm132 perm213).filter fun ω ↦ (ω i).val = n - 1).card =
        ((pairMachineSortable n perm213 perm312).filter fun ω ↦ (ω i).val = n - 1).card

theorem baoCerbaiChoiGanZhangConjecture_def :
    BaoCerbaiChoiGanZhangConjecture ↔
      ∀ (n : ℕ) (i : Fin n),
        ((pairMachineSortable n perm132 perm213).filter fun ω ↦
            (ω ⟨0, i.pos⟩).val = i.val).card =
          ((pairMachineSortable n perm213 perm312).filter fun ω ↦
            (ω ⟨0, i.pos⟩).val = i.val).card ∧
        ((pairMachineSortable n perm132 perm213).filter fun ω ↦ (ω i).val = n - 1).card =
          ((pairMachineSortable n perm213 perm312).filter fun ω ↦ (ω i).val = n - 1).card :=
  Iff.rfl

@[simp, grind =] theorem baoCerbaiChoiGanZhangConjecture_iff :
    BaoCerbaiChoiGanZhangConjecture ↔
      ∀ (n : ℕ) (i : Fin n),
        ((pairMachineSortable n perm132 perm213).filter fun ω ↦
            (ω ⟨0, i.pos⟩).val = i.val).card =
          ((pairMachineSortable n perm213 perm312).filter fun ω ↦
            (ω ⟨0, i.pos⟩).val = i.val).card ∧
        ((pairMachineSortable n perm132 perm213).filter fun ω ↦ (ω i).val = n - 1).card =
          ((pairMachineSortable n perm213 perm312).filter fun ω ↦ (ω i).val = n - 1).card :=
  Iff.rfl

/-- For all `n ≤ 3` and `i : Fin n`, both clauses of `BaoCerbaiChoiGanZhangConjecture` hold. -/
theorem baoCerbaiChoiGanZhangConjecture_le_three :
    ∀ n ≤ 3, ∀ (i : Fin n),
      ((pairMachineSortable n perm132 perm213).filter fun ω ↦ (ω ⟨0, i.pos⟩).val = i.val).card =
          ((pairMachineSortable n perm213 perm312).filter fun ω ↦
            (ω ⟨0, i.pos⟩).val = i.val).card ∧
        ((pairMachineSortable n perm132 perm213).filter fun ω ↦ (ω i).val = n - 1).card =
          ((pairMachineSortable n perm213 perm312).filter fun ω ↦ (ω i).val = n - 1).card := by
  decide

/-- Exhaustive computation on `Equiv.Perm (Fin 4)` refutes `BaoCerbaiChoiGanZhangConjecture` via
its maximum-position clause at `n = 4`. -/
theorem not_baoCerbaiChoiGanZhangConjecture : ¬ BaoCerbaiChoiGanZhangConjecture := by
  intro h
  have h4 : ∀ i : Fin 4,
      ((pairMachineSortable 4 perm132 perm213).filter fun ω ↦ (ω ⟨0, i.pos⟩).val = i.val).card =
        ((pairMachineSortable 4 perm213 perm312).filter fun ω ↦
          (ω ⟨0, i.pos⟩).val = i.val).card ∧
      ((pairMachineSortable 4 perm132 perm213).filter fun ω ↦ (ω i).val = 3).card =
        ((pairMachineSortable 4 perm213 perm312).filter fun ω ↦ (ω i).val = 3).card := h 4
  revert h4
  decide

/-- For all `n ≤ 4` and `i : Fin n`, `Sort_n(132, 213)` and `Sort_n(213, 312)` have the same
number of permutations with first entry `i`. -/
theorem firstEntry_equidist_le_four {n : ℕ} (hn : n ≤ 4) (i : Fin n) :
    ((pairMachineSortable n perm132 perm213).filter fun ω ↦ (ω ⟨0, i.pos⟩).val = i.val).card =
      ((pairMachineSortable n perm213 perm312).filter fun ω ↦
        (ω ⟨0, i.pos⟩).val = i.val).card := by
  rcases n with _ | _ | _ | _ | _ | n
  · exact i.elim0
  · revert i; decide
  · revert i; decide
  · revert i; decide
  · revert i; decide
  · omega

/-- First-entry equidistribution between `Sort_n(132, 213)` and `Sort_n(213, 312)` for all
`n : ℕ` and `i : Fin n` implies `Equiv.Perm.BarilCerbaiKhalilVajnovszkiConjecture`. -/
theorem firstEntry_equidist_imp_barilCerbaiKhalilVajnovszkiConjecture
    (hfirst : ∀ (n : ℕ) (i : Fin n),
      ((pairMachineSortable n perm132 perm213).filter fun ω ↦
          (ω ⟨0, i.pos⟩).val = i.val).card =
        ((pairMachineSortable n perm213 perm312).filter fun ω ↦
          (ω ⟨0, i.pos⟩).val = i.val).card) :
    BarilCerbaiKhalilVajnovszkiConjecture := by
  rw [barilCerbaiKhalilVajnovszkiConjecture_def]
  intro n
  cases n with
  | zero => exact card_pairMachineSortable_perm132_perm213_le_four.1.1
  | succ m =>
    have hpart : ∀ (π₁ π₂ : PatternPerm),
        (pairMachineSortable (m + 1) π₁ π₂).card =
          ∑ i : Fin (m + 1),
            ((pairMachineSortable (m + 1) π₁ π₂).filter fun ω ↦
              (ω ⟨0, i.pos⟩).val = i.val).card := fun π₁ π₂ ↦ by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun ω h₁ h₂ ↦
        hij (Fin.ext ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)))]
      congr 1; ext ω
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hω ↦ ⟨ω ⟨0, Nat.succ_pos m⟩, hω, rfl⟩, fun ⟨_, hω, _⟩ ↦ hω⟩
    rw [hpart perm132 perm213, hpart perm213 perm312]
    exact Finset.sum_congr rfl fun i _ ↦ hfirst (m + 1) i

end Papers.arxiv_2308_09344
