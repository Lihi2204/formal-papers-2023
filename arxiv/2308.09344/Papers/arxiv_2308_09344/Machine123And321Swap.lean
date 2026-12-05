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

public import Papers.arxiv_2308_09344.Machine123And321Bounds

/-!
# Positions of `1` and `2` and Swap Invariance in `Sort_n(123, 321)`

Formalizes the `n ≥ 5` structural lemmas and `0`–`1` swap invariance of `s_{123, 321}` on
`Sort_n(123, 321)` from Section 4 of Bao, Cerbai, Choi, Gan, and Zhang (`arXiv:2308.09344v1`)
under standard Lean axioms. Continues `Papers/arxiv-2308.09344/Machine123And321Bounds.lean` and is
followed by `Papers/arxiv-2308.09344/Machine123And321Enum.lean`.

## Main declarations

- `Papers.«arxiv-2308.09344».idx_max_lt_min_idx_one_two`: for `n ≥ 5` and `ω ∈ Sort_n(123, 321)`,
  the maximum value `n - 1` precedes both `0` and `1` in `ω`.
- `Papers.«arxiv-2308.09344».swapOneTwo`: transposition of values `0` and `1` (1-indexed `1` and
  `2`) in `ω : Equiv.Perm (Fin n)` for `n ≥ 2`.
- `Papers.«arxiv-2308.09344».stackSortWith_ofFn_eq_pair10`: stack-output decomposition
  `s_{123, 321}(ω) = pref_s ++ 1 :: 0 :: bot` for `n ≥ 5` and `ω ∈ Sort_n(123, 321)`.
- `Papers.«arxiv-2308.09344».idx_two_eq_idx_one_sub_one`: for `n ≥ 5` and `ω ∈ Sort_n(123, 321)`,
  value `1` immediately precedes value `0` in `s_{123, 321}(ω)`.
- `Papers.«arxiv-2308.09344».stackSortWith_swapOneTwo`: for `n ≥ 5` and `ω ∈ Sort_n(123, 321)`,
  swapping values `0` and `1` leaves `s_{123, 321}(ω)` invariant.
- `Papers.«arxiv-2308.09344».perm3241_fin4` and `Papers.«arxiv-2308.09344».sharpness_five_le_fin4`:
  concrete `n = 4` sharpness witness `3241 ∈ Sort_4(123, 321)` showing that `5 ≤ n` cannot be
  lowered to `4`.

## Source correspondence

- Standing assumption `n ≥ 5` (`paper_single_file.tex` lines 824, 846) and sharpness at `n = 4`
  correspond to `sharpness_five_le_fin4`.
- Lemma 4.4 (`\label{after}`, `paper_single_file.tex` lines 826–831) corresponds to
  `idx_max_lt_min_idx_one_two`.
- Definition of `\mathrm{swap}` (`paper_single_file.tex` line 840) corresponds to `swapOneTwo`.
- Lemma 4.5 (`\label{one_two}`, `paper_single_file.tex` lines 833–838) corresponds to
  `idx_two_eq_idx_one_sub_one`.
- Corollary 4.6 (`\label{swap}`, `paper_single_file.tex` lines 848–850) corresponds to
  `stackSortWith_swapOneTwo`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09344

open Equiv.Perm PatternPerm

private theorem sublist_triple_of_append (p₁ p₂ p₃ p₄ : List ℕ) (a b c : ℕ) :
    List.Sublist [a, b, c] (p₁ ++ a :: p₂ ++ b :: p₃ ++ c :: p₄) := by
  simp only [List.append_assoc]
  exact List.sublist_append_of_sublist_right (List.Sublist.cons_cons a
    (List.sublist_append_of_sublist_right (List.Sublist.cons_cons b
      (List.sublist_append_of_sublist_right (List.Sublist.cons_cons c (List.nil_sublist _))))))

private theorem disjoint_of_nodup_append {l₁ l₂ : List ℕ} (h : (l₁ ++ l₂).Nodup)
    {x : ℕ} (hx₁ : x ∈ l₁) (hx₂ : x ∈ l₂) : False :=
  (List.nodup_append.mp h).2.2 x hx₁ x hx₂ rfl

private theorem ofFn_nodup {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (List.ofFn fun j : Fin n ↦ (ω j).val).Nodup :=
  List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)

/-! ### Stack-push and persistence helpers -/

private theorem idxOf_ofFn_eq_symm {n k : ℕ} (hk : k < n) (ω : Equiv.Perm (Fin n)) :
    (List.ofFn fun j : Fin n ↦ (ω j).val).idxOf k = (ω.symm ⟨k, hk⟩).val := by
  have hget : (List.ofFn fun j : Fin n ↦ (ω j).val)[(ω.symm ⟨k, hk⟩).val]'(by simp) = k := by
    simp
  have hidx := (ofFn_nodup ω).idxOf_getElem (ω.symm ⟨k, hk⟩).val (by simp)
  rwa [hget] at hidx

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

private theorem avoids_T123_321_quad_of_peak {a b M c : ℕ}
    (hba : b < a) (hbc : b < c) (haM : a < M) (hcM : c < M) :
    ∀ π ∈ T123_321, List.ListAvoidsPattern π [a, b, M, c] := fun π hπ ↦ by
  rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
  · rw [List.listAvoidsPattern_iff, listContainsPattern_perm123_iff]
    rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    (fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2); all_goals omega
  · rw [List.listAvoidsPattern_iff, listContainsPattern_perm321_iff]
    rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    (fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2); all_goals omega

private theorem avoids_T123_321_quad_second_max {w M y c : ℕ}
    (hyw : y < w) (hwc : w < c) (hcM : c < M) :
    ∀ π ∈ T123_321, List.ListAvoidsPattern π [w, M, y, c] := fun π hπ ↦ by
  rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
  · rw [List.listAvoidsPattern_iff, listContainsPattern_perm123_iff]
    rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    (fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2); all_goals omega
  · rw [List.listAvoidsPattern_iff, listContainsPattern_perm321_iff]
    rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    (fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2); all_goals omega

private theorem avoids_T123_321_quad_one_max_zero {M c : ℕ} (hcM : c < M) :
    ∀ π ∈ T123_321, List.ListAvoidsPattern π [1, M, 0, c] := fun π hπ ↦ by
  rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
  · rw [List.listAvoidsPattern_iff, listContainsPattern_perm123_iff]
    rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    (fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2); omega
  · rw [List.listAvoidsPattern_iff, listContainsPattern_perm321_iff]
    rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    (fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2); all_goals omega

private theorem pop_all_above (y : ℕ) (rem' tail : List ℕ) :
    ∀ top : List ℕ,
      (∀ z ∈ top, ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (y :: z :: tail)) →
      List.StackSortReachable T123_321 (y :: rem', top ++ tail) (y :: rem', tail) ∧
      List.stackSortWithAux T123_321 (y :: rem') (top ++ tail) =
        top ++ List.stackSortWithAux T123_321 (y :: rem') tail
  | [], _ => ⟨List.StackSortReachable.refl _ _, rfl⟩
  | z :: top₁, hpop => by
    have hnot : ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (y :: z :: (top₁ ++ tail)) := fun hall ↦
      hpop z List.mem_cons_self fun π hπ ↦
        (hall π hπ).of_sublist (List.Sublist.cons_cons y (List.Sublist.cons_cons z
          (List.sublist_append_right top₁ tail)))
    rcases pop_all_above y rem' tail top₁
      (fun w hw ↦ hpop w (List.mem_cons_of_mem z hw)) with ⟨hr, heq⟩
    refine ⟨(List.StackSortReachable.pop hnot).trans hr, ?_⟩
    rw [List.cons_append, List.stackSortWithAux_cons_of_pop T123_321 y z rem' (top₁ ++ tail) hnot,
      heq, List.cons_append]

private theorem exists_push_above_suffix (x : ℕ) (rem' suf : List ℕ)
    (hsuf : ∀ π ∈ T123_321, List.ListAvoidsPattern π (x :: suf)) :
    ∀ top : List ℕ,
      ∃ pop stk' : List ℕ,
        top = pop ++ stk' ∧
        List.StackSortReachable T123_321 (x :: rem', top ++ suf) (rem', x :: stk' ++ suf) ∧
        List.stackSortWithAux T123_321 (x :: rem') (top ++ suf) =
          pop ++ List.stackSortWithAux T123_321 rem' (x :: stk' ++ suf) ∧
        ∀ π ∈ T123_321, List.ListAvoidsPattern π (x :: stk' ++ suf)
  | [] => ⟨[], [], rfl, List.StackSortReachable.push (Or.inr hsuf),
      List.stackSortWithAux_cons_of_push T123_321 x rem' suf (Or.inr hsuf), hsuf⟩
  | a :: top₁ => by
    by_cases hall : ∀ π ∈ T123_321, List.ListAvoidsPattern π (x :: (a :: top₁) ++ suf)
    · exact ⟨[], a :: top₁, rfl, List.StackSortReachable.push (Or.inr hall),
        List.stackSortWithAux_cons_of_push T123_321 x rem' ((a :: top₁) ++ suf) (Or.inr hall),
        hall⟩
    · rcases exists_push_above_suffix x rem' suf hsuf top₁ with ⟨pop, stk', hsplit, hr, heq, hok⟩
      refine ⟨a :: pop, stk', by simp [hsplit], (List.StackSortReachable.pop hall).trans hr, ?_,
        hok⟩
      rw [List.cons_append, List.stackSortWithAux_cons_of_pop T123_321 x a rem' (top₁ ++ suf) hall,
        heq]; rfl

/-! ### Positions of `0`, `1`, and `n - 1` and `0`–`1` swap invariance for `n ≥ 5` -/

/-- For `n ≥ 5` and `ω ∈ Sort_n(123, 321)`, the maximum element `n - 1` appears before both `0` and
`1` in `ω`. -/
theorem idx_max_lt_min_idx_one_two {n : ℕ} (hn : 5 ≤ n) {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ pairMachineSortable n perm123 perm321) :
    (ω.symm ⟨n - 1, by omega⟩).val <
      min (ω.symm ⟨0, by omega⟩).val (ω.symm ⟨1, by omega⟩).val := by
  have hsize3 : ∀ π ∈ T123_321, 3 ≤ π.size := fun π hπ ↦ by
    rcases (mem_T123_321_iff π).mp hπ with rfl | rfl <;> decide
  have hne_symm : ∀ k : Fin n, k.val < 2 →
      (ω.symm ⟨n - 1, by omega⟩).val ≠ (ω.symm k).val := fun k hk h ↦ by
    have heq := ω.symm.injective (Fin.ext h)
    have := congrArg Fin.val heq; simp at this; omega
  rcases first_val_mem_of_mem_sort123_321 (by omega) hω with hx₁_max | hx₁_sub
  · have hsymM : ω.symm ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ :=
      ω.symm_apply_eq.mpr (Fin.ext hx₁_max.symm)
    have h0 : (ω.symm ⟨0, by omega⟩).val ≠ 0 := by
      have := hne_symm ⟨0, by omega⟩ (by simp); rw [hsymM] at this; exact this.symm
    have h1 : (ω.symm ⟨1, by omega⟩).val ≠ 0 := by
      have := hne_symm ⟨1, by omega⟩ (by simp); rw [hsymM] at this; exact this.symm
    rw [hsymM]; simp; omega
  · set xn := (ω ⟨n - 1, by omega⟩).val
    have hxn_def : xn = (ω ⟨n - 1, by omega⟩).val := rfl
    have hxn_cases := last_val_mem_of_mem_sort123_321 (by omega) (by omega) hω
    set y := 1 - xn
    have hy_def : y = 1 - xn := rfl
    have hy_lt2 : y < 2 := by omega
    have hsym_xn : (ω.symm ⟨xn, by omega⟩).val = n - 1 := by
      have : ω.symm ⟨xn, by omega⟩ = ⟨n - 1, by omega⟩ := ω.symm_apply_eq.mpr (Fin.ext rfl)
      simp [this]
    suffices hgoal : (ω.symm ⟨n - 1, by omega⟩).val < (ω.symm ⟨y, by omega⟩).val by
      have hM_lt := (ω.symm ⟨n - 1, by omega⟩).isLt
      rcases hxn_cases with h0 | h1
      · have hy1 : (⟨y, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hxn0 : (⟨xn, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext h0
        have hne0 := hne_symm ⟨0, by omega⟩ (by simp)
        rw [hxn0] at hsym_xn; rw [hy1] at hgoal; exact lt_min (by omega) hgoal
      · have hy0 : (⟨y, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have hxn1 : (⟨xn, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext h1
        have hne1 := hne_symm ⟨1, by omega⟩ (by simp)
        rw [hxn1] at hsym_xn; rw [hy0] at hgoal; exact lt_min hgoal (by omega)
    let l := List.ofFn fun j : Fin n ↦ (ω j).val
    have hl_nodup : l.Nodup := ofFn_nodup ω
    have hs231 : List.ListAvoidsPattern perm231 (List.stackSortWith T123_321 l) :=
      avoidsPattern_perm231_of_mem_sort123_321 hω
    have hmem_l : ∀ k : ℕ, k < n → k ∈ l := fun k hk ↦
      List.mem_ofFn.mpr ⟨ω.symm ⟨k, hk⟩, by simp⟩
    have hlt_l : ∀ z ∈ l, z < n := fun z hz ↦ by
      rcases List.mem_ofFn.mp hz with ⟨j, rfl⟩; exact (ω j).isLt
    by_contra hnot; push Not at hnot
    have hidx_yM : l.idxOf y < l.idxOf (n - 1) := by
      rw [idxOf_ofFn_eq_symm (by omega), idxOf_ofFn_eq_symm (by omega)]
      exact lt_of_le_of_ne hnot (Ne.symm (hne_symm ⟨y, by omega⟩ (by simp [hy_lt2])))
    have hl_last : l = l.dropLast ++ [xn] := by
      have hne : l ≠ [] := by intro h; have := congrArg List.length h; simp [l] at this; omega
      have hlast : l.getLast hne = xn := by rw [List.getLast_eq_getElem]; simp [l, xn]
      rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
    have hdrop_ne : l.dropLast ≠ [] := by
      intro h; have := congrArg List.length hl_last; simp [h, l] at this; omega
    have hdrop_head : l.dropLast = (n - 2) :: l.dropLast.tail := by
      have h0 : l.dropLast[0]? = some (n - 2) := by
        have hlen : 0 < l.dropLast.length := List.length_pos_of_ne_nil hdrop_ne
        have hl0 : l[0]? = some (n - 2) := by
          rw [List.getElem?_eq_getElem (by simp [l]; omega)]
          exact congrArg some (by simpa [l] using hx₁_sub)
        rw [hl_last, List.getElem?_append_left hlen] at hl0; exact hl0
      cases hdl : l.dropLast with
      | nil => exact absurd hdl hdrop_ne
      | cons hd tl =>
        simp only [hdl, List.getElem?_cons_zero, Option.some.injEq] at h0; simp [h0]
    have hy_tail : y ∈ l.dropLast.tail := by
      have hm := hmem_l y (by omega); rw [hl_last, hdrop_head] at hm
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hm
      rcases hm with h | h | h
      · omega
      · exact h
      · omega
    rcases List.append_of_mem hy_tail with ⟨pre_y, suf_y, htail_eq⟩
    have hn1_suf : n - 1 ∈ suf_y := by
      have hm := hmem_l (n - 1) (by omega); rw [hl_last, hdrop_head, htail_eq] at hm
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hm
      rcases hm with h | (h_pre | h_y | h_suf) | h_xn
      · omega
      · exfalso
        have hnod_d : ((n - 2) :: (pre_y ++ y :: suf_y)).Nodup := by
          rw [← htail_eq, ← hdrop_head]; exact (List.nodup_append.mp (hl_last ▸ hl_nodup)).1
        have hnod_t := (List.nodup_cons.mp hnod_d).2
        have hidx_d : l.idxOf y = ((n - 2) :: (pre_y ++ y :: suf_y)).idxOf y ∧
            l.idxOf (n - 1) = ((n - 2) :: (pre_y ++ y :: suf_y)).idxOf (n - 1) := by
          rw [hl_last, hdrop_head, htail_eq]
          exact ⟨List.idxOf_append_of_mem (by simp), List.idxOf_append_of_mem (by simp [h_pre])⟩
        rw [hidx_d.1, hidx_d.2, List.idxOf_cons_ne _ (by omega : n - 2 ≠ y),
          List.idxOf_cons_ne _ (by omega : n - 2 ≠ n - 1),
          List.idxOf_append_of_notMem (fun hm' ↦
            disjoint_of_nodup_append hnod_t hm' List.mem_cons_self),
          List.idxOf_cons_self, List.idxOf_append_of_mem h_pre] at hidx_yM
        have := List.idxOf_lt_length_iff.mpr h_pre; omega
      · omega
      · exact h_suf
      · omega
    rcases List.append_of_mem hn1_suf with ⟨mid_y, mid_M, hsuf_eq⟩
    let body := (n - 2) :: (pre_y ++ y :: mid_y ++ (n - 1) :: mid_M)
    have hl_split : l = body ++ [xn] := by
      rw [hl_last, hdrop_head, htail_eq, hsuf_eq]; simp [body, List.append_assoc]
    have hnod_split : (body ++ [xn]).Nodup := hl_split ▸ hl_nodup
    have hnod_body : body.Nodup := (List.nodup_append.mp hnod_split).1
    have hbounds : ∀ z ∈ pre_y ++ mid_y ++ mid_M, 2 ≤ z ∧ z < n - 2 := fun z hz ↦ by
      have hz_l : z ∈ l := by
        rw [hl_split]
        simp only [body, List.cons_append, List.mem_append, List.mem_cons] at hz ⊢; tauto
      have hz_lt_n : z < n := hlt_l z hz_l
      have h1 : (pre_y ++ (y :: (mid_y ++ (n - 1) :: mid_M))).Nodup := by
        simpa [body, List.append_assoc] using (List.nodup_cons.mp hnod_body).2
      have h2 := (List.nodup_append.mp h1).2.1
      have h3 := (List.nodup_append.mp (List.nodup_cons.mp h2).2).2.1
      have hz_ne_n2 : z ≠ n - 2 := fun h ↦ by
        subst h; exact (List.nodup_cons.mp hnod_body).1
          (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      have hz_ne_xn : z ≠ xn := fun h ↦ by
        subst h; exact disjoint_of_nodup_append hnod_split
          (by simp only [body, List.mem_append, List.mem_cons] at hz ⊢; tauto)
          List.mem_cons_self
      have hz_ne_y : z ≠ y := fun h ↦ by
        subst h; simp only [List.mem_append] at hz
        rcases hz with (hp | hm) | hmM
        · exact disjoint_of_nodup_append h1 hp List.mem_cons_self
        · exact (List.nodup_cons.mp h2).1 (List.mem_append_left _ hm)
        · exact (List.nodup_cons.mp h2).1 (List.mem_append_right _ (List.mem_cons_of_mem _ hmM))
      have hz_ne_n1 : z ≠ n - 1 := fun h ↦ by
        subst h; simp only [List.mem_append] at hz
        rcases hz with (hp | hm) | hmM
        · exact disjoint_of_nodup_append h1 hp
            (List.mem_cons_of_mem y (List.mem_append_right _ List.mem_cons_self))
        · exact disjoint_of_nodup_append (List.nodup_cons.mp h2).2 hm List.mem_cons_self
        · exact (List.nodup_cons.mp h3).1 hmM
      omega
    rcases stackSortWithAux_bottom_singleton_eq T123_321 hsize3 (n - 2) pre_y [] with
      ⟨_, top_y, hr_pre, _⟩
    have htop_y_sub : ∀ z ∈ top_y, z ∈ pre_y := fun z hz ↦ by
      have hsub : top_y.reverse.Sublist pre_y := by
        simpa using List.stackSortWithAux_sublist_of_reachable hr_pre
      exact hsub.mem (List.mem_reverse.mpr hz)
    have hr_pre' := stackSortReachable_append_rem hr_pre (y :: mid_y ++ (n - 1) :: mid_M ++ [xn])
    simp only [List.nil_append] at hr_pre'
    rcases stackSortWithAux_eq_of_reachable hr_pre' with ⟨out_pre, heq_pre⟩
    have hpop_y : ∀ z ∈ top_y,
        ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (y :: z :: [n - 2]) := fun z hz hall ↦ by
      have := hbounds z (List.mem_append_left _ (List.mem_append_left _ (htop_y_sub z hz)))
      exact hall perm123 (by decide) (listContainsPattern_perm123_triple (by omega) (by omega))
    rcases pop_all_above y (mid_y ++ (n - 1) :: mid_M ++ [xn]) [n - 2] top_y hpop_y with
      ⟨_, heq_pop_y⟩
    have hok_mid : ∀ w ∈ mid_y, ∀ π ∈ T123_321, List.ListAvoidsPattern π [w, y, n - 2] :=
      fun w hw ↦ by
        have := hbounds w (List.mem_append_left _ (List.mem_append_right _ hw))
        exact avoids_T123_321_triple_of_not_mono (by omega) (by omega)
    rcases stackSortWithAux_bottom_pair_eq T123_321 y (n - 2) mid_y [] hok_mid with
      ⟨_, top_M, hr_mid, _⟩
    have htop_M_sub : ∀ z ∈ top_M, z ∈ mid_y := fun z hz ↦ by
      have hsub : top_M.reverse.Sublist mid_y := by
        simpa using List.stackSortWithAux_sublist_of_reachable hr_mid
      exact hsub.mem (List.mem_reverse.mpr hz)
    have hr_mid' := stackSortReachable_append_rem hr_mid ((n - 1) :: mid_M ++ [xn])
    simp only [List.nil_append] at hr_mid'
    rcases stackSortWithAux_eq_of_reachable hr_mid' with ⟨out_mid, heq_mid⟩
    have hpop_M : ∀ z ∈ top_M,
        ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π ((n - 1) :: z :: [y, n - 2]) :=
      fun z hz hall ↦ by
        have := hbounds z (List.mem_append_left _ (List.mem_append_right _ (htop_M_sub z hz)))
        exact hall perm321 (by decide)
          ((listContainsPattern_perm321_triple (by omega : y < z) (by omega : z < n - 1)).of_sublist
            (List.Sublist.cons_cons (n - 1) (List.Sublist.cons_cons z
              (List.Sublist.cons_cons y (List.nil_sublist _)))))
    rcases pop_all_above (n - 1) (mid_M ++ [xn]) [y, n - 2] top_M hpop_M with ⟨_, heq_pop_M⟩
    have hmid_M_persists : ∃ top_end : List ℕ,
        List.StackSortReachable T123_321
          (mid_M, [n - 1, y, n - 2]) ([], top_end ++ [n - 1, y, n - 2]) := by
      rcases stackSortWithAux_base_cases T123_321 (n - 1) [y, n - 2] mid_M [] le_rfl with
        ⟨_, top_end, hr_e, _⟩ | ⟨_, _, _, w, hmid_eq, _, _, hnot_e⟩
      · exact ⟨top_end, by simpa using hr_e⟩
      · exfalso
        have := hbounds w (List.mem_append_right _ (by rw [hmid_eq]; simp))
        exact hnot_e (avoids_T123_321_quad_second_max (by omega) (by omega) (by omega))
    rcases hmid_M_persists with ⟨top_end, hr_end⟩
    have htop_end_sub : ∀ z ∈ top_end, 2 ≤ z ∧ z < n - 2 := fun z hz ↦ by
      have hsub : top_end.reverse.Sublist mid_M := by
        simpa using List.stackSortWithAux_sublist_of_reachable hr_end
      exact hbounds z (List.mem_append_right _ (hsub.mem (List.mem_reverse.mpr hz)))
    have hr_end' := stackSortReachable_append_rem hr_end [xn]
    simp only [List.nil_append] at hr_end'
    rcases stackSortWithAux_eq_of_reachable hr_end' with ⟨out_end, heq_end⟩
    have hpop_xn : ∀ z ∈ top_end,
        ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (xn :: z :: [n - 1, y, n - 2]) :=
      fun z hz hall ↦ by
        have := htop_end_sub z hz
        exact hall perm123 (by decide)
          ((listContainsPattern_perm123_triple (by omega : xn < z)
            (by omega : z < n - 1)).of_sublist
            (List.Sublist.cons_cons xn (List.Sublist.cons_cons z
              (List.Sublist.cons_cons (n - 1) (List.nil_sublist _)))))
    rcases pop_all_above xn [] [n - 1, y, n - 2] top_end hpop_xn with ⟨_, heq_pop_xn⟩
    let pref_all := out_pre ++ top_y ++ out_mid ++ top_M ++ out_end ++ top_end
    have hs_pref : List.stackSortWith T123_321 l =
        pref_all ++ List.stackSortWithAux T123_321 [xn] [n - 1, y, n - 2] := by
      have hl_cons : l = (n - 2) :: (pre_y ++ (y :: (mid_y ++ ((n - 1) :: (mid_M ++ [xn]))))) := by
        simp [hl_split, body, List.append_assoc]
      rw [List.stackSortWith_def, hl_cons,
        List.stackSortWithAux_cons_of_push _ _ _ _ (Or.inl rfl)]
      dsimp only at heq_pre heq_mid heq_end
      simp only [List.append_assoc, List.cons_append] at heq_pre heq_pop_y heq_mid
      rw [heq_pre, heq_pop_y,
        List.stackSortWithAux_cons_of_push _ _ _ _
          (Or.inr (listAvoidsPattern_T123_321_of_le_two (by simp))),
        heq_mid, heq_pop_M,
        List.stackSortWithAux_cons_of_push _ _ _ _
          (Or.inr (avoids_T123_321_triple_of_not_mono (by omega) (by omega))),
        heq_end, heq_pop_xn]
      simp [pref_all, List.append_assoc]
    rcases hxn_cases with hxn0 | hxn1
    · have hy1 : y = 1 := by omega
      have htail0 : List.stackSortWithAux T123_321 [xn] [n - 1, y, n - 2] =
          [n - 1, 1, 0, n - 2] := by
        rw [hxn_def, hxn0, hy1]
        have hnot1 : ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π [0, n - 1, 1, n - 2] :=
          fun hall ↦ hall perm123 (by decide)
            ((listContainsPattern_perm123_triple (by decide : 0 < 1)
              (by omega : 1 < n - 2)).of_sublist
              (List.Sublist.cons_cons 0 (List.Sublist.cons (n - 1)
                (List.Sublist.cons_cons 1 (List.Sublist.cons_cons (n - 2) (List.nil_sublist _))))))
        have hnot2 : ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π [0, 1, n - 2] :=
          fun hall ↦ hall perm123 (by decide)
            (listContainsPattern_perm123_triple (by decide : 0 < 1) (by omega : 1 < n - 2))
        rw [List.stackSortWithAux_cons_of_pop _ _ _ _ _ hnot1,
          List.stackSortWithAux_cons_of_pop _ _ _ _ _ hnot2,
          List.stackSortWithAux_cons_of_push _ _ _ _
            (Or.inr (listAvoidsPattern_T123_321_of_le_two (by simp))),
          List.stackSortWithAux_nil]
      rw [htail0] at hs_pref
      have h2_pref : 2 ∈ pref_all := by
        have hm : 2 ∈ pref_all ++ [n - 1, 1, 0, n - 2] :=
          hs_pref ▸ List.mem_stackSortWith.mpr (hmem_l 2 (by omega))
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h <;> first | exact h | omega
      rcases List.append_of_mem h2_pref with ⟨q₁, q₂, hq⟩
      exact hs231 (hs_pref ▸ hq ▸ by
        simpa [List.append_assoc] using perm231_of_append (a := 1) (b := 2) (c := n - 1)
          (p₁ := q₁) (p₂ := q₂) (p₃ := []) (p₄ := [0, n - 2]) (by omega) (by omega))
    · have hy0 : y = 0 := by omega
      have htail1 : List.stackSortWithAux T123_321 [xn] [n - 1, y, n - 2] =
          [1, n - 1, 0, n - 2] := by
        rw [hxn_def, hxn1, hy0, List.stackSortWithAux_cons_of_push _ _ _ _
          (Or.inr (avoids_T123_321_quad_one_max_zero (by omega))),
          List.stackSortWithAux_nil]
      rw [htail1] at hs_pref
      have h2_pref : 2 ∈ pref_all := by
        have hm : 2 ∈ pref_all ++ [1, n - 1, 0, n - 2] :=
          hs_pref ▸ List.mem_stackSortWith.mpr (hmem_l 2 (by omega))
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h <;> first | exact h | omega
      rcases List.append_of_mem h2_pref with ⟨q₁, q₂, hq⟩
      have h_eq_s : List.stackSortWith T123_321 l =
          q₁ ++ 2 :: (q₂ ++ [1]) ++ (n - 1) :: [] ++ 0 :: [n - 2] := by
        rw [hs_pref, hq]; simp [List.append_assoc]
      exact hs231 (h_eq_s ▸ perm231_of_append (by omega) (by omega))

private theorem map_eq_self_of_forall {α : Type*} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x List.mem_cons_self,
      map_eq_self_of_forall (fun y hy ↦ h y (List.mem_cons_of_mem x hy))]

private def swap01 (x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then 0 else x

private theorem swap01_lt_iff {a b : ℕ} (h01 : ¬ (a = 0 ∧ b = 1)) (h10 : ¬ (a = 1 ∧ b = 0)) :
    swap01 a < swap01 b ↔ a < b := by
  dsimp only [swap01]; split_ifs <;> omega

private theorem listAvoidsPattern_map_swap01_iff {l : List ℕ}
    (hnot : ¬ (0 ∈ l ∧ 1 ∈ l)) (π : PatternPerm) :
    List.ListAvoidsPattern π (l.map swap01) ↔ List.ListAvoidsPattern π l := by
  have hiso_iff : ∀ g : Fin π.size → Fin l.length,
      IsOrderIsomorphic (fun i ↦ (l.map swap01)[(g i).val]'(by simp)) π.perm ↔
      IsOrderIsomorphic (fun i ↦ l[(g i).val]'(g i).isLt) π.perm := fun g ↦ by
    refine forall₂_congr fun a b ↦ iff_congr ?_ Iff.rfl
    have h01 : ¬ (l[(g a).val]'(g a).isLt = 0 ∧ l[(g b).val]'(g b).isLt = 1) :=
      fun ⟨h0, h1⟩ ↦ hnot ⟨h0 ▸ List.getElem_mem _, h1 ▸ List.getElem_mem _⟩
    have h10 : ¬ (l[(g a).val]'(g a).isLt = 1 ∧ l[(g b).val]'(g b).isLt = 0) :=
      fun ⟨h1, h0⟩ ↦ hnot ⟨h0 ▸ List.getElem_mem _, h1 ▸ List.getElem_mem _⟩
    simp only [List.getElem_map, swap01_lt_iff h01 h10]
  simp only [List.listAvoidsPattern_iff, List.listContainsPattern_def, not_iff_not]
  exact ⟨fun ⟨g, hg, hiso⟩ ↦ ⟨fun i ↦ ⟨(g i).val, by simpa using (g i).isLt⟩, hg,
    (hiso_iff _).mp hiso⟩,
    fun ⟨g, hg, hiso⟩ ↦ ⟨fun i ↦ ⟨(g i).val, by simp⟩, hg, (hiso_iff g).mpr hiso⟩⟩

private theorem stackSortWithAux_map_swap01 (T : Finset PatternPerm) :
    ∀ {fuel : ℕ} (rem stk : List ℕ), 2 * rem.length + stk.length ≤ fuel →
      ¬ (0 ∈ rem ++ stk ∧ 1 ∈ rem ++ stk) →
      List.stackSortWithAux T (rem.map swap01) (stk.map swap01) =
        (List.stackSortWithAux T rem stk).map swap01
  | 0, rem, stk, hf, _ => by
    have hr : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs : stk = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr; subst hs; rfl
  | fuel + 1, [], stk, _, _ => by simp [List.stackSortWithAux_nil]
  | fuel + 1, x :: rem', stk, hf, hnot01 => by
    have hnot_x : ¬ (0 ∈ x :: stk ∧ 1 ∈ x :: stk) := fun ⟨h0, h1⟩ ↦
      hnot01 ⟨by simp at h0 ⊢; tauto, by simp at h1 ⊢; tauto⟩
    have hcond_iff :
        (stk.map swap01 = [] ∨
          ∀ π ∈ T, List.ListAvoidsPattern π ((x :: stk).map swap01)) ↔
        (stk = [] ∨ ∀ π ∈ T, List.ListAvoidsPattern π (x :: stk)) :=
      or_congr (by simp) ⟨fun h π hπ ↦ (listAvoidsPattern_map_swap01_iff hnot_x π).mp (h π hπ),
        fun h π hπ ↦ (listAvoidsPattern_map_swap01_iff hnot_x π).mpr (h π hπ)⟩
    by_cases hcond : stk = [] ∨ ∀ π ∈ T, List.ListAvoidsPattern π (x :: stk)
    · simp only [List.map_cons]
      rw [List.stackSortWithAux_cons_of_push T (swap01 x) (rem'.map swap01) (stk.map swap01)
          (hcond_iff.mpr hcond),
        List.stackSortWithAux_cons_of_push T x rem' stk hcond]
      exact stackSortWithAux_map_swap01 T (fuel := fuel) rem' (x :: stk)
        (by simp only [List.length_cons] at hf ⊢; omega)
        (fun ⟨h0, h1⟩ ↦ hnot01 ⟨by simp at h0 ⊢; tauto, by simp at h1 ⊢; tauto⟩)
    · cases stk with
      | nil => exact absurd (Or.inl rfl) hcond
      | cons y stk₁ =>
        have hnot : ¬ ∀ π ∈ T, List.ListAvoidsPattern π (x :: y :: stk₁) := fun h ↦ hcond (Or.inr h)
        have hnot' : ¬ ∀ π ∈ T, List.ListAvoidsPattern π
            (swap01 x :: swap01 y :: stk₁.map swap01) :=
          fun h ↦ hcond (hcond_iff.mp (Or.inr h))
        simp only [List.map_cons]
        rw [List.stackSortWithAux_cons_of_pop T (swap01 x) (swap01 y) (rem'.map swap01)
            (stk₁.map swap01) hnot',
          List.stackSortWithAux_cons_of_pop T x y rem' stk₁ hnot, List.map_cons]
        congr 1
        exact stackSortWithAux_map_swap01 T (fuel := fuel) (x :: rem') stk₁
          (by simp only [List.length_cons] at hf ⊢; omega)
          (fun ⟨h0, h1⟩ ↦ hnot01 ⟨by simp at h0 ⊢; tauto, by simp at h1 ⊢; tauto⟩)

private theorem stackSortReachable_map_swap01 {T : Finset PatternPerm}
    {s₁ s₂ : List ℕ × List ℕ}
    (hr : List.StackSortReachable T s₁ s₂)
    (hnot01 : ¬ (0 ∈ s₁.1 ++ s₁.2 ∧ 1 ∈ s₁.1 ++ s₁.2)) :
    List.StackSortReachable T (s₁.1.map swap01, s₁.2.map swap01)
      (s₂.1.map swap01, s₂.2.map swap01) := by
  induction hr with
  | refl r s => exact List.StackSortReachable.refl (r.map swap01) (s.map swap01)
  | @push x rem' stk hcond =>
    have hnot_x : ¬ (0 ∈ x :: stk ∧ 1 ∈ x :: stk) := fun ⟨h0, h1⟩ ↦
      hnot01 ⟨by simp at h0 ⊢; tauto, by simp at h1 ⊢; tauto⟩
    have hcond' : stk.map swap01 = [] ∨
        ∀ π ∈ T, List.ListAvoidsPattern π (swap01 x :: stk.map swap01) := by
      rcases hcond with rfl | hall
      · exact Or.inl rfl
      · exact Or.inr fun π hπ ↦ (listAvoidsPattern_map_swap01_iff hnot_x π).mpr (hall π hπ)
    simpa only [List.map_cons] using List.StackSortReachable.push hcond'
  | @pop x y rem' stk' hnot =>
    have hnot_x : ¬ (0 ∈ x :: y :: stk' ∧ 1 ∈ x :: y :: stk') := fun ⟨h0, h1⟩ ↦
      hnot01 ⟨by simp at h0 ⊢; tauto, by simp at h1 ⊢; tauto⟩
    have hnot' : ¬ ∀ π ∈ T, List.ListAvoidsPattern π
        (swap01 x :: swap01 y :: stk'.map swap01) := fun hall ↦
      hnot fun π hπ ↦ (listAvoidsPattern_map_swap01_iff hnot_x π).mp (hall π hπ)
    simpa only [List.map_cons] using List.StackSortReachable.pop hnot'
  | @trans a b c h₁ _ ih₁ ih₂ =>
    have hsub := List.stackSortWithAux_sublist_of_reachable h₁
    have hnot_mid : ¬ (0 ∈ b.1 ++ b.2 ∧ 1 ∈ b.1 ++ b.2) := fun ⟨h0, h1⟩ ↦ by
      have hm0 := hsub.mem (by simp at h0 ⊢; tauto)
      have hm1 := hsub.mem (by simp at h1 ⊢; tauto)
      exact hnot01 ⟨by simp at hm0 ⊢; tauto, by simp at hm1 ⊢; tauto⟩
    exact (ih₁ hnot01).trans (ih₂ hnot_mid)

/-- Transpose values `0` and `1` (1-indexed `1` and `2`) in `ω : Equiv.Perm (Fin n)`
for `n ≥ 2`. -/
def swapOneTwo {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * ω

theorem swapOneTwo_def {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    swapOneTwo hn ω = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * ω := rfl

@[simp, grind =] theorem swapOneTwo_apply {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n))
    (i : Fin n) :
    swapOneTwo hn ω i = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ (ω i) := rfl

@[simp, grind =] theorem swapOneTwo_swapOneTwo {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    swapOneTwo hn (swapOneTwo hn ω) = ω := by
  ext i; simp [swapOneTwo]

theorem swapOneTwo_involutive {n : ℕ} (hn : 2 ≤ n) :
    Function.Involutive (swapOneTwo hn) :=
  swapOneTwo_swapOneTwo hn

private theorem ofFn_swapOneTwo_eq_map_swap01 {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    (List.ofFn fun j : Fin n ↦ (swapOneTwo hn ω j).val) =
      (List.ofFn fun j : Fin n ↦ (ω j).val).map swap01 := by
  refine List.ext_getElem (by simp) fun i _ hi ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_map, swapOneTwo_apply, swap01, Equiv.swap_apply_def]
  split_ifs with h0 h1 h0' h1' <;> simp_all [Fin.ext_iff]

/-- Decomposition of `s_{123, 321}(ω)` and `s_{123, 321}(swapOneTwo _ ω)` for `n ≥ 5` and
`ω ∈ Sort_n(123, 321)` into `pref_s ++ 1 :: 0 :: bot` with
`bot ∈ {[n - 1], [n - 2], [n - 1, n - 2]}`, together with the terminal stack-reachability witness
on `ω`. -/
theorem stackSortWith_ofFn_eq_pair10 {n : ℕ} (hn : 5 ≤ n) {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ pairMachineSortable n perm123 perm321) :
    ∃ pref_s bot : List ℕ,
      (bot = [n - 1] ∨ bot = [n - 2] ∨ bot = [n - 1, n - 2]) ∧
      List.stackSortWith T123_321 (List.ofFn fun j : Fin n ↦ (ω j).val) =
        pref_s ++ 1 :: 0 :: bot ∧
      List.stackSortWith T123_321
          (List.ofFn fun j : Fin n ↦ (swapOneTwo (by omega) ω j).val) =
        pref_s ++ 1 :: 0 :: bot ∧
      (List.StackSortReachable T123_321
          (List.ofFn fun j : Fin n ↦ (ω j).val, []) ([], 0 :: bot) ∨
        List.StackSortReachable T123_321
          (List.ofFn fun j : Fin n ↦ (ω j).val, []) ([], 1 :: 0 :: bot)) := by
  have hsize3 : ∀ π ∈ T123_321, 3 ≤ π.size := fun π hπ ↦ by
    rcases (mem_T123_321_iff π).mp hπ with rfl | rfl <;> decide
  let l := List.ofFn fun j : Fin n ↦ (ω j).val
  have hl_nodup : l.Nodup := ofFn_nodup ω
  have hmem_l : ∀ k : ℕ, k < n → k ∈ l := fun k hk ↦
    List.mem_ofFn.mpr ⟨ω.symm ⟨k, hk⟩, by simp⟩
  have hlt_l : ∀ z ∈ l, z < n := fun z hz ↦ by
    rcases List.mem_ofFn.mp hz with ⟨j, rfl⟩; exact (ω j).isLt
  set x₁ := (ω ⟨0, by omega⟩).val
  have hx₁_def : x₁ = (ω ⟨0, by omega⟩).val := rfl
  have hx₁_cases := first_val_mem_of_mem_sort123_321 (by omega) hω
  set xn := (ω ⟨n - 1, by omega⟩).val
  have hxn_def : xn = (ω ⟨n - 1, by omega⟩).val := rfl
  have hxn_cases := last_val_mem_of_mem_sort123_321 (by omega) (by omega) hω
  set y := 1 - xn
  have hy_def : y = 1 - xn := rfl
  have hy_lt2 : y < 2 := by omega
  have hl_last : l = l.dropLast ++ [xn] := by
    have hne : l ≠ [] := by intro h; have := congrArg List.length h; simp [l] at this; omega
    have hlast : l.getLast hne = xn := by rw [List.getLast_eq_getElem]; simp [l, xn]
    rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
  have hdrop_ne : l.dropLast ≠ [] := by
    intro h; have := congrArg List.length hl_last; simp [h, l] at this; omega
  have hdrop_head : l.dropLast = x₁ :: l.dropLast.tail := by
    have h0 : l.dropLast[0]? = some x₁ := by
      have hlen : 0 < l.dropLast.length := List.length_pos_of_ne_nil hdrop_ne
      have hl0 : l[0]? = some x₁ := by
        rw [List.getElem?_eq_getElem (by simp [l]; omega)]; simp [l, x₁]
      rw [hl_last, List.getElem?_append_left hlen] at hl0; exact hl0
    cases hdl : l.dropLast with
    | nil => exact absurd hdl hdrop_ne
    | cons hd tl =>
      simp only [hdl, List.getElem?_cons_zero, Option.some.injEq] at h0; simp [h0]
  have hx₁_ge : n - 2 ≤ x₁ := by rcases hx₁_cases with h | h <;> omega
  have hy_tail : y ∈ l.dropLast.tail := by
    have hm := hmem_l y (by omega); rw [hl_last, hdrop_head] at hm
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · omega
    · exact h
    · omega
  rcases List.append_of_mem hy_tail with ⟨pre_y', mid_y, htail_eq⟩
  let pre_y := x₁ :: pre_y'
  have hl_split : l = (pre_y ++ y :: mid_y) ++ [xn] := by
    rw [hl_last, hdrop_head, htail_eq]; simp [pre_y, List.append_assoc]
  have hnod_split : ((pre_y ++ y :: mid_y) ++ [xn]).Nodup := hl_split ▸ hl_nodup
  have hnod_pref : (pre_y ++ y :: mid_y).Nodup := (List.nodup_append.mp hnod_split).1
  have hbounds : ∀ z ∈ pre_y' ++ mid_y, 2 ≤ z ∧ z < n ∧ z ≠ x₁ := fun z hz ↦ by
    have hz_l : z ∈ l := by
      rw [hl_split]; simp only [pre_y, List.mem_append, List.mem_cons] at hz ⊢; tauto
    have h1 : (x₁ :: (pre_y' ++ y :: mid_y)).Nodup := by simpa [pre_y] using hnod_pref
    have h2 := (List.nodup_cons.mp h1).2
    have hz_ne_x₁ : z ≠ x₁ := fun h ↦ by
      subst h; exact (List.nodup_cons.mp h1).1
        (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
    have hz_ne_y : z ≠ y := fun h ↦ by
      subst h; rcases List.mem_append.mp hz with hp | hm
      · exact disjoint_of_nodup_append h2 hp List.mem_cons_self
      · exact (List.nodup_cons.mp (List.nodup_append.mp h2).2.1).1 hm
    have hz_ne_xn : z ≠ xn := fun h ↦ by
      subst h; exact disjoint_of_nodup_append hnod_split
        (by simp only [pre_y, List.mem_append, List.mem_cons] at hz ⊢; tauto) List.mem_cons_self
    have := hlt_l z hz_l; exact ⟨by omega, this, hz_ne_x₁⟩
  have hn1_pre : n - 1 ∈ pre_y := by
    have hidx := idx_max_lt_min_idx_one_two hn hω
    have hidx_My : l.idxOf (n - 1) < l.idxOf y := by
      rw [idxOf_ofFn_eq_symm (by omega), idxOf_ofFn_eq_symm (by omega)]
      rcases hxn_cases with h0 | h1
      · have hy1 : (⟨y, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hy1]; exact lt_of_lt_of_le hidx (min_le_right _ _)
      · have hy0 : (⟨y, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hy0]; exact lt_of_lt_of_le hidx (min_le_left _ _)
    have hm : n - 1 ∈ pre_y ++ y :: mid_y := by
      have hm0 := hmem_l (n - 1) (by omega); rw [hl_split] at hm0
      rcases List.mem_append.mp hm0 with h | h
      · exact h
      · simp at h; omega
    have hidx_p : (pre_y ++ y :: mid_y).idxOf (n - 1) < (pre_y ++ y :: mid_y).idxOf y := by
      have h1 : l.idxOf (n - 1) = (pre_y ++ y :: mid_y).idxOf (n - 1) := by
        rw [hl_split]; exact List.idxOf_append_of_mem hm
      have h2 : l.idxOf y = (pre_y ++ y :: mid_y).idxOf y := by
        rw [hl_split]; exact List.idxOf_append_of_mem (by simp)
      omega
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with h | hn1_y | hm2
    · exact h
    · omega
    · exfalso
      rw [List.idxOf_append_of_notMem (fun h ↦
          disjoint_of_nodup_append hnod_pref h (List.mem_cons_of_mem y hm2)),
        List.idxOf_append_of_notMem (fun h ↦
          disjoint_of_nodup_append hnod_pref h List.mem_cons_self),
        List.idxOf_cons_ne _ (by omega : y ≠ n - 1), List.idxOf_cons_self] at hidx_p
      omega
  have hmid_lt_n1 : ∀ w ∈ mid_y, w < n - 1 := fun w hw ↦ by
    have hw_ne : w ≠ n - 1 := fun h ↦
      disjoint_of_nodup_append hnod_pref hn1_pre (List.mem_cons_of_mem y (h ▸ hw))
    have := (hbounds w (List.mem_append_right _ hw)).2.1; omega
  rcases stackSortWithAux_bottom_singleton_eq T123_321 hsize3 x₁ pre_y' [] with
    ⟨_, top₀, hr_pre', _⟩
  have hr_pre : List.StackSortReachable T123_321 (pre_y, []) ([], top₀ ++ [x₁]) :=
    (List.StackSortReachable.push (Or.inl rfl)).trans (by simpa using hr_pre')
  have htop₀_sub : ∀ z ∈ top₀, z ∈ pre_y' := fun z hz ↦ by
    have hm := (List.stackSortWith_sublist_of_reachable hr_pre).mem
      (by simp [hz] : z ∈ (top₀ ++ [x₁]).reverse ++ [])
    simp only [pre_y, List.mem_cons] at hm
    rcases hm with h_eq | h
    · exfalso
      have hnod_s := List.nodup_reverse.mp (List.nodup_append.mp
        (((List.nodup_append.mp hnod_pref).1).sublist
          (List.stackSortWith_sublist_of_reachable hr_pre))).1
      exact disjoint_of_nodup_append hnod_s hz (by simp [h_eq])
    · exact h
  have hr_pre_lift := stackSortReachable_append_rem hr_pre (y :: mid_y ++ [xn])
  simp only [List.nil_append] at hr_pre_lift
  rcases stackSortWithAux_eq_of_reachable hr_pre_lift with ⟨out_pre, heq_pre⟩
  rcases exists_push_above_suffix y [] [x₁]
    (listAvoidsPattern_T123_321_of_le_two (by simp)) top₀ with
    ⟨pop_y, stk_y, htop₀_split, hr_push_y₀, heq_py_orig, hok_y⟩
  rcases stackSortWithAux_eq_and_append_of_reachable hr_push_y₀ (mid_y ++ [xn]) with
    ⟨out_py, heq_py0, heq_push_y⟩
  have hout_py_eq : out_py = pop_y :=
    List.append_inj_left' (heq_py0.symm.trans heq_py_orig) rfl
  rw [hout_py_eq] at heq_push_y
  let bot := stk_y ++ [x₁]
  have hnod_ybot : (y :: bot).Nodup := by
    have hr_y : List.StackSortReachable T123_321 (pre_y ++ [y], []) ([], y :: bot) :=
      (stackSortReachable_append_rem hr_pre [y]).trans (by simpa [bot] using hr_push_y₀)
    have hnod_py : (pre_y ++ [y]).Nodup := by
      have hsub : (pre_y ++ [y]).Sublist (pre_y ++ y :: mid_y) :=
        (List.Sublist.refl pre_y).append (by simp)
      exact hnod_pref.sublist hsub
    exact List.nodup_reverse.mp (List.nodup_append.mp
      (hnod_py.sublist (List.stackSortWith_sublist_of_reachable hr_y))).1
  have hstk_y_gt : ∀ z ∈ stk_y, x₁ < z ∧ z < n := fun z hz ↦ by
    have hb := hbounds z (List.mem_append_left _
      (htop₀_sub z (by rw [htop₀_split]; exact List.mem_append_right pop_y hz)))
    refine ⟨lt_of_le_of_ne (Nat.not_lt.mp fun hlt ↦ ?_) hb.2.2.symm, hb.2.1⟩
    rcases List.append_of_mem hz with ⟨u₁, u₂, rfl⟩
    exact hok_y perm123 (by decide)
      ((listContainsPattern_perm123_triple (by omega : y < z) hlt).of_sublist
        (by simp [List.append_assoc]))
  have hbot_cases : bot = [n - 1] ∨ bot = [n - 2] ∨ bot = [n - 1, n - 2] := by
    rcases hx₁_cases with hx₁_max | hx₁_sub
    · have hnil : stk_y = [] := by
        cases stk_y with
        | nil => rfl
        | cons z zs => have := hstk_y_gt z List.mem_cons_self; omega
      exact Or.inl (by simp [bot, hnil, hx₁_def, hx₁_max])
    · rcases stk_y with _ | ⟨z, _ | ⟨z₂, zs⟩⟩
      · exact Or.inr (Or.inl (by simp [bot, hx₁_def, hx₁_sub]))
      · have hz : z = n - 1 := by have := hstk_y_gt z List.mem_cons_self; omega
        exact Or.inr (Or.inr (by simp [bot, hz, hx₁_def, hx₁_sub]))
      · exfalso
        have hz1 : z = n - 1 := by have := hstk_y_gt z List.mem_cons_self; omega
        have hz2 : z₂ = n - 1 := by
          have := hstk_y_gt z₂ (List.mem_cons_of_mem z List.mem_cons_self); omega
        subst hz1; subst hz2
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnod_ybot).2).1 (by simp)
  have hmid_lt_bot : ∀ w ∈ mid_y, ∀ b ∈ bot, w < b := fun w hw b hb ↦ by
    have hw_lt_n1 := hmid_lt_n1 w hw
    have hw_bounds := hbounds w (List.mem_append_right _ hw)
    rcases hbot_cases with hb_eq | hb_eq | hb_eq
    · rw [hb_eq] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    · have hx₁_sub : x₁ = n - 2 := by
        have : x₁ ∈ bot := by simp [bot]
        rw [hb_eq] at this; simpa using this
      rw [hb_eq] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    · have hx₁_sub : x₁ = n - 2 := by
        rcases hx₁_cases with h | h
        · exfalso
          have hnil : stk_y = [] := by
            cases stk_y with
            | nil => rfl
            | cons z _ => have := hstk_y_gt z List.mem_cons_self; omega
          simp [bot, hnil, hx₁_def, h] at hb_eq
        · exact h
      rw [hb_eq] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hb1 | hb2 <;> omega
  have hmid_persists : ∃ top_mid : List ℕ,
      List.StackSortReachable T123_321 (mid_y, y :: bot) ([], top_mid ++ y :: bot) := by
    rcases stackSortWithAux_base_cases T123_321 y bot mid_y [] le_rfl with
      ⟨_, top_mid, hr_m, _⟩ | ⟨_, _, _, z, hmid_eq, _, _, hnot_m⟩
    · exact ⟨top_mid, by simpa using hr_m⟩
    · exfalso; apply hnot_m
      have hz_mid : z ∈ mid_y := by rw [hmid_eq]; simp
      have hz_ge2 := (hbounds z (List.mem_append_right _ hz_mid)).1
      rcases hbot_cases with hb | hb | hb
      · have := hmid_lt_bot z hz_mid (n - 1) (by simp [hb])
        rw [hb]; exact avoids_T123_321_triple_of_not_mono (by omega) (by omega)
      · have := hmid_lt_bot z hz_mid (n - 2) (by simp [hb])
        rw [hb]; exact avoids_T123_321_triple_of_not_mono (by omega) (by omega)
      · have := hmid_lt_bot z hz_mid (n - 2) (by simp [hb])
        rw [hb]
        exact avoids_T123_321_quad_of_peak (by omega) (by omega) (by omega) (by omega)
  rcases hmid_persists with ⟨top_mid, hr_mid⟩
  have hr_mid_lift := stackSortReachable_append_rem hr_mid [xn]
  simp only [List.nil_append] at hr_mid_lift
  rcases stackSortWithAux_eq_of_reachable hr_mid_lift with ⟨out_mid, heq_mid⟩
  have htop_mid_sub : ∀ z ∈ top_mid, z ∈ mid_y := fun z hz ↦ by
    have hm := (List.stackSortWithAux_sublist_of_reachable hr_mid).mem
      (by simp [hz] : z ∈ (top_mid ++ y :: bot).reverse ++ [])
    simp only [List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    have hnod_yb_mid : ((y :: bot).reverse ++ mid_y).Nodup := by
      have hr_ym := (stackSortReachable_append_rem hr_pre (y :: mid_y)).trans
        (by simpa [bot] using stackSortReachable_append_rem hr_push_y₀ mid_y)
      exact hnod_pref.sublist (List.stackSortWith_sublist_of_reachable hr_ym)
    have hnod_tm := List.nodup_reverse.mp (List.nodup_append.mp
      (hnod_yb_mid.sublist (List.stackSortWithAux_sublist_of_reachable hr_mid))).1
    rcases hm with (hb_mem | hy_eq) | h
    · exfalso
      exact disjoint_of_nodup_append hnod_tm hz (List.mem_cons_of_mem y hb_mem)
    · exfalso
      exact disjoint_of_nodup_append hnod_tm hz (hy_eq ▸ List.mem_cons_self)
    · exact h
  have hbot_head_ge : ∃ b₀ bot', bot = b₀ :: bot' ∧ n - 2 ≤ b₀ := by
    rcases hbot_cases with hb | hb | hb
    · exact ⟨n - 1, [], hb, by omega⟩
    · exact ⟨n - 2, [], hb, le_rfl⟩
    · exact ⟨n - 1, [n - 2], hb, by omega⟩
  rcases hbot_head_ge with ⟨b₀, bot', hbot_cons, hb₀_ge⟩
  have hpop_xn : ∀ z ∈ top_mid,
      ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (xn :: z :: (y :: bot)) := fun z hz hall ↦ by
    have hzm := htop_mid_sub z hz
    have hz2 := (hbounds z (List.mem_append_right _ hzm)).1
    have hzb := hmid_lt_bot z hzm b₀ (by simp [hbot_cons])
    exact hall perm123 (by decide)
      ((listContainsPattern_perm123_triple (by omega : xn < z) hzb).of_sublist
        (by rw [hbot_cons]; exact List.Sublist.cons_cons xn (List.Sublist.cons_cons z
          (List.Sublist.cons y (List.Sublist.cons_cons b₀ (List.nil_sublist _))))))
  rcases pop_all_above xn [] (y :: bot) top_mid hpop_xn with ⟨hr_pop_xn, heq_pop_xn⟩
  have hfinal_pair : ∀ (a b : ℕ), (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) →
      List.stackSortWithAux T123_321 [a] (b :: bot) = 1 :: 0 :: bot ∧
      (List.StackSortReachable T123_321 ([a], b :: bot) ([], 0 :: bot) ∨
        List.StackSortReachable T123_321 ([a], b :: bot) ([], 1 :: 0 :: bot)) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hnot01 : ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (0 :: 1 :: bot) := fun hall ↦
        hall perm123 (by decide) ((listContainsPattern_perm123_triple (by decide : 0 < 1)
          (by omega : 1 < b₀)).of_sublist (by
            rw [hbot_cons]
            exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons 1
              (List.Sublist.cons_cons b₀ (List.nil_sublist _)))))
      have hok0 : ∀ π ∈ T123_321, List.ListAvoidsPattern π (0 :: bot) := by
        rcases hbot_cases with hb | hb | hb
        · rw [hb]; exact listAvoidsPattern_T123_321_of_le_two (by simp)
        · rw [hb]; exact listAvoidsPattern_T123_321_of_le_two (by simp)
        · rw [hb]; exact avoids_T123_321_triple_of_not_mono (by omega) (by omega)
      refine ⟨?_, Or.inl ((List.StackSortReachable.pop hnot01).trans
        (List.StackSortReachable.push (Or.inr hok0)))⟩
      rw [List.stackSortWithAux_cons_of_pop T123_321 0 1 [] bot hnot01,
        List.stackSortWithAux_cons_of_push T123_321 0 [] bot (Or.inr hok0),
        List.stackSortWithAux_nil]
    · have hok10 : ∀ π ∈ T123_321, List.ListAvoidsPattern π (1 :: 0 :: bot) := by
        rcases hbot_cases with hb | hb | hb
        · rw [hb]; exact avoids_T123_321_triple_of_not_mono (by omega) (by omega)
        · rw [hb]; exact avoids_T123_321_triple_of_not_mono (by omega) (by omega)
        · rw [hb]
          exact avoids_T123_321_quad_of_peak (by omega) (by omega) (by omega) (by omega)
      refine ⟨?_, Or.inr (List.StackSortReachable.push (Or.inr hok10))⟩
      rw [List.stackSortWithAux_cons_of_push T123_321 1 [] (0 :: bot) (Or.inr hok10),
        List.stackSortWithAux_nil]
  have hpair_xn_y : (xn = 0 ∧ y = 1) ∨ (xn = 1 ∧ y = 0) := by
    rcases hxn_cases with h0 | h1
    · exact Or.inl ⟨h0, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩
  have hpair_y_xn : (y = 0 ∧ xn = 1) ∨ (y = 1 ∧ xn = 0) := by
    rcases hxn_cases with h0 | h1
    · exact Or.inr ⟨by omega, h0⟩
    · exact Or.inl ⟨by omega, h1⟩
  have hr_py_mid : List.StackSortReachable T123_321 (y :: mid_y, top₀ ++ [x₁]) (mid_y, y :: bot) :=
    by simpa [bot] using stackSortReachable_append_rem hr_push_y₀ mid_y
  have hr_m' : List.StackSortReachable T123_321
      (pre_y ++ y :: mid_y, []) ([], top_mid ++ y :: bot) :=
    (stackSortReachable_append_rem hr_pre (y :: mid_y)).trans (hr_py_mid.trans hr_mid)
  have hs_ω : List.stackSortWith T123_321 l =
      (out_pre ++ pop_y ++ out_mid ++ top_mid) ++ 1 :: 0 :: bot := by
    rw [List.stackSortWith_def, hl_split, List.append_assoc]
    dsimp only at heq_pre heq_push_y heq_mid
    simp only [List.nil_append, List.cons_append] at heq_push_y
    rw [heq_pre, List.cons_append, heq_push_y, show stk_y ++ [x₁] = bot from rfl, heq_mid,
      heq_pop_xn, (hfinal_pair xn y hpair_xn_y).1]
    simp [List.append_assoc]
  have hr_final : List.StackSortReachable T123_321 (l, []) ([], 0 :: bot) ∨
      List.StackSortReachable T123_321 (l, []) ([], 1 :: 0 :: bot) := by
    have hr_to_xn : List.StackSortReachable T123_321 (l, []) ([xn], y :: bot) := by
      rw [hl_split]
      exact (stackSortReachable_append_rem hr_m' [xn]).trans (by simpa using hr_pop_xn)
    rcases (hfinal_pair xn y hpair_xn_y).2 with hr0 | hr10
    · exact Or.inl (hr_to_xn.trans hr0)
    · exact Or.inr (hr_to_xn.trans hr10)
  have hfix_pm : ∀ u ∈ pre_y ++ mid_y, swap01 u = u := fun u hu ↦ by
    simp only [pre_y, List.cons_append, List.mem_cons] at hu
    rcases hu with hu_eq | hu'
    · rw [hu_eq]; dsimp only [swap01]; split_ifs <;> omega
    · have := (hbounds u hu').1; dsimp only [swap01]; split_ifs <;> omega
  have hswap_y : swap01 y = xn := by dsimp only [swap01]; split_ifs <;> omega
  have hswap_xn : swap01 xn = y := by dsimp only [swap01]; split_ifs <;> omega
  have hnot01_pref : ¬ (0 ∈ pre_y ++ y :: mid_y ∧ 1 ∈ pre_y ++ y :: mid_y) := by
    rintro ⟨h0, h1⟩
    rcases hxn_cases with hxn0 | hxn1
    · simp only [pre_y, List.cons_append, List.mem_append, List.mem_cons] at h0
      rcases h0 with h | h | h | h
      · omega
      · have := (hbounds 0 (List.mem_append_left _ h)).1; omega
      · omega
      · have := (hbounds 0 (List.mem_append_right _ h)).1; omega
    · simp only [pre_y, List.cons_append, List.mem_append, List.mem_cons] at h1
      rcases h1 with h | h | h | h
      · omega
      · have := (hbounds 1 (List.mem_append_left _ h)).1; omega
      · omega
      · have := (hbounds 1 (List.mem_append_right _ h)).1; omega
  have hu_fix_out : ∀ u ∈ out_pre ++ pop_y ++ out_mid ++ top_mid, swap01 u = u := fun u hu ↦ by
    have hm_all : u ∈ (out_pre ++ pop_y ++ out_mid ++ top_mid) ++ 1 :: 0 :: bot :=
      List.mem_append_left _ hu
    rw [← hs_ω] at hm_all
    have hm_l := List.mem_stackSortWith.mp hm_all
    rw [hl_split] at hm_l
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm_l
    have hu_ne1 : u ≠ 1 := fun h ↦
      disjoint_of_nodup_append (hs_ω ▸ hl_nodup.stackSortWith) hu (h ▸ List.mem_cons_self)
    have hu_ne0 : u ≠ 0 := fun h ↦
      disjoint_of_nodup_append (hs_ω ▸ hl_nodup.stackSortWith) hu
        (h ▸ List.mem_cons_of_mem 1 List.mem_cons_self)
    exact hfix_pm u (by
      rcases hm_l with (h | hu_y | h) | hu_xn
      · exact List.mem_append_left _ h
      · omega
      · exact List.mem_append_right _ h
      · omega)
  have hmap_bot : bot.map swap01 = bot := by
    rcases hbot_cases with hb | hb | hb <;>
      { rw [hb]; dsimp only [List.map, swap01]; split_ifs <;> first | rfl | omega }
  have hmap_top_mid : top_mid.map swap01 = top_mid :=
    map_eq_self_of_forall fun u hu ↦ hu_fix_out u (List.mem_append_right _ hu)
  have h_pref_map : (out_pre ++ pop_y ++ out_mid).map swap01 = out_pre ++ pop_y ++ out_mid :=
    map_eq_self_of_forall fun u hu ↦ hu_fix_out u (List.mem_append_left _ hu)
  have hs_swap :
      List.stackSortWith T123_321 (List.ofFn fun j : Fin n ↦ (swapOneTwo (by omega) ω j).val) =
      (out_pre ++ pop_y ++ out_mid ++ top_mid) ++ 1 :: 0 :: bot := by
    rw [ofFn_swapOneTwo_eq_map_swap01, List.stackSortWith_def,
      show (List.ofFn fun j : Fin n ↦ (ω j).val) = l from rfl, hl_split, List.map_append,
      List.map_cons, List.map_nil, hswap_xn]
    have hnot01_m : ¬ (0 ∈ (pre_y ++ y :: mid_y) ++ [] ∧ 1 ∈ (pre_y ++ y :: mid_y) ++ []) := by
      simpa using hnot01_pref
    have hr_swap_m : List.StackSortReachable T123_321
        ((pre_y ++ y :: mid_y).map swap01, []) ([], top_mid ++ xn :: bot) := by
      have h := stackSortReachable_map_swap01 hr_m' hnot01_m
      have hstk : (top_mid ++ y :: bot).map swap01 = top_mid ++ xn :: bot := by
        simp [hmap_top_mid, hswap_y, hmap_bot]
      simpa only [List.map_nil, hstk] using h
    rcases stackSortWithAux_eq_and_append_of_reachable hr_swap_m [y] with ⟨out_s, heq_s0, heq_sy⟩
    dsimp only at heq_s0 heq_sy
    rw [List.stackSortWithAux_nil] at heq_s0
    simp only [List.nil_append] at heq_sy
    have h_run_swap :
        List.stackSortWithAux T123_321 ((pre_y ++ y :: mid_y).map swap01) [] =
          (out_pre ++ pop_y ++ out_mid) ++ (top_mid ++ xn :: bot) := by
      have h1 := stackSortWithAux_map_swap01 T123_321 (pre_y ++ y :: mid_y) [] le_rfl hnot01_m
      simp only [List.map_nil] at h1
      have h_orig : List.stackSortWithAux T123_321 (pre_y ++ y :: mid_y) [] =
          (out_pre ++ pop_y ++ out_mid) ++ (top_mid ++ y :: bot) := by
        rcases stackSortWithAux_eq_and_append_of_reachable hr_m' [xn] with ⟨o_m, ho_m, ho_m'⟩
        dsimp only at ho_m ho_m' heq_pre heq_push_y heq_mid
        rw [List.stackSortWithAux_nil] at ho_m
        simp only [List.nil_append] at ho_m'
        simp only [List.nil_append, List.cons_append] at heq_push_y
        have h2 : o_m ++ List.stackSortWithAux T123_321 [xn] (top_mid ++ y :: bot) =
            (out_pre ++ pop_y ++ out_mid) ++
              List.stackSortWithAux T123_321 [xn] (top_mid ++ y :: bot) := by
          rw [← ho_m', List.append_assoc, heq_pre, List.cons_append, heq_push_y,
            show stk_y ++ [x₁] = bot from rfl, heq_mid]
          simp [List.append_assoc]
        rw [ho_m, List.append_inj_left' h2 rfl]
      rw [h1, h_orig]
      simp only [List.map_append, List.map_cons, h_pref_map, hmap_top_mid, hswap_y, hmap_bot]
    have hout_s_eq : out_s = out_pre ++ pop_y ++ out_mid :=
      List.append_inj_left' (heq_s0.symm.trans h_run_swap) rfl
    have hpop_y_swap : ∀ z ∈ top_mid,
        ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (y :: z :: (xn :: bot)) := fun z hz hall ↦ by
      have hzm := htop_mid_sub z hz
      have hz2 := (hbounds z (List.mem_append_right _ hzm)).1
      have hzb := hmid_lt_bot z hzm b₀ (by simp [hbot_cons])
      exact hall perm123 (by decide)
        ((listContainsPattern_perm123_triple (by omega : y < z) hzb).of_sublist
          (by rw [hbot_cons]; exact sublist_triple_of_append [] [] [xn] bot' y z b₀))
    rcases pop_all_above y [] (xn :: bot) top_mid hpop_y_swap with ⟨_, heq_pop_y'⟩
    rw [heq_sy, hout_s_eq, heq_pop_y', (hfinal_pair y xn hpair_y_xn).1]
    simp [List.append_assoc]
  exact ⟨out_pre ++ pop_y ++ out_mid ++ top_mid, bot, hbot_cases, hs_ω, hs_swap, hr_final⟩

/-- For `n ≥ 5` and `ω ∈ Sort_n(123, 321)`, value `1` immediately precedes value `0` in
`s_{123, 321}(ω)`. -/
theorem idx_two_eq_idx_one_sub_one {n : ℕ} (hn : 5 ≤ n) {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ pairMachineSortable n perm123 perm321) :
    let s := stackSortWith {PatternPerm.perm123, PatternPerm.perm321} ω
    (s.symm ⟨1, by omega⟩).val + 1 = (s.symm ⟨0, by omega⟩).val := by
  rcases stackSortWith_ofFn_eq_pair10 hn hω with ⟨pref_s, bot, _, hs_eq, _, _⟩
  dsimp only
  set s := stackSortWith {PatternPerm.perm123, PatternPerm.perm321} ω
  have hs_ofFn : (List.ofFn fun j : Fin n ↦ (s j).val) =
      List.stackSortWith T123_321 (List.ofFn fun j : Fin n ↦ (ω j).val) := by
    refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
    rw [List.getElem_ofFn, val_stackSortWith]
  have hnod : (pref_s ++ 1 :: 0 :: bot).Nodup := by
    rw [← hs_eq, ← hs_ofFn]; exact ofFn_nodup s
  have h1_not : 1 ∉ pref_s := fun h ↦ disjoint_of_nodup_append hnod h List.mem_cons_self
  have h0_not : 0 ∉ pref_s := fun h ↦
    disjoint_of_nodup_append hnod h (List.mem_cons_of_mem 1 List.mem_cons_self)
  rw [← idxOf_ofFn_eq_symm (by omega) s, ← idxOf_ofFn_eq_symm (by omega) s, hs_ofFn, hs_eq,
    List.idxOf_append_of_notMem h1_not, List.idxOf_append_of_notMem h0_not,
    List.idxOf_cons_self, List.idxOf_cons_ne _ (by decide : (1 : ℕ) ≠ 0), List.idxOf_cons_self]

/-- For `n ≥ 5` and `ω ∈ Sort_n(123, 321)`, swapping values `0` and `1` leaves `s_{123, 321}(ω)`
invariant. -/
theorem stackSortWith_swapOneTwo {n : ℕ} (hn : 5 ≤ n) {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ pairMachineSortable n perm123 perm321) :
    stackSortWith {PatternPerm.perm123, PatternPerm.perm321} (swapOneTwo (by omega) ω) =
      stackSortWith {PatternPerm.perm123, PatternPerm.perm321} ω := by
  rcases stackSortWith_ofFn_eq_pair10 hn hω with ⟨pref_s, bot, _, hs₁, hs₂, _⟩
  ext i; rw [val_stackSortWith, val_stackSortWith]
  simpa using congrArg (fun l : List ℕ ↦ l[i.val]?) (hs₂.trans hs₁.symm)

/-! ### Sharpness of `5 ≤ n` at `n = 4` -/

/-- The permutation `3241` on `Fin 4` (`[2, 1, 3, 0]` in 0-indexed values). -/
def perm3241_fin4 : Equiv.Perm (Fin 4) :=
  PatternPerm.sizeEquiv 4 (by decide)
    ⟨PatternPerm.ofList [3, 2, 4, 1] (by decide) (by decide) (by decide), rfl⟩

/-- Concrete `n = 4` witness showing that `5 ≤ n` is sharp for `idx_max_lt_min_idx_one_two` and
`stackSortWith_swapOneTwo`: `perm3241_fin4` belongs to `Sort_4(123, 321)`, its maximum value `3`
appears after value `1`, and `swapOneTwo _ perm3241_fin4` does not belong to `Sort_4(123, 321)`. -/
theorem sharpness_five_le_fin4 :
    perm3241_fin4 ∈ pairMachineSortable 4 perm123 perm321 ∧
      ¬ ((perm3241_fin4.symm ⟨3, by decide⟩).val <
        min (perm3241_fin4.symm ⟨0, by decide⟩).val (perm3241_fin4.symm ⟨1, by decide⟩).val) ∧
      swapOneTwo (by decide) perm3241_fin4 ∉ pairMachineSortable 4 perm123 perm321 := by
  decide

end Papers.arxiv_2308_09344
