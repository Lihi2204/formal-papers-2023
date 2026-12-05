module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Li, Suho Oh, Edward Richmond, Grace
   Yan, Kimberley You, "Demazure Product of Permutations and Hopping", arXiv:2303.03618,
   https://arxiv.org/abs/2303.03618, DOI: https://doi.org/10.37236/11983. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03618.TypeBHopping

/-!
# Type-B Simple Hopping, Left Subwords, and Cyclic-Block Demazure Formula

This module formalizes the type-`B` simple-reflection hopping identity, type-`B` left subwords
`w ↖ i`, and the cyclic-block Demazure hopping formulas from Section 4 of Tina Li, Suho Oh,
Edward Richmond, Grace Yan, and Kimberley You, *Demazure Product of Permutations and Hopping*
(`arXiv:2303.03618`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_03618.hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB`,
  `Papers.arxiv_2303_03618.demazureMul_simpleB_foldIdxB`,
  `Papers.arxiv_2303_03618.demazureMul_simpleB_lt`,
  `Papers.arxiv_2303_03618.demazureMul_simpleB_last`: type-`B` simple hopping formula
  `s_i ⋆ v = h_{i, [i+1]}(s_i v)` across all folded generator indices.
* `Papers.arxiv_2303_03618.leftSubwordB`, `Papers.arxiv_2303_03618.leftSubwordB_def`,
  `Papers.arxiv_2303_03618.mem_leftSubwordB`, `Papers.arxiv_2303_03618.nodup_leftSubwordB`,
  `Papers.arxiv_2303_03618.hopB_filter_leftSubwordB`,
  `Papers.arxiv_2303_03618.leftSubwordB_example_one`,
  `Papers.arxiv_2303_03618.leftSubwordB_example_two`: type-`B` left subword `w ↖ a` and the
  worked `B_5` examples.
* `Papers.arxiv_2303_03618.cycB_succ_left`, `Papers.arxiv_2303_03618.lengthB_cycB`,
  `Papers.arxiv_2303_03618.hopB_singleton_mul_hopB_cons`,
  `Papers.arxiv_2303_03618.demazureMul_cycB_of_add_lt`,
  `Papers.arxiv_2303_03618.leftSubwordB_cycB_of_add_le`,
  `Papers.arxiv_2303_03618.demazureMul_cycB_of_add_le`,
  `Papers.arxiv_2303_03618.demazureMul_cycB_of_ge_last`: cyclic-block left recurrence,
  Coxeter length, hopping-list composition, and sharp cyclic-block Demazure formulas.
* `Papers.arxiv_2303_03618.prop_b_cyclehop_mid_counterexample`,
  `Papers.arxiv_2303_03618.prop_b_cyclehop_wrap_counterexample`,
  `Papers.arxiv_2303_03618.prop_b_cyclehop_leftSubwordB_counterexample`,
  `Papers.arxiv_2303_03618.not_exists_sorted_list_demazureMul_cycB_finTwo`,
  `Papers.arxiv_2303_03618.demazureMul_cycB_finTwo_wrap`: counterexamples to the paper's
  stated list `[i+1, ..., j+1]` and to any weakly increasing list in `B_2` at `cycB 2 0 3`,
  together with the non-monotone list `[1, 3, 2]` that succeeds on `cycB 2 0 3`.

## Source correspondence

From `main.tex` (`arXiv:2303.03618`, lines 638–674):
* `\label{lem:b_simplehop}`: `demazureMul_simpleB_lt`, `demazureMul_simpleB_last`,
  `demazureMul_simpleB_foldIdxB`.
* `\label{prop:b_cyclehop}`: `demazureMul_cycB_of_add_lt`, `demazureMul_cycB_of_add_le`,
  `demazureMul_cycB_of_ge_last`, and erratum counterexamples.
* Type-`B` left subword `w ↖ i` (lines 672–673): `leftSubwordB`, `leftSubwordB_example_one`,
  `leftSubwordB_example_two`.

## Formalization Notes

* `\label{prop:b_cyclehop}`: The paper's stated hopping list `[i+1, ..., j+1]` fails both at
  1-based `j = n` (`i + b = n`, 0-based generator index `n - 1`;
  `prop_b_cyclehop_mid_counterexample`) and for blocks wrapping past `n - 1` (0-based; 1-based `n`,
  `prop_b_cyclehop_wrap_counterexample`). At `i + b = n`, the sharp list is
  `leftSubwordB (cycB n i b) ⟨i, _⟩ = [i+1, ..., n-1, 2n-1-i]` (`demazureMul_cycB_of_add_le`).
  When `i < n - 1` and `i + b > n`, even `leftSubwordB` fails
  (`prop_b_cyclehop_leftSubwordB_counterexample`) and no weakly increasing list works on
  `cycB 2 0 3` (`not_exists_sorted_list_demazureMul_cycB_finTwo`), although the reordered
  list `[1, 3, 2]` does satisfy the identity for `cycB 2 0 3` (`demazureMul_cycB_finTwo_wrap`).
-/

public section

namespace Papers.arxiv_2303_03618

section SimpleHopB

private lemma foldIdxB_congr {n k₁ k₂ : ℕ} (h₁ : k₁ < 2 * n - 1) (h₂ : k₂ < 2 * n - 1)
    (heq : k₁ = k₂) : foldIdxB n k₁ h₁ = foldIdxB n k₂ h₂ := by
  subst heq
  rfl

/-- `hopUnfoldStep ⟨k, _⟩ ⟨k + 1, _⟩` coincides with the unfolded simple reflection
`unfoldB n (simpleB n (foldIdxB n k hk))`. -/
theorem hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB {n k : ℕ} (hk : k < 2 * n - 1) :
    hopUnfoldStep ⟨k, by omega⟩ ⟨k + 1, by omega⟩ =
      unfoldB n (simpleB n (foldIdxB n k hk)) := by
  rw [hopUnfoldStep_def, foldIdxB_def]
  apply Equiv.ext
  intro x
  apply Fin.ext
  have hxlt := x.isLt
  by_cases hkn : k < n
  · rw [dite_eq_left hkn]
    by_cases hlast : k = n - 1
    · have hrev : Fin.rev (⟨k, by omega⟩ : Fin (2 * n)) = ⟨k + 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hidx : (⟨k, hkn⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hlast
      rw [ite_eq_left hrev, hidx, unfoldB_simpleB_last n (by omega),
        TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.val_transposition_apply]
      simp only [Equiv.swap_apply_def, apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff]
      split_ifs <;> omega
    · have hrev : Fin.rev (⟨k, by omega⟩ : Fin (2 * n)) ≠ ⟨k + 1, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_rev] at hv
        omega
      rw [ite_eq_right hrev, unfoldB_simpleB_lt n (by dsimp; omega),
        TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply,
        TauCeti.BraidGroup.val_transposition_apply, Equiv.swap_apply_def,
        apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff, Fin.val_rev]
      split_ifs <;> omega
  · rw [dite_eq_right hkn]
    have hrev : Fin.rev (⟨k, by omega⟩ : Fin (2 * n)) ≠ ⟨k + 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_rev] at hv
      omega
    rw [ite_eq_right hrev, unfoldB_simpleB_lt n (by dsimp; omega),
      TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply,
      TauCeti.BraidGroup.val_transposition_apply, Equiv.swap_apply_def,
      apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega

/-- Type-`B` simple-reflection Demazure hopping for any folded
generator index `k < 2 * n - 1`:
`s_{foldIdxB n k hk} ⋆ v = h_{k, [k + 1]}(s_{foldIdxB n k hk} * v)`. -/
theorem demazureMul_simpleB_foldIdxB {n k : ℕ} (hk : k < 2 * n - 1) (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul (simpleB n (foldIdxB n k hk)) v =
      hopB ⟨k, by omega⟩ [⟨k + 1, by omega⟩] (simpleB n (foldIdxB n k hk) * v) := by
  let cs := signedPermCoxeterSystem n
  let i := foldIdxB n k hk
  let t₀ : Fin (2 * n) := ⟨k, by omega⟩
  let t₁ : Fin (2 * n) := ⟨k + 1, by omega⟩
  have hlt01 : t₀ < t₁ := Fin.lt_def.mpr (by dsimp [t₀, t₁]; omega)
  have hs_eq : unfoldB n (simpleB n i) = hopUnfoldStep t₀ t₁ :=
    (hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB hk).symm
  have hmul : unfoldB n (simpleB n i * v) = hopUnfoldStep t₀ t₁ * unfoldB n v := by
    rw [map_mul, hs_eq]
  have hsymm0 : (unfoldB n (simpleB n i * v)).symm t₀ = (unfoldB n v).symm t₁ := by
    rw [hmul, hopUnfoldStep_symm_fst]
  have hsymm1 : (unfoldB n (simpleB n i * v)).symm t₁ = (unfoldB n v).symm t₀ := by
    rw [hmul, hopUnfoldStep_symm_snd]
  have hdesc : cs.IsLeftDescent v i ↔ (unfoldB n v).symm t₁ < (unfoldB n v).symm t₀ := by
    rw [isLeftDescent_signedPermCoxeterSystem_iff, map_inv]
    change (unfoldB n v).symm ⟨i.val + 1, by omega⟩ <
        (unfoldB n v).symm ⟨i.val, by omega⟩ ↔ _
    have hi_val : i.val = if k < n then k else 2 * n - 2 - k := by
      dsimp [i]
      rw [foldIdxB_def]
      split_ifs <;> rfl
    by_cases hkn : k < n
    · have hi0 : (⟨i.val, by omega⟩ : Fin (2 * n)) = t₀ := by
        apply Fin.ext; dsimp [t₀]; rw [hi_val, ite_eq_left hkn]
      have hi1 : (⟨i.val + 1, by omega⟩ : Fin (2 * n)) = t₁ := by
        apply Fin.ext; dsimp [t₁]; rw [hi_val, ite_eq_left hkn]
      rw [hi0, hi1]
    · have hi0 : (⟨i.val, by omega⟩ : Fin (2 * n)) = Fin.rev t₁ := by
        ext; dsimp [t₁]; rw [hi_val, ite_eq_right hkn]; omega
      have hi1 : (⟨i.val + 1, by omega⟩ : Fin (2 * n)) = Fin.rev t₀ := by
        ext; dsimp [t₀]; rw [hi_val, ite_eq_right hkn]; omega
      rw [hi0, hi1]
      have hrev_symm : ∀ x : Fin (2 * n),
          (unfoldB n v).symm (Fin.rev x) = Fin.rev ((unfoldB n v).symm x) := by
        intro x
        apply (unfoldB n v).injective
        rw [(unfoldB n v).apply_symm_apply, unfoldB_apply_rev, (unfoldB n v).apply_symm_apply]
      rw [hrev_symm t₀, hrev_symm t₁, Fin.lt_def, Fin.lt_def, Fin.val_rev, Fin.val_rev]
      have ha := ((unfoldB n v).symm t₀).isLt
      have hb := ((unfoldB n v).symm t₁).isLt
      omega
  change cs.demazureMul (simpleB n i) v = hopB t₀ [t₁] (simpleB n i * v)
  conv_lhs => rw [← signedPermCoxeterSystem_simple n i, cs.simple_demazureMul]
  rw [hopB_singleton, hsymm0, hsymm1]
  by_cases hd : cs.IsLeftDescent v i
  · have hcond : t₀ < t₁ ∧ (unfoldB n v).symm t₁ < (unfoldB n v).symm t₀ :=
      ⟨hlt01, hdesc.mp hd⟩
    rw [cs.demazureLeftStep_of_isLeftDescent hd, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      hmul, ← mul_assoc, hopUnfoldStep_mul_self, one_mul, foldB_unfoldB]
  · have hcond : ¬ (t₀ < t₁ ∧ (unfoldB n v).symm t₁ < (unfoldB n v).symm t₀) :=
      fun h ↦ hd (hdesc.mpr h.2)
    rw [cs.demazureLeftStep_of_not_isLeftDescent hd,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), signedPermCoxeterSystem_simple]

/-- Type-`B` simple-reflection Demazure hopping for `i < n - 1`:
`s_i ⋆ v = h_{i, [i + 1]}(s_i * v)`. -/
theorem demazureMul_simpleB_lt {n : ℕ} {i : Fin n} (hi : i.val < n - 1) (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul (simpleB n i) v =
      hopB ⟨i.val, by omega⟩ [⟨i.val + 1, by omega⟩] (simpleB n i * v) := by
  have hk : i.val < 2 * n - 1 := Nat.lt_of_lt_of_le hi (by omega)
  have hfold : foldIdxB n i.val hk = i := by
    apply Fin.ext
    rw [foldIdxB_def, dite_eq_left i.isLt]
  have h := demazureMul_simpleB_foldIdxB hk v
  rwa [hfold] at h

/-- Type-`B` simple-reflection Demazure hopping for the last
generator `n - 1`: `s_{n-1} ⋆ v = h_{n-1, [n]}(s_{n-1} * v)`. -/
theorem demazureMul_simpleB_last {n : ℕ} (hn : 0 < n) (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul (simpleB n ⟨n - 1, by omega⟩) v =
      hopB ⟨n - 1, by omega⟩ [⟨n, by omega⟩] (simpleB n ⟨n - 1, by omega⟩ * v) := by
  have hk : n - 1 < 2 * n - 1 := by omega
  have hfold : foldIdxB n (n - 1) hk = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    rw [foldIdxB_def, dite_eq_left (by omega)]
  have hsucc : (⟨(n - 1) + 1, by omega⟩ : Fin (2 * n)) = ⟨n, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have h := demazureMul_simpleB_foldIdxB hk v
  rwa [hfold, hsucc] at h

end SimpleHopB

section LeftSubwordB

/-- The type-`B` left subword `w ↖ a` (`main.tex` lines 672–673): elements appearing strictly
to the left of `a` in `unfoldB n w` that lie in `(a, 2 * n - 1 - a]` (corresponding to numbers
greater than `a + 1` or at most `-(a + 1)` in 1-based notation). -/
def leftSubwordB {n : ℕ} (w : SignedPerm n) (a : Fin n) : List (Fin (2 * n)) :=
  ((List.finRange (2 * n)).map (unfoldB n w)).filter fun x ↦
    decide ((unfoldB n w).symm x < (unfoldB n w).symm ⟨a.val, by omega⟩ ∧
      a.val < x.val ∧ x.val ≤ 2 * n - 1 - a.val)

/-- Definitional unfolding of `leftSubwordB`. -/
theorem leftSubwordB_def {n : ℕ} (w : SignedPerm n) (a : Fin n) :
    leftSubwordB w a =
      ((List.finRange (2 * n)).map (unfoldB n w)).filter fun x ↦
        decide ((unfoldB n w).symm x < (unfoldB n w).symm ⟨a.val, by omega⟩ ∧
          a.val < x.val ∧ x.val ≤ 2 * n - 1 - a.val) := (rfl)

/-- Membership characterization for `leftSubwordB w a`. -/
@[simp] theorem mem_leftSubwordB {n : ℕ} {w : SignedPerm n} {a : Fin n} {x : Fin (2 * n)} :
    x ∈ leftSubwordB w a ↔
      (unfoldB n w).symm x < (unfoldB n w).symm ⟨a.val, by omega⟩ ∧
        a.val < x.val ∧ x.val ≤ 2 * n - 1 - a.val := by
  rw [leftSubwordB_def, List.mem_filter, List.mem_map]
  simp only [List.mem_finRange, true_and, decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  exact ⟨(unfoldB n w).symm x, (unfoldB n w).apply_symm_apply x⟩

/-- `leftSubwordB w a` has no duplicate elements. -/
theorem nodup_leftSubwordB {n : ℕ} (w : SignedPerm n) (a : Fin n) :
    (leftSubwordB w a).Nodup :=
  ((List.nodup_finRange (2 * n)).map (unfoldB n w).injective).filter _

/-- Filtering the elements strictly left of `a` in `unfoldB n w` satisfying
`x.val ≤ 2 * n - 1 - a.val` yields the same hopping operator as `hopB a (leftSubwordB w a)`. -/
theorem hopB_filter_leftSubwordB {n : ℕ} (w u : SignedPerm n) (a : Fin n) :
    hopB ⟨a.val, by omega⟩
        (((List.finRange (2 * n)).map (unfoldB n w)).filter fun x ↦
          decide ((unfoldB n w).symm x < (unfoldB n w).symm ⟨a.val, by omega⟩ ∧
            x.val ≤ 2 * n - 1 - a.val)) u =
      hopB ⟨a.val, by omega⟩ (leftSubwordB w a) u := by
  rw [← hopB_filter_gt, List.filter_filter, leftSubwordB_def]
  congr 2
  funext x
  simp only [Bool.decide_and, Fin.lt_def]
  rw [Bool.and_left_comm]

private lemma val_unfoldB_apply {n : ℕ} (w : SignedPerm n) (x : Fin (2 * n)) :
    (unfoldB n w x).val =
      if h : x.val < n then
        let k : Fin n := ⟨x.val, h⟩
        if w.sign k then 2 * n - 1 - (w.perm k).val else (w.perm k).val
      else
        let k : Fin n := ⟨2 * n - 1 - x.val, by omega⟩
        if w.sign k then (w.perm k).val else 2 * n - 1 - (w.perm k).val := by
  by_cases hx : x.val < n
  · have heq : x = ⟨(⟨x.val, hx⟩ : Fin n).val, by omega⟩ := Fin.ext rfl
    have hu := unfoldB_apply_castPos n w ⟨x.val, hx⟩
    rw [← heq] at hu
    rw [dite_eq_left hx, hu]
    by_cases hs : w.sign ⟨x.val, hx⟩ = true
    · simp [hs, Fin.val_rev]; omega
    · simp [hs]
  · have heq : x = Fin.rev ⟨(⟨2 * n - 1 - x.val, by omega⟩ : Fin n).val, by omega⟩ := by
      ext; simp; omega
    have hu := unfoldB_apply_castPos n w ⟨2 * n - 1 - x.val, by omega⟩
    have hrev := unfoldB_apply_rev n w ⟨(⟨2 * n - 1 - x.val, by omega⟩ : Fin n).val, by omega⟩
    rw [← heq] at hrev
    rw [dite_eq_right hx, hrev, hu]
    by_cases hs : w.sign ⟨2 * n - 1 - x.val, by omega⟩ = true
    · simp [hs]
    · simp [hs]; omega

private lemma unfoldB_example_B5 :
    let w : SignedPerm 5 :=
      ⟨{ toFun := ![4, 2, 0, 1, 3], invFun := ![2, 3, 1, 4, 0],
         left_inv := by decide, right_inv := by decide }, ![true, false, false, true, false]⟩
    unfoldB 5 w = ⟨![5, 2, 0, 8, 3, 6, 1, 9, 7, 4], ![2, 6, 1, 4, 9, 0, 5, 8, 3, 7],
      by decide, by decide⟩ := by
  intro w
  ext i
  rw [val_unfoldB_apply]
  fin_cases i <;> decide

/-- Worked `B_5` example 1 from `main.tex` line 673: for `w = [-5, 3, 1, -2, 4]`,
`w ↖ 0 = [5, 2]` (`[-5, 3]`). -/
theorem leftSubwordB_example_one :
    let w : SignedPerm 5 :=
      ⟨{ toFun := ![4, 2, 0, 1, 3], invFun := ![2, 3, 1, 4, 0],
         left_inv := by decide, right_inv := by decide }, ![true, false, false, true, false]⟩
    leftSubwordB w 0 = [5, 2] := by
  intro w
  rw [leftSubwordB_def, unfoldB_example_B5]
  decide

/-- Worked `B_5` example 2 from `main.tex` line 673: for `w = [-5, 3, 1, -2, 4]`,
`w ↖ 1 = [5, 2, 8, 3, 6]` (`[-5, 3, -2, 4, -4]`). -/
theorem leftSubwordB_example_two :
    let w : SignedPerm 5 :=
      ⟨{ toFun := ![4, 2, 0, 1, 3], invFun := ![2, 3, 1, 4, 0],
         left_inv := by decide, right_inv := by decide }, ![true, false, false, true, false]⟩
    leftSubwordB w 1 = [5, 2, 8, 3, 6] := by
  intro w
  rw [leftSubwordB_def, unfoldB_example_B5]
  decide

end LeftSubwordB

section CycleHopB

/-- Left recurrence for `cycB`: `cycB n i (b + 1) = simpleB n (foldIdxB n i _) * cycB n (i + 1) b`
when `i + b < 2 * n - 1`. -/
theorem cycB_succ_left {n i b : ℕ} (h : i + b < 2 * n - 1) :
    cycB n i (b + 1) = simpleB n (foldIdxB n i (by omega)) * cycB n (i + 1) b := by
  induction b with
  | zero =>
    rw [cycB_succ_lt h, cycB_zero, cycB_zero, one_mul, mul_one]
    exact congrArg (simpleB n) (foldIdxB_congr (by omega) (by omega) (by omega))
  | succ b ih =>
    rw [cycB_succ_lt h, ih (by omega), mul_assoc, cycB_succ_lt (by omega)]
    have hfi : foldIdxB n (i + (b + 1)) h = foldIdxB n (i + 1 + b) (by omega) :=
      foldIdxB_congr (by omega) (by omega) (by omega)
    rw [hfi]

private lemma lengthB_cycB_of_lt {n i b : ℕ} (hi : i < n) (hib : i + b < 2 * n) :
    lengthB n (cycB n i b) = b := by
  induction b with
  | zero => simp [cycB_zero]
  | succ b ih =>
    have hlt : i + b < 2 * n - 1 := by omega
    rw [cycB_succ_lt hlt, ← signedPermCoxeterSystem_length, ← signedPermCoxeterSystem_simple]
    have hnd : ¬ (signedPermCoxeterSystem n).IsRightDescent (cycB n i b)
        (foldIdxB n (i + b) hlt) := by
      rw [isRightDescent_signedPermCoxeterSystem_iff, Fin.not_lt, Fin.le_iff_val_le_val,
        foldIdxB_def]
      by_cases hbn : i + b < n
      · rw [dite_eq_left hbn]
        dsimp only
        have h1 : (unfoldB n (cycB n i b) ⟨i + b, by omega⟩).val = i :=
          congrArg Fin.val (unfoldB_cycB_apply_add n i b hi (by omega))
        have h2 : (unfoldB n (cycB n i b) ⟨i + b + 1, by omega⟩).val =
            if i + b + 1 = n then 2 * n - 1 - i else i + b + 1 := by
          rw [unfoldB_cycB n i b hi (by omega)]
          dsimp only
          split_ifs <;> omega
        rw [h1, h2]
        split_ifs <;> omega
      · rw [dite_eq_right hbn]
        dsimp only
        have heq1 : (⟨2 * n - 2 - (i + b) + 1, by omega⟩ : Fin (2 * n)) =
            Fin.rev ⟨i + b, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        have h1 : (unfoldB n (cycB n i b) ⟨2 * n - 2 - (i + b) + 1, by omega⟩).val =
            2 * n - 1 - i := by
          rw [heq1, unfoldB_cycB_apply_rev_add n i b hi (by omega), Fin.val_rev]
          dsimp only; omega
        have h2 : (unfoldB n (cycB n i b) ⟨2 * n - 2 - (i + b), by omega⟩).val ≤ n - 1 := by
          rw [unfoldB_cycB n i b hi (by omega)]
          dsimp only
          split_ifs <;> omega
        rw [h1]
        omega
    rw [(signedPermCoxeterSystem n).not_isRightDescent_iff.mp hnd,
      signedPermCoxeterSystem_length, ih (by omega)]

private lemma cycB_eq_inv_of_ge {n i b : ℕ} (hi : n ≤ i) (hib : i + b < 2 * n) :
    cycB n i b = (cycB n (2 * n - 1 - (i + b)) b)⁻¹ := by
  induction b generalizing i with
  | zero => simp [cycB_zero]
  | succ b ih =>
    have h1 : i + b < 2 * n - 1 := by omega
    have h0 : i < 2 * n - 1 := by omega
    have h2 : (2 * n - 1 - (i + (b + 1))) + b < 2 * n - 1 := by omega
    rw [cycB_succ_left h1, ih (by omega) (by omega)]
    have hsucc := congrArg Inv.inv (cycB_succ_lt h2)
    rw [mul_inv_rev] at hsucc
    have heq_idx : foldIdxB n i h0 = foldIdxB n ((2 * n - 1 - (i + (b + 1))) + b) h2 := by
      apply Fin.ext
      rw [foldIdxB_def, foldIdxB_def, dite_eq_right (by omega), dite_eq_left (by omega)]
      dsimp only
      omega
    have hinv_simp : (simpleB n (foldIdxB n ((2 * n - 1 - (i + (b + 1))) + b) h2))⁻¹ =
        simpleB n (foldIdxB n i h0) := by
      rw [← heq_idx]
      exact inv_eq_of_mul_eq_one_left (simpleB_mul_self n _)
    have harg : 2 * n - 1 - (i + 1 + b) = 2 * n - 1 - (i + (b + 1)) := by omega
    rw [hsucc, hinv_simp, harg]

/-- For `i + b < 2 * n`, the type-`B` Coxeter length of `cycB n i b` is `b`. -/
@[simp] theorem lengthB_cycB {n i b : ℕ} (hib : i + b < 2 * n) :
    lengthB n (cycB n i b) = b := by
  by_cases hi : i < n
  · exact lengthB_cycB_of_lt hi hib
  · rw [cycB_eq_inv_of_ge (by omega) hib, ← signedPermCoxeterSystem_length,
      CoxeterSystem.length_inv, signedPermCoxeterSystem_length]
    exact lengthB_cycB_of_lt (by omega) (by omega)

private lemma hopUnfoldStep_map_lt {n k : ℕ} (hk : k < 2 * n - 1) {q : Fin (2 * n)}
    (hq1 : (⟨k + 1, by omega⟩ : Fin (2 * n)) < q) :
    (⟨k, by omega⟩ : Fin (2 * n)) < hopUnfoldStep ⟨k, by omega⟩ ⟨k + 1, by omega⟩ q := by
  rw [hopUnfoldStep_def, Fin.lt_def]
  have hqlt := q.isLt
  have hq_val : k + 1 < q.val := hq1
  split_ifs
  · simp only [Equiv.swap_apply_def, apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff]
    split_ifs <;> omega
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega

private lemma hopStepB_cons_of_lt {n k : ℕ} (hk : k < 2 * n - 1) {L : List (Fin (2 * n))}
    (hL_gt : ∀ q ∈ L, (⟨k + 1, by omega⟩ : Fin (2 * n)) < q) (σ : Equiv.Perm (Fin (2 * n))) :
    (hopStepB ⟨k + 1, by omega⟩ L (unfoldB n (simpleB n (foldIdxB n k hk)) * σ)).map
        (unfoldB n (simpleB n (foldIdxB n k hk))) =
      hopStepB ⟨k, by omega⟩ (L.map (unfoldB n (simpleB n (foldIdxB n k hk)))) σ := by
  let t₀ : Fin (2 * n) := ⟨k, by omega⟩
  let t₁ : Fin (2 * n) := ⟨k + 1, by omega⟩
  let s := unfoldB n (simpleB n (foldIdxB n k hk))
  have hs_eq : s = hopUnfoldStep t₀ t₁ := (hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB hk).symm
  have hs2 : s * s = 1 := by rw [hs_eq, hopUnfoldStep_mul_self]
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs2
  have hsymm_t1 : (s * σ).symm t₁ = σ.symm t₀ := by rw [hs_eq, hopUnfoldStep_symm_snd]
  rw [hopStepB_def, hopStepB_def, ← List.map_reverse]
  change (L.reverse.find? fun q ↦ decide (t₁ < q ∧ (s * σ).symm t₁ < (s * σ).symm q)).map s =
    (L.reverse.map s).find? fun r ↦ decide (t₀ < r ∧ σ.symm t₀ < σ.symm r)
  suffices hgen : ∀ M : List (Fin (2 * n)), (∀ q ∈ M, t₁ < q) →
      (M.find? fun q ↦ decide (t₁ < q ∧ (s * σ).symm t₁ < (s * σ).symm q)).map s =
        (M.map s).find? fun r ↦ decide (t₀ < r ∧ σ.symm t₀ < σ.symm r) by
    exact hgen L.reverse (fun q hq ↦ hL_gt q (List.mem_reverse.mp hq))
  intro M hM
  induction M with
  | nil => rfl
  | cons q M ih =>
    have hq1 : t₁ < q := hM q (by simp)
    have hsymm_q : (s * σ).symm q = σ.symm (s q) := by
      change (s * σ)⁻¹ q = σ.symm (s q)
      rw [mul_inv_rev, Equiv.Perm.mul_apply, hs_inv]
      rfl
    have hsq_gt : t₀ < s q := by
      rw [hs_eq]; exact hopUnfoldStep_map_lt hk hq1
    have hpred : decide (t₁ < q ∧ (s * σ).symm t₁ < (s * σ).symm q) =
        decide (t₀ < s q ∧ σ.symm t₀ < σ.symm (s q)) := by
      rw [hsymm_t1, hsymm_q]
      simp only [decide_eq_decide]
      exact ⟨fun h ↦ ⟨hsq_gt, h.2⟩, fun h ↦ ⟨hq1, h.2⟩⟩
    rw [List.find?_cons, List.map_cons, List.find?_cons, hpred]
    cases decide (t₀ < s q ∧ σ.symm t₀ < σ.symm (s q)) with
    | true => rfl
    | false => exact ih (fun r hr ↦ hM r (by simp [hr]))

/-- Merging a singleton left hop `hopB ⟨k, _⟩ [⟨k + 1, _⟩]` conjugated by
`simpleB n (foldIdxB n k hk)` into `hopB ⟨k, _⟩ (⟨k + 1, _⟩ :: L.map s)` whenever
`∀ q ∈ L, ⟨k + 1, _⟩ < q`. -/
theorem hopB_singleton_mul_hopB_cons {n k : ℕ} (hk : k < 2 * n - 1)
    {L : List (Fin (2 * n))} (hL_gt : ∀ q ∈ L, (⟨k + 1, by omega⟩ : Fin (2 * n)) < q)
    (u : SignedPerm n) :
    hopB ⟨k, by omega⟩ [⟨k + 1, by omega⟩]
        (simpleB n (foldIdxB n k hk) * hopB ⟨k + 1, by omega⟩ L
          (simpleB n (foldIdxB n k hk) * u)) =
      hopB ⟨k, by omega⟩
        (⟨k + 1, by omega⟩ :: L.map (unfoldB n (simpleB n (foldIdxB n k hk)))) u := by
  let t₀ : Fin (2 * n) := ⟨k, by omega⟩
  let t₁ : Fin (2 * n) := ⟨k + 1, by omega⟩
  let s := unfoldB n (simpleB n (foldIdxB n k hk))
  have hs_eq : s = hopUnfoldStep t₀ t₁ := (hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB hk).symm
  have hs_rev : ∀ x, s (Fin.rev x) = Fin.rev (s x) :=
    unfoldB_apply_rev n (simpleB n (foldIdxB n k hk))
  have hlt01 : t₀ < t₁ := Fin.lt_def.mpr (by dsimp [t₀, t₁]; omega)
  apply unfoldB_injective n
  simp only [unfoldB_hopB, map_mul]
  change hopUnfoldB t₀ [t₁] (s * hopUnfoldB t₁ L (s * unfoldB n u)) =
    hopUnfoldB t₀ (t₁ :: L.map s) (unfoldB n u)
  suffices h : ∀ d (π : Equiv.Perm (Fin (2 * n))),
      (∀ x, π (Fin.rev x) = Fin.rev (π x)) →
      2 * n - 1 - (π.symm t₀).val = d →
      hopUnfoldB t₀ [t₁] (s * hopUnfoldB t₁ L (s * π)) =
        hopUnfoldB t₀ (t₁ :: L.map s) π from
    h _ (unfoldB n u) (unfoldB_apply_rev n u) rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro π hπ hd
    have hstepB := hopStepB_cons_of_lt hk hL_gt π
    have hstepA : hopStepB t₀ (t₁ :: L.map s) π =
        (hopStepB t₀ (L.map s) π).or (hopStepB t₀ [t₁] π) := by
      rw [hopStepB_def, hopStepB_def, hopStepB_def, List.reverse_cons, List.find?_append]
      rfl
    cases hq : hopStepB t₁ L (s * π) with
    | some q =>
      have hspec := hopStepB_eq_some_spec hq
      have hq1 : t₁ < q := hL_gt q hspec.1
      rw [hq, Option.map_some] at hstepB
      have hstep_sq : hopStepB t₀ (L.map s) π = some (s q) := hstepB.symm
      rw [hstep_sq, Option.some_or] at hstepA
      have hconj_step : hopUnfoldStep t₁ q * (s * π) = s * (hopUnfoldStep t₀ (s q) * π) := by
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        rw [conj_hopUnfoldStep_of_rev hs_rev]
        have hst0 : s t₀ = t₁ := by rw [hs_eq, hopUnfoldStep_apply_fst]
        have hssq : s (s q) = q := by
          change (s * s) q = q
          rw [hs_eq, hopUnfoldStep_mul_self, Equiv.Perm.one_apply]
        rw [hst0, hssq]
      have hdec : 2 * n - 1 - ((hopUnfoldStep t₀ (s q) * π).symm t₀).val < d := by
        rw [← hd, hopUnfoldStep_symm_fst]
        have hsymm_sq : π.symm (s q) = (s * π).symm q := by
          change π.symm (s q) = (s * π)⁻¹ q
          rw [mul_inv_rev, Equiv.Perm.mul_apply]
          change π.symm (s q) = π.symm (s.symm q)
          rw [hs_eq, hopUnfoldStep_symm_eq]
        have hsymm_t0 : π.symm t₀ = (s * π).symm t₁ := by rw [hs_eq, hopUnfoldStep_symm_snd]
        rw [hsymm_sq, hsymm_t0]
        have hq' : ((s * π).symm q).val < 2 * n := ((s * π).symm q).isLt
        have htq : ((s * π).symm t₁).val < ((s * π).symm q).val := hspec.2.2
        omega
      have hrev' : ∀ x, (hopUnfoldStep t₀ (s q) * π) (Fin.rev x) =
          Fin.rev ((hopUnfoldStep t₀ (s q) * π) x) := by
        intro x
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, hπ, hopUnfoldStep_rev_comm]
      rw [hopUnfoldB_of_some hq, hconj_step, ih _ hdec _ hrev' rfl, hopUnfoldB_of_some hstepA]
    | none =>
      rw [hq, Option.map_none] at hstepB
      have hnone_Ls : hopStepB t₀ (L.map s) π = none := hstepB.symm
      rw [hnone_Ls, Option.none_or] at hstepA
      rw [hopUnfoldB_of_none hq]
      have hss : s * (s * π) = π := by
        rw [← mul_assoc, hs_eq, hopUnfoldStep_mul_self, one_mul]
      rw [hss]
      by_cases hlt01' : π.symm t₀ < π.symm t₁
      · have hs1 : hopStepB t₀ [t₁] π = some t₁ := by
          simp [hopStepB_def, hlt01, hlt01']
        rw [hs1] at hstepA
        have hs1' : hopStepB t₀ [t₁] (s * π) = none := by
          rw [hopStepB_eq_none_iff]
          intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          rw [hs_eq, hopUnfoldStep_symm_fst, hopUnfoldStep_symm_snd]
          exact fun h ↦ lt_asymm hlt01' h.2
        rw [hopUnfoldB_of_some hs1, ← hs_eq, hopUnfoldB_of_none hs1', hopUnfoldB_of_some hstepA,
          ← hs_eq]
        symm
        apply hopUnfoldB_of_none
        rw [hopStepB_eq_none_iff]
        intro r hr
        simp only [List.mem_cons, List.mem_map] at hr
        rcases hr with rfl | ⟨q, hqL, rfl⟩
        · rw [hs_eq, hopUnfoldStep_symm_fst, hopUnfoldStep_symm_snd]
          exact fun h ↦ lt_asymm hlt01' h.2
        · have hq1 : t₁ < q := hL_gt q hqL
          have hno := (hopStepB_eq_none_iff.mp hnone_Ls) (s q) (List.mem_map.mpr ⟨q, hqL, rfl⟩)
          have hsq0 : t₀ < s q := by rw [hs_eq]; exact hopUnfoldStep_map_lt hk hq1
          have hle : π.symm (s q) ≤ π.symm t₀ := not_lt.mp fun h ↦ hno ⟨hsq0, h⟩
          have hsymm_t0 : (s * π).symm t₀ = π.symm t₁ := by rw [hs_eq, hopUnfoldStep_symm_fst]
          have hsymm_sq : (s * π).symm (s q) = π.symm q := by
            change (s * π)⁻¹ (s q) = π.symm q
            have hs2 : s * s = 1 := by rw [hs_eq, hopUnfoldStep_mul_self]
            have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs2
            rw [mul_inv_rev, Equiv.Perm.mul_apply, hs_inv]
            change π.symm ((s * s) q) = π.symm q
            rw [hs2, Equiv.Perm.one_apply]
          have hrev_symm : ∀ x : Fin (2 * n),
              π.symm (Fin.rev x) = Fin.rev (π.symm x) := by
            intro x
            apply π.injective
            rw [π.apply_symm_apply, hπ, π.apply_symm_apply]
          rw [hsymm_t0, hsymm_sq]
          intro hbad
          have hqlt' : π.symm t₁ < π.symm q := hbad.2
          have hltq : t₁.val < q.val := hq1
          by_cases hqr0 : q = Fin.rev t₀
          · subst hqr0
            have hst_rev : s (Fin.rev t₀) = Fin.rev t₁ := by
              rw [hs_rev, hs_eq, hopUnfoldStep_apply_fst]
            rw [hst_rev, hrev_symm t₁] at hle
            rw [hrev_symm t₀] at hqlt'
            simp only [Fin.le_def, Fin.lt_def, Fin.val_rev] at hle hqlt'
            omega
          · by_cases hqr1 : q = Fin.rev t₁
            · subst hqr1
              have hst_rev : s (Fin.rev t₁) = Fin.rev t₀ := by
                rw [hs_rev, hs_eq, hopUnfoldStep_apply_snd]
              rw [hst_rev, hrev_symm t₀] at hle
              rw [hrev_symm t₁] at hqlt'
              simp only [Fin.le_def, Fin.lt_def, Fin.val_rev] at hle hqlt' hlt01'
              omega
            · have hsq_eq : s q = q := by
                rw [hs_eq, hopUnfoldStep_def]
                split_ifs
                · exact Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hlt01 hq1)) (ne_of_gt hq1)
                · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
                  rw [Equiv.swap_apply_of_ne_of_ne hqr0 hqr1,
                    Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hlt01 hq1)) (ne_of_gt hq1)]
              rw [hsq_eq] at hle
              exact not_lt_of_ge hle (lt_trans hlt01' hqlt')
      · have hs1 : hopStepB t₀ [t₁] π = none := by
          rw [hopStepB_eq_none_iff]
          intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          exact fun h ↦ hlt01' h.2
        rw [hs1] at hstepA
        rw [hopUnfoldB_of_none hs1, hopUnfoldB_of_none hstepA]

private lemma simpleB_foldIdxB_fix_of_lt {n i : ℕ} (hi : i < 2 * n - 1) {x : Fin (2 * n)}
    (hx1 : i + 1 < x.val) (hx2 : i < n - 1 → x.val < 2 * n - 2 - i)
    (hx3 : n - 1 ≤ i → i + 1 < x.val) :
    unfoldB n (simpleB n (foldIdxB n i hi)) x = x := by
  apply Fin.ext
  rw [← hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB hi, hopUnfoldStep_def]
  have hxlt := x.isLt
  have hne_rev : x.val ≠ 2 * n - 1 - i ∧ x.val ≠ 2 * n - 1 - (i + 1) := by
    by_cases h : i < n - 1
    · have := hx2 h; omega
    · have := hx3 (by omega); omega
  split_ifs
  · simp only [Equiv.swap_apply_def, apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff]
    split_ifs <;> omega
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega

/-- Cyclic-block Demazure hopping for `i + b < n`:
`cycB n i b ⋆ v = h_{i, [i+1, ..., i+b]}(cycB n i b * v)`. -/
theorem demazureMul_cycB_of_add_lt {n i b : ℕ} (hib : i + b < n) (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul (cycB n i b) v =
      hopB ⟨i, by omega⟩ ((List.finRange b).map fun k ↦ ⟨i + 1 + k.val, by omega⟩)
        (cycB n i b * v) := by
  let cs := signedPermCoxeterSystem n
  induction b generalizing i v with
  | zero => simp [cycB_zero]
  | succ b ih =>
    have hi : i < 2 * n - 1 := by omega
    have hbi : i + b < 2 * n - 1 := by omega
    have hlen : cs.length (simpleB n (foldIdxB n i hi) * cycB n (i + 1) b) =
        cs.length (simpleB n (foldIdxB n i hi)) + cs.length (cycB n (i + 1) b) := by
      rw [← cycB_succ_left hbi, signedPermCoxeterSystem_length, signedPermCoxeterSystem_length,
        signedPermCoxeterSystem_length, lengthB_cycB (by omega), lengthB_simpleB,
        lengthB_cycB (by omega)]
      omega
    have hmul : cycB n i (b + 1) = cs.demazureMul (simpleB n (foldIdxB n i hi))
        (cycB n (i + 1) b) := by
      rw [cycB_succ_left hbi, PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add cs hlen]
    have hss : simpleB n (foldIdxB n i hi) * (cycB n i (b + 1) * v) = cycB n (i + 1) b * v := by
      rw [cycB_succ_left hbi, ← mul_assoc, ← mul_assoc, simpleB_mul_self, one_mul]
    conv_lhs =>
      rw [hmul, cs.demazureMul_assoc, ih (i := i + 1) (by omega) v, demazureMul_simpleB_foldIdxB,
        ← hss]
    have hgt : ∀ q ∈ (List.finRange b).map fun k ↦ (⟨i + 1 + 1 + k.val, by omega⟩ : Fin (2 * n)),
        (⟨i + 1, by omega⟩ : Fin (2 * n)) < q := by
      intro q hq
      simp only [List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨k, rfl⟩
      exact Fin.lt_def.mpr (by dsimp; omega)
    rw [hopB_singleton_mul_hopB_cons hi hgt]
    congr 1
    rw [List.finRange_succ, List.map_cons, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [Function.comp_apply, Function.comp_apply,
      simpleB_foldIdxB_fix_of_lt hi (by dsimp; omega) (fun _ ↦ by dsimp; omega)
        (fun _ ↦ by dsimp; omega)]
    exact Fin.ext (by dsimp; omega)

private lemma pairwise_lt_finRange (m : ℕ) : (List.finRange m).Pairwise (· < ·) := by
  rw [List.pairwise_iff_get]
  intro a b hab
  simpa using hab

private lemma eq_of_pairwise_of_mem_iff {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (hasym : ∀ a b, r a b → ¬ r b a) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise r → l₂.Pairwise r → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a l₁ ih =>
    intro l₂ hp1 hp2 hmem
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b l₂ =>
      have hab : a = b := by
        by_contra hne
        have ha2 : a ∈ l₂ :=
          ((List.mem_cons.mp ((hmem a).mp (by simp)))).resolve_left hne
        have hb1 : b ∈ l₁ :=
          ((List.mem_cons.mp ((hmem b).mpr (by simp)))).resolve_left (Ne.symm hne)
        exact hasym a b ((List.pairwise_cons.mp hp1).1 b hb1)
          ((List.pairwise_cons.mp hp2).1 a ha2)
      subst hab
      congr 1
      apply ih (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2
      intro x
      have hx := hmem x
      simp only [List.mem_cons] at hx
      have ha1 : a ∉ l₁ := fun h ↦ hirr a ((List.pairwise_cons.mp hp1).1 a h)
      have ha2 : a ∉ l₂ := fun h ↦ hirr a ((List.pairwise_cons.mp hp2).1 a h)
      exact ⟨fun h ↦ (hx.mp (Or.inr h)).resolve_left (fun hxa ↦ ha1 (hxa ▸ h)),
        fun h ↦ (hx.mpr (Or.inr h)).resolve_left (fun hxa ↦ ha2 (hxa ▸ h))⟩

/-- Closed-form left subword of a cyclic block `cycB n i b` when `i < n` and `i + b ≤ n`:
it is `[i + 1, ..., i + b]` when `i + b < n` and `[i + 1, ..., n - 1, 2n - 1 - i]` when
`i + b = n`. -/
theorem leftSubwordB_cycB_of_add_le {n i b : ℕ} (hi : i < n) (hib : i + b ≤ n) :
    leftSubwordB (cycB n i b) ⟨i, hi⟩ =
      if i + b < n then (List.finRange b).map fun k ↦ ⟨i + 1 + k.val, by omega⟩
      else (List.finRange (b - 1)).map (fun k ↦ ⟨i + 1 + k.val, by omega⟩) ++
        [⟨2 * n - 1 - i, by omega⟩] := by
  set c := cycB n i b
  let t₀ : Fin (2 * n) := ⟨i, by omega⟩
  have hsymm_t0 : (unfoldB n c).symm t₀ = ⟨i + b, by omega⟩ :=
    (unfoldB n c).symm_apply_eq.mpr (unfoldB_cycB_apply_add n i b hi (by omega)).symm
  have happly_step : ∀ {k : ℕ} (hk : k < b) (hkn : i + k < n - 1 ∨ i + b < n),
      unfoldB n c ⟨i + k, by omega⟩ = ⟨i + 1 + k, by omega⟩ := by
    intro k hk hkn
    apply Fin.ext
    rw [unfoldB_cycB n i b hi (by omega)]
    dsimp only
    split_ifs <;> omega
  let r : Fin (2 * n) → Fin (2 * n) → Prop := fun x y ↦ (unfoldB n c).symm x < (unfoldB n c).symm y
  have hpairL : (leftSubwordB c ⟨i, hi⟩).Pairwise r := by
    rw [leftSubwordB_def]
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (pairwise_lt_finRange (2 * n)).imp fun hab ↦ by
      change (unfoldB n c).symm (unfoldB n c _) < (unfoldB n c).symm (unfoldB n c _)
      simpa using hab
  by_cases hlt : i + b < n
  · rw [ite_eq_left hlt]
    apply eq_of_pairwise_of_mem_iff (r := r) (fun _ ↦ lt_irrefl _) (fun _ _ ↦ lt_asymm) hpairL
    · rw [List.pairwise_map]
      refine (pairwise_lt_finRange b).imp ?_
      intro x y hxy
      have hx : (unfoldB n c).symm ⟨i + 1 + x.val, by omega⟩ = ⟨i + x.val, by omega⟩ :=
        (unfoldB n c).symm_apply_eq.mpr (happly_step x.isLt (Or.inr hlt)).symm
      have hy : (unfoldB n c).symm ⟨i + 1 + y.val, by omega⟩ = ⟨i + y.val, by omega⟩ :=
        (unfoldB n c).symm_apply_eq.mpr (happly_step y.isLt (Or.inr hlt)).symm
      change (unfoldB n c).symm _ < (unfoldB n c).symm _
      rw [hx, hy, Fin.lt_def]
      dsimp only
      have : x.val < y.val := hxy
      omega
    · intro x
      simp only [mem_leftSubwordB, List.mem_map, List.mem_finRange, true_and]
      change ((unfoldB n c).symm x < (unfoldB n c).symm t₀ ∧ _ ∧ _) ↔ _
      rw [hsymm_t0]
      constructor
      · rintro ⟨hpos, hxgt, _⟩
        have hp_lt : ((unfoldB n c).symm x).val < i + b := hpos
        have hxgt_val : i < x.val := hxgt
        have hcp := congrArg Fin.val ((unfoldB n c).apply_symm_apply x)
        rw [unfoldB_cycB n i b hi (by omega)] at hcp
        dsimp only at hcp
        have hge : i ≤ ((unfoldB n c).symm x).val ∧ x.val = ((unfoldB n c).symm x).val + 1 := by
          split_ifs at hcp <;> omega
        exact ⟨⟨((unfoldB n c).symm x).val - i, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨k, rfl⟩
        have hsymm_k : (unfoldB n c).symm ⟨i + 1 + k.val, by omega⟩ = ⟨i + k.val, by omega⟩ :=
          (unfoldB n c).symm_apply_eq.mpr (happly_step k.isLt (Or.inr hlt)).symm
        rw [hsymm_k]
        exact ⟨Fin.lt_def.mpr (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega⟩
  · have heq : i + b = n := by omega
    rw [ite_eq_right hlt]
    apply eq_of_pairwise_of_mem_iff (r := r) (fun _ ↦ lt_irrefl _) (fun _ _ ↦ lt_asymm) hpairL
    · rw [List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · rw [List.pairwise_map]
        refine (pairwise_lt_finRange (b - 1)).imp ?_
        intro x y hxy
        have hx : (unfoldB n c).symm ⟨i + 1 + x.val, by omega⟩ = ⟨i + x.val, by omega⟩ :=
          (unfoldB n c).symm_apply_eq.mpr
            (happly_step (by omega) (Or.inl (by have := x.isLt; omega))).symm
        have hy : (unfoldB n c).symm ⟨i + 1 + y.val, by omega⟩ = ⟨i + y.val, by omega⟩ :=
          (unfoldB n c).symm_apply_eq.mpr
            (happly_step (by omega) (Or.inl (by have := y.isLt; omega))).symm
        change (unfoldB n c).symm _ < (unfoldB n c).symm _
        rw [hx, hy, Fin.lt_def]
        dsimp only
        have : x.val < y.val := hxy
        omega
      · intro x hx y hy
        simp only [List.mem_map, List.mem_finRange, true_and] at hx
        simp only [List.mem_singleton] at hy
        rcases hx with ⟨k, rfl⟩
        subst hy
        have hx' : (unfoldB n c).symm ⟨i + 1 + k.val, by omega⟩ = ⟨i + k.val, by omega⟩ :=
          (unfoldB n c).symm_apply_eq.mpr
            (happly_step (by omega) (Or.inl (by have := k.isLt; omega))).symm
        have hrev_eq : (⟨2 * n - 1 - i, by omega⟩ : Fin (2 * n)) = Fin.rev t₀ := by
          ext; simp [t₀, Fin.val_rev]; omega
        have hy' : (unfoldB n c).symm ⟨2 * n - 1 - i, by omega⟩ = Fin.rev ⟨i + b, by omega⟩ := by
          rw [hrev_eq]
          exact (unfoldB n c).symm_apply_eq.mpr
            (unfoldB_cycB_apply_rev_add n i b hi (by omega)).symm
        change (unfoldB n c).symm _ < (unfoldB n c).symm _
        rw [hx', hy', Fin.lt_def, Fin.val_rev]
        dsimp only
        have hklt := k.isLt
        omega
    · intro x
      simp only [mem_leftSubwordB, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton]
      change ((unfoldB n c).symm x < (unfoldB n c).symm t₀ ∧ _ ∧ _) ↔ _
      rw [hsymm_t0]
      constructor
      · rintro ⟨hpos, hxgt, hxle⟩
        have hp_lt : ((unfoldB n c).symm x).val < i + b := hpos
        have hxgt_val : i < x.val := hxgt
        have hxle_val : x.val ≤ 2 * n - 1 - i := hxle
        by_cases hlast : ((unfoldB n c).symm x).val = n - 1
        · right
          have hpeq : (unfoldB n c).symm x = Fin.rev ⟨i + b, by omega⟩ := by
            ext; simp [Fin.val_rev]; omega
          have hx_rev := unfoldB_cycB_apply_rev_add n i b hi (by omega)
          rw [← hpeq, (unfoldB n c).apply_symm_apply] at hx_rev
          rw [hx_rev]
          ext; simp [Fin.val_rev]; omega
        · left
          have hcp := congrArg Fin.val ((unfoldB n c).apply_symm_apply x)
          rw [unfoldB_cycB n i b hi (by omega)] at hcp
          dsimp only at hcp
          have hge : i ≤ ((unfoldB n c).symm x).val ∧
              x.val = ((unfoldB n c).symm x).val + 1 := by
            split_ifs at hcp <;> omega
          exact ⟨⟨((unfoldB n c).symm x).val - i, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro (⟨k, rfl⟩ | rfl)
        · have hsymm_k : (unfoldB n c).symm ⟨i + 1 + k.val, by omega⟩ = ⟨i + k.val, by omega⟩ :=
            (unfoldB n c).symm_apply_eq.mpr
              (happly_step (by omega) (Or.inl (by have := k.isLt; omega))).symm
          rw [hsymm_k]
          exact ⟨Fin.lt_def.mpr (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega⟩
        · have hrev_eq : (⟨2 * n - 1 - i, by omega⟩ : Fin (2 * n)) = Fin.rev t₀ := by
            ext; simp [t₀, Fin.val_rev]; omega
          have hsymm_rev : (unfoldB n c).symm ⟨2 * n - 1 - i, by omega⟩ =
              Fin.rev ⟨i + b, by omega⟩ := by
            rw [hrev_eq]
            exact (unfoldB n c).symm_apply_eq.mpr
              (unfoldB_cycB_apply_rev_add n i b hi (by omega)).symm
          rw [hsymm_rev]
          exact ⟨Fin.lt_def.mpr (by simp [Fin.val_rev]; omega), by dsimp only; omega,
            by dsimp only; omega⟩

/-- Sharp repaired cyclic-block Demazure formula for `i < n` and
`i + b ≤ n`: `cycB n i b ⋆ v = h_{i, cycB n i b ↖ i}(cycB n i b * v)`. -/
theorem demazureMul_cycB_of_add_le {n i b : ℕ} (hi : i < n) (hib : i + b ≤ n)
    (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul (cycB n i b) v =
      hopB ⟨i, by omega⟩ (leftSubwordB (cycB n i b) ⟨i, hi⟩) (cycB n i b * v) := by
  by_cases hlt : i + b < n
  · rw [leftSubwordB_cycB_of_add_le hi hib, ite_eq_left hlt]
    exact demazureMul_cycB_of_add_lt hlt v
  · have heq : i + b = n := by omega
    let cs := signedPermCoxeterSystem n
    suffices h : ∀ d i (hi : i < n) (hd : n - 1 - i = d) (v : SignedPerm n),
        cs.demazureMul (cycB n i (n - i)) v =
          hopB ⟨i, by omega⟩ (leftSubwordB (cycB n i (n - i)) ⟨i, hi⟩) (cycB n i (n - i) * v) by
      have hres := h (n - 1 - i) i hi rfl v
      have hsub : n - i = b := by omega
      rwa [hsub] at hres
    intro d
    induction d with
    | zero =>
      intro i hi hd v
      have hin : i = n - 1 := by omega
      subst hin
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub, leftSubwordB_cycB_of_add_le hi (by omega), ite_eq_right (by omega)]
      have hlist : (List.finRange (1 - 1)).map
            (fun k ↦ (⟨n - 1 + 1 + k.val, by omega⟩ : Fin (2 * n))) ++
            [⟨2 * n - 1 - (n - 1), by omega⟩] = [⟨2 * n - 1 - (n - 1), by omega⟩] := rfl
      rw [hlist]
      have hcyc1 : cycB n (n - 1) 1 = simpleB n ⟨n - 1, hi⟩ := by
        rw [cycB_succ_lt (by omega), cycB_zero, one_mul]
        congr 1
        apply Fin.ext
        rw [foldIdxB_def, dite_eq_left (by omega)]
        dsimp only; omega
      have heqn : (⟨2 * n - 1 - (n - 1), by omega⟩ : Fin (2 * n)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hcyc1, heqn]
      exact demazureMul_simpleB_last (by omega) v
    | succ d ih =>
      intro i hi hd v
      have hil : i < n - 1 := by omega
      have hsub : n - i = (n - (i + 1)) + 1 := by omega
      have hk : i < 2 * n - 1 := by omega
      have hbi : i + (n - (i + 1)) < 2 * n - 1 := by omega
      have hlen : cs.length (simpleB n (foldIdxB n i hk) * cycB n (i + 1) (n - (i + 1))) =
          cs.length (simpleB n (foldIdxB n i hk)) + cs.length (cycB n (i + 1) (n - (i + 1))) := by
        rw [← cycB_succ_left hbi, signedPermCoxeterSystem_length, signedPermCoxeterSystem_length,
          signedPermCoxeterSystem_length, lengthB_cycB (by omega), lengthB_simpleB,
          lengthB_cycB (by omega)]
        omega
      have hmul : cycB n i (n - i) =
          cs.demazureMul (simpleB n (foldIdxB n i hk)) (cycB n (i + 1) (n - (i + 1))) := by
        rw [hsub, cycB_succ_left hbi,
          PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add cs hlen]
      have hss : simpleB n (foldIdxB n i hk) * (cycB n i (n - i) * v) =
          cycB n (i + 1) (n - (i + 1)) * v := by
        rw [hsub, cycB_succ_left hbi, ← mul_assoc, ← mul_assoc, simpleB_mul_self, one_mul]
      conv_lhs =>
        rw [hmul, cs.demazureMul_assoc, ih (i + 1) (by omega) (by omega) v,
          demazureMul_simpleB_foldIdxB hk, ← hss]
      rw [leftSubwordB_cycB_of_add_le (by omega) (by omega), ite_eq_right (by omega),
        leftSubwordB_cycB_of_add_le hi (by omega), ite_eq_right (by omega)]
      have hgt : ∀ q ∈ ((List.finRange (n - (i + 1) - 1)).map
            (fun k ↦ (⟨i + 1 + 1 + k.val, by omega⟩ : Fin (2 * n))) ++
            [⟨2 * n - 1 - (i + 1), by omega⟩]),
          (⟨i + 1, by omega⟩ : Fin (2 * n)) < q := by
        intro q hq
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨k, rfl⟩ | rfl
        · exact Fin.lt_def.mpr (by dsimp; omega)
        · exact Fin.lt_def.mpr (by dsimp; omega)
      rw [hopB_singleton_mul_hopB_cons hk hgt]
      congr 1
      have hrange : (List.finRange (n - i - 1)).map
            (fun k ↦ (⟨i + 1 + k.val, by omega⟩ : Fin (2 * n))) =
          ⟨i + 1, by omega⟩ :: (List.finRange (n - (i + 1) - 1)).map
            (fun k ↦ ⟨i + 2 + k.val, by omega⟩) := by
        refine List.ext_getElem (by simp; omega) fun m hm1 hm2 ↦ ?_
        cases m with
        | zero => simp
        | succ m => simp; omega
      rw [hrange, List.cons_append, List.map_append, List.map_map, List.map_singleton]
      congr 1
      congr 1
      · apply List.map_congr_left
        intro k _
        rw [Function.comp_apply,
          simpleB_foldIdxB_fix_of_lt hk (by dsimp; omega) (fun _ ↦ by dsimp; omega)
            (fun _ ↦ by dsimp; omega)]
      · congr 1
        apply Fin.ext
        rw [← hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB hk, hopUnfoldStep_def]
        split_ifs with hrev
        · have hrv := congrArg Fin.val hrev; simp only [Fin.val_rev] at hrv; omega
        · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
            apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff, Fin.val_rev]
          split_ifs <;> omega

/-- Cyclic-block Demazure hopping starting at or past `n - 1`:
for `n - 1 ≤ i` and `i + b < 2 * n`,
`cycB n i b ⋆ v = h_{i, [i+1, ..., i+b]}(cycB n i b * v)`. -/
theorem demazureMul_cycB_of_ge_last {n i b : ℕ} (hn : 0 < n) (hi : n - 1 ≤ i)
    (hib : i + b < 2 * n) (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul (cycB n i b) v =
      hopB ⟨i, by omega⟩ ((List.finRange b).map fun k ↦ ⟨i + 1 + k.val, by omega⟩)
        (cycB n i b * v) := by
  let cs := signedPermCoxeterSystem n
  induction b generalizing i v with
  | zero => simp [cycB_zero]
  | succ b ih =>
    have hki : i < 2 * n - 1 := by omega
    have hbi : i + b < 2 * n - 1 := by omega
    have hlen : cs.length (simpleB n (foldIdxB n i hki) * cycB n (i + 1) b) =
        cs.length (simpleB n (foldIdxB n i hki)) + cs.length (cycB n (i + 1) b) := by
      rw [← cycB_succ_left hbi, signedPermCoxeterSystem_length, signedPermCoxeterSystem_length,
        signedPermCoxeterSystem_length, lengthB_cycB (by omega), lengthB_simpleB,
        lengthB_cycB (by omega)]
      omega
    have hmul : cycB n i (b + 1) =
        cs.demazureMul (simpleB n (foldIdxB n i hki)) (cycB n (i + 1) b) := by
      rw [cycB_succ_left hbi, PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add cs hlen]
    have hss : simpleB n (foldIdxB n i hki) * (cycB n i (b + 1) * v) = cycB n (i + 1) b * v := by
      rw [cycB_succ_left hbi, ← mul_assoc, ← mul_assoc, simpleB_mul_self, one_mul]
    conv_lhs =>
      rw [hmul, cs.demazureMul_assoc, ih (i := i + 1) (by omega) (by omega) v,
        demazureMul_simpleB_foldIdxB hki, ← hss]
    have hgt : ∀ q ∈ (List.finRange b).map fun k ↦ (⟨i + 1 + 1 + k.val, by omega⟩ : Fin (2 * n)),
        (⟨i + 1, by omega⟩ : Fin (2 * n)) < q := by
      intro q hq
      simp only [List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨k, rfl⟩
      exact Fin.lt_def.mpr (by dsimp; omega)
    rw [hopB_singleton_mul_hopB_cons hki hgt]
    congr 1
    rw [List.finRange_succ, List.map_cons, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [Function.comp_apply, Function.comp_apply,
      simpleB_foldIdxB_fix_of_lt hki (by dsimp; omega) (fun h ↦ by omega)
        (fun _ ↦ by dsimp; omega)]
    exact Fin.ext (by dsimp; omega)

private lemma hopUnfoldStep_finTwo_map_23 :
    ([2, 3] : List (Fin 4)).map (hopUnfoldStep (n := 2) 0 1) = [3, 2] := by
  rw [hopUnfoldStep_def]
  decide

/-- Positive hopping formula for the wrapping cyclic block `cycB 2 0 3` in `SignedPerm 2`
using the non-monotone list `[1, 3, 2]`. -/
theorem demazureMul_cycB_finTwo_wrap (v : SignedPerm 2) :
    (signedPermCoxeterSystem 2).demazureMul (cycB 2 0 3) v =
      hopB 0 [1, 3, 2] (cycB 2 0 3 * v) := by
  let cs := signedPermCoxeterSystem 2
  have hk : (0 : ℕ) < 2 * 2 - 1 := by omega
  have hbi : (0 : ℕ) + 2 < 2 * 2 - 1 := by omega
  have hlen : cs.length (simpleB 2 (foldIdxB 2 0 hk) * cycB 2 1 2) =
      cs.length (simpleB 2 (foldIdxB 2 0 hk)) + cs.length (cycB 2 1 2) := by
    rw [← cycB_succ_left hbi, signedPermCoxeterSystem_length, signedPermCoxeterSystem_length,
      signedPermCoxeterSystem_length, lengthB_cycB (by omega), lengthB_simpleB,
      lengthB_cycB (by omega)]
  have hmul : cycB 2 0 3 = cs.demazureMul (simpleB 2 (foldIdxB 2 0 hk)) (cycB 2 1 2) := by
    rw [cycB_succ_left hbi, PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add cs hlen]
  have hss : simpleB 2 (foldIdxB 2 0 hk) * (cycB 2 0 3 * v) = cycB 2 1 2 * v := by
    rw [cycB_succ_left hbi, ← mul_assoc, ← mul_assoc, simpleB_mul_self, one_mul]
  conv_lhs =>
    rw [hmul, cs.demazureMul_assoc, demazureMul_cycB_of_ge_last (by omega) (by omega) (by omega) v,
      demazureMul_simpleB_foldIdxB hk, ← hss]
  have hlist2 :
      (List.finRange 2).map (fun k ↦ (⟨1 + 1 + k.val, by omega⟩ : Fin 4)) = [2, 3] := rfl
  have hgt2 : ∀ q ∈ ([2, 3] : List (Fin 4)), (⟨0 + 1, by omega⟩ : Fin 4) < q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact show (1 : Fin 4) < 2 from by decide
    · exact show (1 : Fin 4) < 3 from by decide
  rw [hlist2, hopB_singleton_mul_hopB_cons hk hgt2]
  congr 1
  have hmap :
      ([2, 3] : List (Fin 4)).map (unfoldB 2 (simpleB 2 (foldIdxB 2 0 hk))) = [3, 2] := by
    rw [← hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB hk]
    exact hopUnfoldStep_finTwo_map_23
  rw [hmap]
  rfl

private lemma unfoldB_simpleB_finTwo_zero :
    unfoldB 2 (simpleB 2 0) = ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩ := by
  ext j
  rw [unfoldB_simpleB_lt 2 (by decide), TauCeti.permCoxeterSystem_simple,
    TauCeti.permCoxeterSystem_simple, Equiv.Perm.coe_mul, Function.comp_apply,
    TauCeti.BraidGroup.val_transposition_apply, TauCeti.BraidGroup.val_transposition_apply]
  fin_cases j <;> decide

private lemma unfoldB_simpleB_finTwo_one :
    unfoldB 2 (simpleB 2 1) = ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ := by
  ext j
  rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl, unfoldB_simpleB_last 2 (by omega),
    TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.val_transposition_apply]
  fin_cases j <;> decide

private lemma unfoldB_cycB_finTwo_three :
    unfoldB 2 (cycB 2 0 3) = ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩ := by
  ext i
  rw [unfoldB_cycB 2 0 3 (by omega) (by omega)]
  fin_cases i <;> decide

/-- Erratum counterexample for `\label{prop:b_cyclehop}` at 1-based `j = n` (`i + b = n`,
0-based generator index `n - 1`): in `SignedPerm 2`,
`cycB 2 0 2 ⋆ 1 ≠ hopB 0 [1, 2] (cycB 2 0 2 * 1)`. -/
theorem prop_b_cyclehop_mid_counterexample :
    (signedPermCoxeterSystem 2).demazureMul (cycB 2 0 2) 1 ≠
      hopB 0 [1, 2] (cycB 2 0 2 * 1) := by
  intro h
  have hu := congrArg (unfoldB 2) h
  rw [(signedPermCoxeterSystem 2).demazureMul_one, mul_one, unfoldB_hopB] at hu
  have hcyc : unfoldB 2 (cycB 2 0 2) = ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩ := by
    ext i
    rw [unfoldB_cycB 2 0 2 (by omega) (by omega)]
    fin_cases i <;> decide
  rw [hcyc] at hu
  have hstep : hopUnfoldB (n := 2) 0 [1, 2]
      (⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩ : Equiv.Perm (Fin 4)) =
      ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 2) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  rw [hstep] at hu
  have hv := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 0 : ℕ)) hu
  exact absurd hv (by decide)

private lemma hopUnfoldB_finTwo_132_1032 :
    hopUnfoldB (n := 2) 0 [1, 3, 2]
        (⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩ : Equiv.Perm (Fin 4)) =
      ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩ := by
  rw [hopUnfoldB_of_some (q := 2) (by simp only [hopStepB_def]; decide),
    hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
  ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
  fin_cases i <;> decide

private lemma hopUnfoldB_finTwo_132_0213 :
    hopUnfoldB (n := 2) 0 [1, 3, 2]
        (⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ : Equiv.Perm (Fin 4)) =
      ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩ := by
  rw [hopUnfoldB_of_some (q := 2) (by simp only [hopStepB_def]; decide),
    hopUnfoldB_of_some (q := 3) (by simp only [hopStepB_def, hopUnfoldStep_def]; decide),
    hopUnfoldB_of_some (q := 1) (by simp only [hopStepB_def, hopUnfoldStep_def]; decide),
    hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
  ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
  fin_cases i <;> decide

/-- Erratum counterexample for `\label{prop:b_cyclehop}` for blocks wrapping past `n - 1`:
in `SignedPerm 2` with `v = simpleB 2 0 * simpleB 2 1`,
`cycB 2 0 3 ⋆ v ≠ hopB 0 [1, 2, 3] (cycB 2 0 3 * v)`. -/
theorem prop_b_cyclehop_wrap_counterexample :
    let v : SignedPerm 2 := simpleB 2 0 * simpleB 2 1
    (signedPermCoxeterSystem 2).demazureMul (cycB 2 0 3) v ≠
      hopB 0 [1, 2, 3] (cycB 2 0 3 * v) := by
  intro v h
  have hu := congrArg (unfoldB 2) h
  rw [demazureMul_cycB_finTwo_wrap v, unfoldB_hopB, unfoldB_hopB] at hu
  have hprod : unfoldB 2 (cycB 2 0 3 * v) =
      ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩ := by
    ext i
    simp only [v, map_mul, Equiv.Perm.mul_apply, unfoldB_cycB_finTwo_three,
      unfoldB_simpleB_finTwo_zero, unfoldB_simpleB_finTwo_one]
    fin_cases i <;> decide
  rw [hprod, hopUnfoldB_finTwo_132_1032] at hu
  have hR : hopUnfoldB (n := 2) 0 [1, 2, 3]
      (⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩ : Equiv.Perm (Fin 4)) =
      ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 3) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_some (q := 2) (by simp only [hopStepB_def, hopUnfoldStep_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  rw [hR] at hu
  have hv := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 1 : ℕ)) hu
  exact absurd hv (by decide)

/-- Counterexample showing `leftSubwordB` also fails for wrapping blocks: in `SignedPerm 2` with
`v = simpleB 2 0 * simpleB 2 1 * simpleB 2 0 * simpleB 2 1`,
`cycB 2 0 3 ⋆ v ≠ hopB 0 (leftSubwordB (cycB 2 0 3) 0) (cycB 2 0 3 * v)`. -/
theorem prop_b_cyclehop_leftSubwordB_counterexample :
    let v : SignedPerm 2 := simpleB 2 0 * simpleB 2 1 * simpleB 2 0 * simpleB 2 1
    (signedPermCoxeterSystem 2).demazureMul (cycB 2 0 3) v ≠
      hopB 0 (leftSubwordB (cycB 2 0 3) 0) (cycB 2 0 3 * v) := by
  intro v h
  have hu := congrArg (unfoldB 2) h
  rw [demazureMul_cycB_finTwo_wrap v, unfoldB_hopB, unfoldB_hopB] at hu
  have hlsw : leftSubwordB (cycB 2 0 3) 0 = [3, 1, 2] := by
    rw [leftSubwordB_def, unfoldB_cycB_finTwo_three]
    decide
  have hprod : unfoldB 2 (cycB 2 0 3 * v) =
      ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ := by
    ext i
    simp only [v, map_mul, Equiv.Perm.mul_apply, unfoldB_cycB_finTwo_three,
      unfoldB_simpleB_finTwo_zero, unfoldB_simpleB_finTwo_one]
    fin_cases i <;> decide
  rw [hlsw, hprod, hopUnfoldB_finTwo_132_0213] at hu
  have hR : hopUnfoldB (n := 2) 0 [3, 1, 2]
      (⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ : Equiv.Perm (Fin 4)) =
      ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 2) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_some (q := 1) (by simp only [hopStepB_def, hopUnfoldStep_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  rw [hR] at hu
  have hv := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 1 : ℕ)) hu
  exact absurd hv (by decide)

private lemma hopUnfoldB_of_1302 (M : List (Fin 4)) :
    let π : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
    let π' : Equiv.Perm (Fin 4) := ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩
    hopUnfoldB (n := 2) 0 M π = π ∨ hopUnfoldB (n := 2) 0 M π = π' := by
  intro π π'
  cases hs1 : hopStepB (n := 2) 0 M π with
  | none => exact Or.inl (hopUnfoldB_of_none hs1)
  | some q =>
    have hspec := hopStepB_eq_some_spec hs1
    have hq2 : q = 2 := by
      fin_cases q
      · exact absurd hspec.2 (by decide)
      · exact absurd hspec.2 (by decide)
      · rfl
      · exact absurd hspec.2 (by decide)
    subst hq2
    have hstep : hopUnfoldStep (n := 2) 0 2 * π = π' := by
      ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def, π, π']
      fin_cases i <;> decide
    have hnone : hopStepB (n := 2) 0 M π' = none := by
      rw [hopStepB_eq_none_iff]
      intro r _ hbad
      fin_cases r <;> exact absurd hbad (by decide)
    rw [hopUnfoldB_of_some hs1, hstep, hopUnfoldB_of_none hnone]
    exact Or.inr rfl

/-- No weakly increasing list `L : List (Fin 4)` satisfies
`cycB 2 0 3 ⋆ v = hopB 0 L (cycB 2 0 3 * v)` for all `v : SignedPerm 2`. -/
theorem not_exists_sorted_list_demazureMul_cycB_finTwo :
    ¬ ∃ L : List (Fin 4), L.Pairwise (· ≤ ·) ∧
      ∀ v : SignedPerm 2,
        (signedPermCoxeterSystem 2).demazureMul (cycB 2 0 3) v =
          hopB 0 L (cycB 2 0 3 * v) := by
  rintro ⟨L, hL_pair, hall⟩
  let v₁ : SignedPerm 2 := simpleB 2 0 * simpleB 2 1 * simpleB 2 0 * simpleB 2 1
  let v₂ : SignedPerm 2 := simpleB 2 0 * simpleB 2 1
  let σ₁ : Equiv.Perm (Fin 4) := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
  let σ₂ : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
  let π : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
  let π' : Equiv.Perm (Fin 4) := ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩
  have h1 := congrArg (unfoldB 2) (hall v₁)
  have h2 := congrArg (unfoldB 2) (hall v₂)
  rw [demazureMul_cycB_finTwo_wrap v₁, unfoldB_hopB, unfoldB_hopB] at h1
  rw [demazureMul_cycB_finTwo_wrap v₂, unfoldB_hopB, unfoldB_hopB] at h2
  have hσ₁ : unfoldB 2 (cycB 2 0 3 * v₁) = σ₁ := by
    ext i
    simp only [v₁, map_mul, Equiv.Perm.mul_apply, unfoldB_cycB_finTwo_three,
      unfoldB_simpleB_finTwo_zero, unfoldB_simpleB_finTwo_one]
    fin_cases i <;> decide
  have hσ₂ : unfoldB 2 (cycB 2 0 3 * v₂) = σ₂ := by
    ext i
    simp only [v₂, map_mul, Equiv.Perm.mul_apply, unfoldB_cycB_finTwo_three,
      unfoldB_simpleB_finTwo_zero, unfoldB_simpleB_finTwo_one]
    fin_cases i <;> decide
  rw [hσ₁, hopUnfoldB_finTwo_132_0213] at h1
  rw [hσ₂, hopUnfoldB_finTwo_132_1032] at h2
  have h3mem : (3 : Fin 4) ∈ L := by
    cases hs : hopStepB (n := 2) 0 L σ₁ with
    | none =>
      rw [hopUnfoldB_of_none hs] at h1
      exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 0 : ℕ)) h1) (by decide)
    | some q =>
      have hspec := hopStepB_eq_some_spec hs
      fin_cases q
      · exact absurd hspec.2.1 (by decide)
      · change hopStepB (n := 2) 0 L σ₁ = some 1 at hs
        have hstep : hopUnfoldStep (n := 2) 0 1 * σ₁ = π := by
          ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def, σ₁, π]
          fin_cases i <;> decide
        rw [hopUnfoldB_of_some hs, hstep] at h1
        rcases hopUnfoldB_of_1302 L with hπ | hπ'
        · rw [hπ] at h1
          exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 0 : ℕ)) h1) (by decide)
        · rw [hπ'] at h1
          exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 1 : ℕ)) h1) (by decide)
      · change hopStepB (n := 2) 0 L σ₁ = some 2 at hs
        have hstep : hopUnfoldStep (n := 2) 0 2 * σ₁ =
            (⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ : Equiv.Perm (Fin 4)) := by
          ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def, σ₁]
          fin_cases i <;> decide
        rw [hopUnfoldB_of_some hs, hstep] at h1
        cases hs' : hopStepB (n := 2) 0 L
            (⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ : Equiv.Perm (Fin 4)) with
        | none =>
          rw [hopUnfoldB_of_none hs'] at h1
          exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 0 : ℕ)) h1) (by decide)
        | some r =>
          have hrspec := hopStepB_eq_some_spec hs'
          fin_cases r
          · exact absurd hrspec.2 (by decide)
          · change hopStepB (n := 2) 0 L
                (⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ : Equiv.Perm (Fin 4)) =
                some 1 at hs'
            have hstep' : hopUnfoldStep (n := 2) 0 1 *
                (⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ : Equiv.Perm (Fin 4)) =
                π' := by
              ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def, π']
              fin_cases i <;> decide
            have hnone : hopStepB (n := 2) 0 L π' = none := by
              rw [hopStepB_eq_none_iff]
              intro z _ hbad
              fin_cases z <;> exact absurd hbad (by decide)
            rw [hopUnfoldB_of_some hs', hstep', hopUnfoldB_of_none hnone] at h1
            exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 1 : ℕ)) h1) (by decide)
          · exact absurd hrspec.2 (by decide)
          · exact hrspec.1
      · exact hspec.1
  have hs2 : hopStepB (n := 2) 0 L σ₂ = some 2 := by
    cases hs : hopStepB (n := 2) 0 L σ₂ with
    | none =>
      rw [hopUnfoldB_of_none hs] at h2
      exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 0 : ℕ)) h2) (by decide)
    | some q =>
      have hspec := hopStepB_eq_some_spec hs
      fin_cases q
      · exact absurd hspec.2 (by decide)
      · exact absurd hspec.2 (by decide)
      · rfl
      · change hopStepB (n := 2) 0 L σ₂ = some 3 at hs
        have hstep : hopUnfoldStep (n := 2) 0 3 * σ₂ = π := by
          ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def, σ₂, π]
          fin_cases i <;> decide
        rw [hopUnfoldB_of_some hs, hstep] at h2
        rcases hopUnfoldB_of_1302 L with hπ | hπ'
        · rw [hπ] at h2
          exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 0 : ℕ)) h2) (by decide)
        · rw [hπ'] at h2
          exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 1 : ℕ)) h2) (by decide)
  rw [hopStepB_def, List.find?_eq_some_iff_append] at hs2
  obtain ⟨_, as, bs, heq_rev, hnot⟩ := hs2
  have h3rev : (3 : Fin 4) ∈ L.reverse := List.mem_reverse.mpr h3mem
  rw [heq_rev, List.mem_append, List.mem_cons] at h3rev
  have h3bs : (3 : Fin 4) ∈ bs := by
    rcases h3rev with h3as | h32 | h3bs
    · exact absurd (hnot 3 h3as) (by decide)
    · exact absurd h32 (by decide)
    · exact h3bs
  have hLeq : L = bs.reverse ++ 2 :: as.reverse := by
    have := congrArg List.reverse heq_rev
    simpa [List.reverse_reverse] using this
  rw [hLeq, List.pairwise_append] at hL_pair
  have hle32 : (3 : Fin 4) ≤ 2 := hL_pair.2.2 3 (List.mem_reverse.mpr h3bs) 2 (by simp)
  exact absurd hle32 (by decide)

end CycleHopB

end Papers.arxiv_2303_03618
