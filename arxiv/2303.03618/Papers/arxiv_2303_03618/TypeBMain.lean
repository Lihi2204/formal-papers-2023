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

public import Papers.arxiv_2303_03618.TypeBCycleHop
public import Papers.arxiv_2303_03618.TypeAHopping

/-!
# Type-B Hopping Formula for the Demazure Product

This module formalizes the type-`B` main hopping formula for the Demazure product on
`SignedPerm n`, the unconditional recursive hopping-list formula
`hopListFromB`, the unconditional unfolding reduction via type-`A` `hopProdA`, counterexamples to
the unrestricted statement of `\label{thm:b_main}` in `B_2` and `B_5`, the worked `B_5` example,
and the sufficient no-inner-betweenness condition for `w ⋆ v = hopProdB w (w * v)` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_03618.hopProdFromB`, `Papers.arxiv_2303_03618.hopProdB`,
  `Papers.arxiv_2303_03618.hopProdB_eq_foldl`: suffix and full type-`B` hopping product along
  left subwords `leftSubwordB w a`.
* `Papers.arxiv_2303_03618.cycHopList`, `Papers.arxiv_2303_03618.cycHopList_gt`,
  `Papers.arxiv_2303_03618.demazureMul_cycB_cycHopList`: recursive cyclic-block hopping list
  valid for all `i + b < 2 * n`.
* `Papers.arxiv_2303_03618.lengthB_cycSuffixB_mul_cycB`,
  `Papers.arxiv_2303_03618.hopListFromB`,
  `Papers.arxiv_2303_03618.demazureMul_signedPerm_eq_hopListB`,
  `Papers.arxiv_2303_03618.demazureMul_signedPerm_eq_foldB_hopProdA`: unconditional type-`B`
  hopping-list formula and type-`A` unfolding formula for all `w, v : SignedPerm n`.
* `Papers.arxiv_2303_03618.thm_b_main_finTwo_counterexample`,
  `Papers.arxiv_2303_03618.thm_b_main_finFive_counterexample`,
  `Papers.arxiv_2303_03618.thm_b_main_missing_last_hop_counterexample`,
  `Papers.arxiv_2303_03618.cycProdB_example_finFive`,
  `Papers.arxiv_2303_03618.demazureMul_signedPerm_eq_hopProdB_example_finFive`: erratum
  counterexamples in `B_2` and `B_5` and the worked `B_5` cyclic decomposition and example.
* `Papers.arxiv_2303_03618.cycProdB_bound_iff_no_inner_between`,
  `Papers.arxiv_2303_03618.cycHopList_eq_leftSubwordB`,
  `Papers.arxiv_2303_03618.map_cycSuffixB_cycHopList_eq_leftSubwordB`,
  `Papers.arxiv_2303_03618.demazureMul_signedPerm_eq_hopProdB`,
  `Papers.arxiv_2303_03618.demazureMul_signedPerm_eq_hopProdB_of_no_inner`,
  `Papers.arxiv_2303_03618.demazureMul_signedPerm_eq_hopProdB_of_sign_false`: repaired
  type-`B` main hopping theorem under the sufficient no-inner-betweenness hypothesis (sharp for
  blockwise `cycHopList`/`leftSubwordB` matching) and its positive-sign specialization.

## Source correspondence

From `main.tex` (`arXiv:2303.03618`, lines 654–699):
* `\label{prop:b_cyclehop}`: `cycHopList`, `demazureMul_cycB_cycHopList`.
* `\label{thm:b_main}`: `hopProdFromB`, `hopProdB`, `hopListFromB`,
  `demazureMul_signedPerm_eq_hopListB`, `demazureMul_signedPerm_eq_foldB_hopProdA`,
  `cycProdB_bound_iff_no_inner_between`, `demazureMul_signedPerm_eq_hopProdB`,
  `demazureMul_signedPerm_eq_hopProdB_of_no_inner`,
  `demazureMul_signedPerm_eq_hopProdB_of_sign_false`, and erratum counterexamples.
* Worked `B_5` example (lines 686–698): `cycProdB_example_finFive`,
  `demazureMul_signedPerm_eq_hopProdB_example_finFive`.

## Formalization Notes

* `\label{thm:b_main}`: The literal statement (`main.tex` line 676) omits the `n`-th hopping
  factor `h_{n, w ↖ n}` (0-based `i = n - 1`), even though the worked `B_5` example on line 690
  applies `h_{5, [-5]}` (`thm_b_main_missing_last_hop_counterexample`). Moreover, the
  unrestricted claim `w ⋆ v = hopProdB w (w * v)` (even with all `n` factors) can fail when
  some cyclic-block exponent satisfies `r + j r > n` (equivalently, some `x ∈ (a, 2n - 1 - a)`
  lies strictly between `Fin.rev a` and `a` in `unfoldB n w`, which is the exact obstruction to
  `cycHopList` matching `leftSubwordB` at every block; certain elements violating this bound,
  such as `[-1, -2] ∈ B_2`, still satisfy `w ⋆ v = hopProdB w (w * v)` for all `v`). Concrete
  counterexamples hold in `B_2` (`thm_b_main_finTwo_counterexample`) and on the paper's `B_5`
  element `w = [-5, 3, 1, -2, 4]` with `v = [1, 2, 3, -4, -5]`
  (`thm_b_main_finFive_counterexample`). Line 686 of `main.tex` also misprints the cyclic
  decomposition exponents of `[-5, 3, 1, -2, 4]` as `(2, 6, 1, 4, 9)` (reading off the 0-based
  positions of `1, ..., 5` in `unfold(w)` rather than shift counts); the true 0-based exponents
  are `![2, 5, 1, 1, 1]` (`cycProdB_example_finFive`).
-/

public section

namespace Papers.arxiv_2303_03618

section HopProdB

/-- Suffix type-`B` hopping product `h_{n-1, w ↖ (n-1)} ∘ ⋯ ∘ h_{i, w ↖ i}` applied to `u`. -/
noncomputable def hopProdFromB {n : ℕ} (w : SignedPerm n) (i : ℕ) (u : SignedPerm n) :
    SignedPerm n :=
  if hi : i < n then
    hopProdFromB w (i + 1) (hopB ⟨i, by omega⟩ (leftSubwordB w ⟨i, hi⟩) u)
  else
    u
termination_by n - i

/-- For `n ≤ i`, `hopProdFromB w i u = u`. -/
theorem hopProdFromB_of_ge {n : ℕ} (w : SignedPerm n) {i : ℕ} (hi : n ≤ i)
    (u : SignedPerm n) : hopProdFromB w i u = u := by
  rw [hopProdFromB, dite_eq_right (Nat.not_lt.mpr hi)]

/-- For `i < n`, `hopProdFromB w i u` applies `hopB i (leftSubwordB w i)` and continues at
`i + 1`. -/
theorem hopProdFromB_of_lt {n : ℕ} (w : SignedPerm n) {i : ℕ} (hi : i < n)
    (u : SignedPerm n) :
    hopProdFromB w i u =
      hopProdFromB w (i + 1) (hopB ⟨i, by omega⟩ (leftSubwordB w ⟨i, hi⟩) u) := by
  rw [hopProdFromB, dite_eq_left hi]

/-- The full type-`B` hopping product `h_{n-1, w ↖ (n-1)} ∘ ⋯ ∘ h_{0, w ↖ 0}` applied to `u`. -/
noncomputable def hopProdB {n : ℕ} (w u : SignedPerm n) : SignedPerm n :=
  hopProdFromB w 0 u

/-- Definitional unfolding of `hopProdB`. -/
theorem hopProdB_def {n : ℕ} (w u : SignedPerm n) :
    hopProdB w u = hopProdFromB w 0 u := (rfl)

/-- `hopProdB w u` agrees with left folding `hopB a (leftSubwordB w a)` over `Fin n`. -/
theorem hopProdB_eq_foldl {n : ℕ} (w u : SignedPerm n) :
    hopProdB w u =
      (List.finRange n).foldl
        (fun acc a ↦ hopB ⟨a.val, by omega⟩ (leftSubwordB w a) acc) u := by
  rw [hopProdB_def]
  suffices h : ∀ k i (hi : i ≤ n) (hk : k = n - i) u,
      hopProdFromB w i u =
        ((List.finRange n).drop i).foldl
          (fun acc a ↦ hopB ⟨a.val, by omega⟩ (leftSubwordB w a) acc) u by
    simpa using h n 0 (Nat.zero_le _) rfl u
  intro k
  induction k with
  | zero =>
    intro i hi hk u
    have heq : i = n := by omega
    subst heq
    rw [hopProdFromB_of_ge w le_rfl, List.drop_of_length_le (by simp)]
    rfl
  | succ k ih =>
    intro i hi hk u
    have hilt : i < n := by omega
    rw [hopProdFromB_of_lt w hilt, ih (i + 1) (by omega) (by omega)]
    have hdrop : (List.finRange n).drop i = ⟨i, hilt⟩ :: (List.finRange n).drop (i + 1) := by
      have hlen : i < (List.finRange n).length := by simpa using hilt
      rw [← List.getElem_cons_drop hlen]
      simp
    rw [hdrop, List.foldl_cons]

end HopProdB

section UnconditionalHopListB

/-- Recursive cyclic-block hopping list for `cycB n i b`, defined unconditionally for all
`i + b < 2 * n`. -/
def cycHopList (n i b : ℕ) : List (Fin (2 * n)) :=
  match b with
  | 0 => []
  | b + 1 =>
    if h : i + b < 2 * n - 1 then
      ⟨i + 1, by omega⟩ :: (cycHopList n (i + 1) b).map
        (unfoldB n (simpleB n (foldIdxB n i (by omega))))
    else
      []

/-- `cycHopList n i 0` is the empty list. -/
@[simp] theorem cycHopList_zero (n i : ℕ) : cycHopList n i 0 = [] := (rfl)

/-- Step recurrence for `cycHopList n i (b + 1)`. -/
theorem cycHopList_succ (n i b : ℕ) :
    cycHopList n i (b + 1) =
      if h : i + b < 2 * n - 1 then
        ⟨i + 1, by omega⟩ :: (cycHopList n (i + 1) b).map
          (unfoldB n (simpleB n (foldIdxB n i (by omega))))
      else
        [] := (rfl)

/-- Step recurrence for `cycHopList n i (b + 1)` when `i + b < 2 * n - 1`. -/
theorem cycHopList_succ_lt {n i b : ℕ} (h : i + b < 2 * n - 1) :
    cycHopList n i (b + 1) =
      ⟨i + 1, by omega⟩ :: (cycHopList n (i + 1) b).map
        (unfoldB n (simpleB n (foldIdxB n i (by omega)))) := by
  rw [cycHopList_succ, dite_eq_left h]

private lemma simpleB_foldIdxB_map_gt {n k : ℕ} (hk : k < 2 * n - 1) {r : Fin (2 * n)}
    (hr : (⟨k + 1, by omega⟩ : Fin (2 * n)) < r) :
    (⟨k, by omega⟩ : Fin (2 * n)) < unfoldB n (simpleB n (foldIdxB n k hk)) r := by
  rw [← hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB hk, hopUnfoldStep_def, Fin.lt_def]
  have hrlt := r.isLt
  have hr_val : k + 1 < r.val := hr
  split_ifs
  · simp only [Equiv.swap_apply_def, apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff]
    split_ifs <;> omega
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega

/-- Every element of `cycHopList n i b` is strictly greater than `i` when `i + b < 2 * n`. -/
theorem cycHopList_gt {n i b : ℕ} (hib : i + b < 2 * n) {q : Fin (2 * n)}
    (hq : q ∈ cycHopList n i b) : (⟨i, by omega⟩ : Fin (2 * n)) < q := by
  induction b generalizing i q with
  | zero => simp at hq
  | succ b ih =>
    have hbi : i + b < 2 * n - 1 := by omega
    rw [cycHopList_succ_lt hbi, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨r, hr, rfl⟩
    · exact Fin.lt_def.mpr (by dsimp; omega)
    · exact simpleB_foldIdxB_map_gt (by omega) (ih (by omega) hr)

private lemma foldIdxB_congr_proof {n k : ℕ} (h₁ h₂ : k < 2 * n - 1) :
    foldIdxB n k h₁ = foldIdxB n k h₂ := rfl

/-- Unconditional cyclic-block Demazure hopping formula: for all
`i + b < 2 * n`, `cycB n i b ⋆ v = hopB ⟨i, _⟩ (cycHopList n i b) (cycB n i b * v)`. -/
theorem demazureMul_cycB_cycHopList {n i b : ℕ} (hib : i + b < 2 * n) (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul (cycB n i b) v =
      hopB ⟨i, by omega⟩ (cycHopList n i b) (cycB n i b * v) := by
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
    have hmul : cycB n i (b + 1) =
        cs.demazureMul (simpleB n (foldIdxB n i hi)) (cycB n (i + 1) b) := by
      rw [cycB_succ_left hbi, PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add cs hlen]
    have hss : simpleB n (foldIdxB n i hi) * (cycB n i (b + 1) * v) = cycB n (i + 1) b * v := by
      rw [cycB_succ_left hbi, ← mul_assoc, ← mul_assoc, simpleB_mul_self, one_mul]
    conv_lhs =>
      rw [hmul, cs.demazureMul_assoc, ih (i := i + 1) (by omega) v,
        demazureMul_simpleB_foldIdxB hi, ← hss]
    rw [hopB_singleton_mul_hopB_cons hi
        (fun q hq ↦ cycHopList_gt (n := n) (i := i + 1) (b := b) (by omega) hq),
      cycHopList_succ_lt hbi]

private lemma unfoldB_cycSuffixB_gt_of_gt {n i : ℕ} (j : Fin n → ℕ)
    (hj : ∀ r : Fin n, j r < 2 * (n - r.val)) {z : Fin (2 * n)}
    (hz : z.val ≤ 2 * n - 1 - i) :
    (unfoldB n (cycSuffixB n i j) z).val ≤ 2 * n - 1 - i := by
  by_contra hgt
  have hgt' : 2 * n - 1 - i < (unfoldB n (cycSuffixB n i j) z).val := Nat.not_le.mp hgt
  have hfix := unfoldB_cycSuffixB_fixes_lt j hj (Or.inr hgt')
  have hfix' : unfoldB n (cycSuffixB n i j) (unfoldB n (cycSuffixB n i j) z) =
      unfoldB n (cycSuffixB n i j) z := hfix
  have hz_eq := (unfoldB n (cycSuffixB n i j)).injective hfix'
  rw [hz_eq] at hgt'
  omega

/-- Length additivity for multiplying a suffix cyclic-block product `cycSuffixB n (i + 1) j` on
the right by `cycB n i b` (`i < n`, `i + b < 2 * n`). -/
theorem lengthB_cycSuffixB_mul_cycB {n i b : ℕ} (hi : i < n) (hib : i + b < 2 * n)
    (j : Fin n → ℕ) (hj : ∀ r : Fin n, j r < 2 * (n - r.val)) :
    lengthB n (cycSuffixB n (i + 1) j * cycB n i b) =
      lengthB n (cycSuffixB n (i + 1) j) + b := by
  set σ := cycSuffixB n (i + 1) j
  induction b with
  | zero => simp [cycB_zero]
  | succ b ih =>
    have hlt : i + b < 2 * n - 1 := by omega
    rw [cycB_succ_lt hlt, ← mul_assoc, ← signedPermCoxeterSystem_length,
      ← signedPermCoxeterSystem_simple]
    have hnd : ¬ (signedPermCoxeterSystem n).IsRightDescent (σ * cycB n i b)
        (foldIdxB n (i + b) hlt) := by
      rw [isRightDescent_signedPermCoxeterSystem_iff, Fin.not_lt, Fin.le_iff_val_le_val,
        foldIdxB_def, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      by_cases hbn : i + b < n
      · rw [dite_eq_left hbn]
        dsimp only
        have h1 : unfoldB n (cycB n i b) ⟨i + b, by omega⟩ = ⟨i, by omega⟩ :=
          unfoldB_cycB_apply_add n i b hi (by omega)
        have h1σ : (unfoldB n σ (unfoldB n (cycB n i b) ⟨i + b, by omega⟩)).val = i := by
          rw [h1, unfoldB_cycSuffixB_fixes_lt j hj (Or.inl (by dsimp only; omega))]
        have h2c : (unfoldB n (cycB n i b) ⟨i + b + 1, by omega⟩).val =
            if i + b + 1 = n then 2 * n - 1 - i else i + b + 1 := by
          rw [unfoldB_cycB n i b hi (by omega)]
          dsimp only
          split_ifs <;> omega
        rw [h1σ]
        by_cases hlast : i + b + 1 = n
        · have h2v : (unfoldB n (cycB n i b) ⟨i + b + 1, by omega⟩).val = 2 * n - 1 - i := by
            rw [h2c, ite_eq_left hlast]
          have h2σ : (unfoldB n σ (unfoldB n (cycB n i b) ⟨i + b + 1, by omega⟩)).val =
              2 * n - 1 - i := by
            rw [unfoldB_cycSuffixB_fixes_lt j hj (Or.inr (by omega)), h2v]
          rw [h2σ]
          omega
        · have h2v : (unfoldB n (cycB n i b) ⟨i + b + 1, by omega⟩).val = i + b + 1 := by
            rw [h2c, ite_eq_right hlast]
          have hi1 : i + 1 < n := by omega
          have hge : (⟨i + 1, by omega⟩ : Fin (2 * n)) ≤
              unfoldB n σ (unfoldB n (cycB n i b) ⟨i + b + 1, by omega⟩) :=
            (unfoldB_cycSuffixB_ge_iff hi1 j hj _).mpr
              (Fin.le_def.mpr (by rw [h2v]; change i + 1 ≤ i + b + 1; omega))
          have hge_val : i + 1 ≤
              (unfoldB n σ (unfoldB n (cycB n i b) ⟨i + b + 1, by omega⟩)).val := hge
          omega
      · rw [dite_eq_right hbn]
        dsimp only
        have heq1 : (⟨2 * n - 2 - (i + b) + 1, by omega⟩ : Fin (2 * n)) =
            Fin.rev ⟨i + b, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        have h1 : unfoldB n (cycB n i b) ⟨2 * n - 2 - (i + b) + 1, by omega⟩ =
            Fin.rev ⟨i, by omega⟩ := by
          rw [heq1, unfoldB_cycB_apply_rev_add n i b hi (by omega)]
        have h1σ : (unfoldB n σ
            (unfoldB n (cycB n i b) ⟨2 * n - 2 - (i + b) + 1, by omega⟩)).val =
            2 * n - 1 - i := by
          rw [h1, unfoldB_cycSuffixB_fixes_lt j hj (Or.inr (by simp [Fin.val_rev]; omega))]
          simp only [Fin.val_rev]
          omega
        have h2c : (unfoldB n (cycB n i b) ⟨2 * n - 2 - (i + b), by omega⟩).val ≤ n - 1 := by
          rw [unfoldB_cycB n i b hi (by omega)]
          dsimp only
          split_ifs <;> omega
        rw [h1σ]
        by_cases hi1 : i + 1 < n
        · have h2σ := unfoldB_cycSuffixB_gt_of_gt (i := i + 1) j hj
            (z := unfoldB n (cycB n i b) ⟨2 * n - 2 - (i + b), by omega⟩) (by omega)
          dsimp only [σ] at h2σ ⊢
          omega
        · have hσ_eq : σ = 1 := cycSuffixB_eq_self_of_ge (by omega) j
          rw [hσ_eq, map_one, Equiv.Perm.one_apply]
          omega
    rw [(signedPermCoxeterSystem n).not_isRightDescent_iff.mp hnd,
      signedPermCoxeterSystem_length, ih (by omega)]
    omega

/-- Unconditional suffix hopping composition along `cycHopList`, using the exact mapped lists
`(cycHopList n i (j ⟨i, _⟩)).map (unfoldB n (cycSuffixB n (i + 1) j))`. -/
noncomputable def hopListFromB (n : ℕ) (j : Fin n → ℕ) (i : ℕ) (u : SignedPerm n) :
    SignedPerm n :=
  if hi : i < n then
    hopListFromB n j (i + 1)
      (hopB ⟨i, by omega⟩
        ((cycHopList n i (j ⟨i, hi⟩)).map (unfoldB n (cycSuffixB n (i + 1) j))) u)
  else
    u
termination_by n - i

/-- For `n ≤ i`, `hopListFromB n j i u = u`. -/
theorem hopListFromB_of_ge (n : ℕ) (j : Fin n → ℕ) {i : ℕ} (hi : n ≤ i) (u : SignedPerm n) :
    hopListFromB n j i u = u := by
  rw [hopListFromB, dite_eq_right (Nat.not_lt.mpr hi)]

/-- For `i < n`, `hopListFromB n j i u` applies `hopB` along the suffix-mapped `cycHopList` and
continues at `i + 1`. -/
theorem hopListFromB_of_lt (n : ℕ) (j : Fin n → ℕ) {i : ℕ} (hi : i < n) (u : SignedPerm n) :
    hopListFromB n j i u =
      hopListFromB n j (i + 1)
        (hopB ⟨i, by omega⟩
          ((cycHopList n i (j ⟨i, hi⟩)).map (unfoldB n (cycSuffixB n (i + 1) j))) u) := by
  rw [hopListFromB, dite_eq_left hi]

/-- Unconditional type-`B` Demazure hopping formula valid for all `w, v : SignedPerm n`
represented via `cycProdB n n j = w`. -/
theorem demazureMul_signedPerm_eq_hopListB {n : ℕ} {w : SignedPerm n} {j : Fin n → ℕ}
    (hj : ∀ r : Fin n, j r < 2 * (n - r.val)) (hw : cycProdB n n j = w) (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul w v = hopListFromB n j 0 (w * v) := by
  let cs := signedPermCoxeterSystem n
  suffices h : ∀ k i (hi : i ≤ n) (hk : k = n - i) (v : SignedPerm n),
      cs.demazureMul (cycSuffixB n i j) v = hopListFromB n j i (cycSuffixB n i j * v) by
    have h0 := h n 0 (Nat.zero_le n) rfl v
    have hsuf : cycSuffixB n 0 j = w := by
      have hp := cycProdB_eq_cycSuffixB_mul j 0 (Nat.zero_le n)
      rw [hw, cycProdB_zero, mul_one] at hp
      exact hp.symm
    rwa [hsuf] at h0
  intro k
  induction k with
  | zero =>
    intro i hi hk v
    have heq : i = n := by omega
    rw [heq, cycSuffixB_eq_self_of_ge le_rfl, cs.one_demazureMul, one_mul,
      hopListFromB_of_ge n j le_rfl]
  | succ k ih =>
    intro i hi hk v
    have hin : i < n := by omega
    have hji : i + j ⟨i, hin⟩ < 2 * n := by
      have := hj ⟨i, hin⟩
      dsimp only at this
      omega
    have hlen : cs.length (cycSuffixB n (i + 1) j * cycB n i (j ⟨i, hin⟩)) =
        cs.length (cycSuffixB n (i + 1) j) + cs.length (cycB n i (j ⟨i, hin⟩)) := by
      rw [signedPermCoxeterSystem_length, signedPermCoxeterSystem_length,
        signedPermCoxeterSystem_length, lengthB_cycSuffixB_mul_cycB hin hji j hj,
        lengthB_cycB hji]
    have hdem : cycSuffixB n i j =
        cs.demazureMul (cycSuffixB n (i + 1) j) (cycB n i (j ⟨i, hin⟩)) := by
      rw [cycSuffixB_eq_mul_cycB hin j,
        PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add cs hlen]
    conv_lhs =>
      rw [hdem, cs.demazureMul_assoc, demazureMul_cycB_cycHopList hji v]
      rw [ih (i + 1) (by omega) (by omega)]
      rw [cycSuffixB_mul_hopB (Nat.lt_succ_self i) j hj]
      rw [← mul_assoc, ← cycSuffixB_eq_mul_cycB hin j]
    rw [hopListFromB_of_lt n j hin]

/-- Unconditional type-`B` Demazure formula via unfolding into type `A` and applying `hopProdA`. -/
theorem demazureMul_signedPerm_eq_foldB_hopProdA {n : ℕ} (w v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul w v =
      foldB n (hopProdA (unfoldB n w) (unfoldB n (w * v))) := by
  rw [demazureMul_signedPerm_eq_foldB, demazureMul_perm_eq_hopProdA, map_mul]

end UnconditionalHopListB

section ExamplesAndCounterexamples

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

private lemma unfoldB_cycB_finTwo_three :
    unfoldB 2 (cycB 2 0 3) = ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩ := by
  ext i
  rw [unfoldB_cycB 2 0 3 (by omega) (by omega)]
  fin_cases i <;> decide

/-- Erratum counterexample for `\label{thm:b_main}` in `B_2`: for `w = s_0 s_1 s_0 = [-1, 2]`
and `v = s_0 s_1 s_0 s_1 = [-1, -2]`, `(signedPermCoxeterSystem 2).demazureMul w v ≠
hopProdB w (w * v)`. -/
theorem thm_b_main_finTwo_counterexample :
    let w : SignedPerm 2 := simpleB 2 0 * simpleB 2 1 * simpleB 2 0
    let v : SignedPerm 2 := simpleB 2 0 * simpleB 2 1 * simpleB 2 0 * simpleB 2 1
    (signedPermCoxeterSystem 2).demazureMul w v ≠ hopProdB w (w * v) := by
  intro w v
  have hw : cycB 2 0 3 = w := by
    have h1 : cycB 2 0 1 = simpleB 2 0 := by
      rw [cycB_succ_lt (by omega), cycB_zero, one_mul]
      congr 1; apply Fin.ext; rw [foldIdxB_def, dite_eq_left (by omega)]; rfl
    have h2 : cycB 2 0 2 = simpleB 2 0 * simpleB 2 1 := by
      rw [cycB_succ_lt (by omega), h1]
      congr 2; apply Fin.ext; rw [foldIdxB_def, dite_eq_left (by omega)]; rfl
    rw [cycB_succ_lt (by omega), h2]
    congr 2; apply Fin.ext; rw [foldIdxB_def, dite_eq_right (by omega)]; rfl
  have hl1 : leftSubwordB w ⟨1, by omega⟩ = [] := by
    rw [leftSubwordB_def, ← hw, unfoldB_cycB_finTwo_three]
    decide
  have hhop : hopProdB w (w * v) = hopB 0 (leftSubwordB w 0) (w * v) := by
    rw [hopProdB_def, hopProdFromB_of_lt w (by omega), hopProdFromB_of_lt w (by omega), hl1,
      hopB_nil, hopProdFromB_of_ge w le_rfl]
    rfl
  rw [hhop, ← hw]
  exact prop_b_cyclehop_leftSubwordB_counterexample

/-- Erratum counterexample for the literal statement of `\label{thm:b_main}` (`main.tex` line
676), which omits the `n`-th hopping factor `h_{n, w ↖ n}` (0-based `i = n - 1`): in
`SignedPerm 2`, `w = simpleB 2 1` has no negative inner-betweenness obstructions, yet for
`v = simpleB 2 1`, `(signedPermCoxeterSystem 2).demazureMul w v ≠ hopB 0 (leftSubwordB w 0)
(w * v)`. -/
theorem thm_b_main_missing_last_hop_counterexample :
    let w : SignedPerm 2 := simpleB 2 1
    let v : SignedPerm 2 := simpleB 2 1
    (signedPermCoxeterSystem 2).demazureMul w v ≠ hopB 0 (leftSubwordB w 0) (w * v) := by
  intro w v h
  have hs1 : unfoldB 2 (simpleB 2 1) = ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ := by
    ext i
    rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl, unfoldB_simpleB_last 2 (by omega),
      TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.val_transposition_apply]
    fin_cases i <;> decide
  have hdem : (signedPermCoxeterSystem 2).demazureMul w v = w := by
    apply unfoldB_injective 2
    dsimp only [w, v]
    conv_lhs =>
      rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl, demazureMul_simpleB_last (by omega),
        simpleB_mul_self, unfoldB_hopB, map_one]
    rw [hs1]
    rw [hopUnfoldB_of_some (q := 2) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  have hl0 : leftSubwordB w 0 = [] := by
    rw [leftSubwordB_def, hs1]
    decide
  rw [hdem, show w * v = 1 from simpleB_mul_self 2 1, hl0, hopB_nil] at h
  have hu := congrArg (unfoldB 2) h
  rw [hs1, map_one] at hu
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 1 : ℕ)) hu) (by decide)

private lemma unfoldB_finFive_w :
    let w : SignedPerm 5 :=
      ⟨{ toFun := ![4, 2, 0, 1, 3], invFun := ![2, 3, 1, 4, 0],
         left_inv := by decide, right_inv := by decide }, ![true, false, false, true, false]⟩
    unfoldB 5 w = ⟨![5, 2, 0, 8, 3, 6, 1, 9, 7, 4], ![2, 6, 1, 4, 9, 0, 5, 8, 3, 7],
      by decide, by decide⟩ := by
  intro w
  ext i
  rw [val_unfoldB_apply]
  fin_cases i <;> decide

private lemma unfoldB_cycB_finFive_41 :
    unfoldB 5 (cycB 5 4 1) = ⟨![0, 1, 2, 3, 5, 4, 6, 7, 8, 9],
      ![0, 1, 2, 3, 5, 4, 6, 7, 8, 9], by decide, by decide⟩ := by
  ext i; rw [unfoldB_cycB 5 4 1 (by omega) (by omega)]; fin_cases i <;> decide

private lemma unfoldB_cycB_finFive_31 :
    unfoldB 5 (cycB 5 3 1) = ⟨![0, 1, 2, 4, 3, 6, 5, 7, 8, 9],
      ![0, 1, 2, 4, 3, 6, 5, 7, 8, 9], by decide, by decide⟩ := by
  ext i; rw [unfoldB_cycB 5 3 1 (by omega) (by omega)]; fin_cases i <;> decide

private lemma unfoldB_cycB_finFive_21 :
    unfoldB 5 (cycB 5 2 1) = ⟨![0, 1, 3, 2, 4, 5, 7, 6, 8, 9],
      ![0, 1, 3, 2, 4, 5, 7, 6, 8, 9], by decide, by decide⟩ := by
  ext i; rw [unfoldB_cycB 5 2 1 (by omega) (by omega)]; fin_cases i <;> decide

private lemma unfoldB_cycB_finFive_15 :
    unfoldB 5 (cycB 5 1 5) = ⟨![0, 2, 3, 8, 4, 5, 1, 6, 7, 9],
      ![0, 6, 1, 2, 4, 5, 7, 8, 3, 9], by decide, by decide⟩ := by
  ext i; rw [unfoldB_cycB 5 1 5 (by omega) (by omega)]; fin_cases i <;> decide

private lemma unfoldB_cycB_finFive_02 :
    unfoldB 5 (cycB 5 0 2) = ⟨![1, 2, 0, 3, 4, 5, 6, 9, 7, 8],
      ![2, 0, 1, 3, 4, 5, 6, 8, 9, 7], by decide, by decide⟩ := by
  ext i; rw [unfoldB_cycB 5 0 2 (by omega) (by omega)]; fin_cases i <;> decide

/-- Worked `B_5` cyclic-block decomposition for `w = [-5, 3, 1, -2, 4]` (`main.tex` line 686,
correcting the misprinted exponents `(2, 6, 1, 4, 9)` to 0-based `![2, 5, 1, 1, 1]`). -/
theorem cycProdB_example_finFive :
    let w : SignedPerm 5 :=
      ⟨{ toFun := ![4, 2, 0, 1, 3], invFun := ![2, 3, 1, 4, 0],
         left_inv := by decide, right_inv := by decide }, ![true, false, false, true, false]⟩
    cycProdB 5 5 ![2, 5, 1, 1, 1] = w := by
  intro w
  apply unfoldB_injective 5
  have hp : cycProdB 5 5 ![2, 5, 1, 1, 1] =
      cycB 5 4 1 * (cycB 5 3 1 * (cycB 5 2 1 * (cycB 5 1 5 * cycB 5 0 2))) := by
    rw [cycProdB_succ, cycProdB_succ, cycProdB_succ, cycProdB_succ, cycProdB_succ, cycProdB_zero,
      mul_one]
    rfl
  rw [hp]
  simp only [map_mul]
  rw [unfoldB_cycB_finFive_41, unfoldB_cycB_finFive_31, unfoldB_cycB_finFive_21,
    unfoldB_cycB_finFive_15, unfoldB_cycB_finFive_02, unfoldB_finFive_w]
  ext i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  fin_cases i <;> decide

private lemma cycHopList_finFive_41 : cycHopList 5 4 1 = [5] := by
  rw [cycHopList_succ_lt (by omega), cycHopList_zero, List.map_nil]
  rfl

private lemma cycHopList_finFive_31 : cycHopList 5 3 1 = [4] := by
  rw [cycHopList_succ_lt (by omega), cycHopList_zero, List.map_nil]
  rfl

private lemma cycHopList_finFive_21 : cycHopList 5 2 1 = [3] := by
  rw [cycHopList_succ_lt (by omega), cycHopList_zero, List.map_nil]
  rfl

private lemma cycHopList_finFive_02 : cycHopList 5 0 2 = [1, 2] := by
  rw [cycHopList_succ_lt (by omega), cycHopList_succ_lt (by omega), cycHopList_zero,
    List.map_nil, List.map_cons, List.map_nil, ← hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB,
    hopUnfoldStep_def]
  decide

private lemma cycHopList_finFive_15 : cycHopList 5 1 5 = [2, 3, 4, 8, 5] := by
  rw [cycHopList_succ_lt (by omega), cycHopList_succ_lt (by omega),
    cycHopList_succ_lt (by omega), cycHopList_succ_lt (by omega),
    cycHopList_succ_lt (by omega), cycHopList_zero, List.map_nil]
  simp only [List.map_cons, List.map_nil, ← hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB,
    hopUnfoldStep_def]
  decide

private lemma unfoldB_cycSuffixB_finFive_5 :
    unfoldB 5 (cycSuffixB 5 5 ![2, 5, 1, 1, 1]) = 1 := by
  rw [cycSuffixB_eq_self_of_ge le_rfl, map_one]

private lemma unfoldB_cycSuffixB_finFive_4 :
    unfoldB 5 (cycSuffixB 5 4 ![2, 5, 1, 1, 1]) =
      ⟨![0, 1, 2, 3, 5, 4, 6, 7, 8, 9], ![0, 1, 2, 3, 5, 4, 6, 7, 8, 9],
        by decide, by decide⟩ := by
  rw [cycSuffixB_eq_mul_cycB (by omega), map_mul, unfoldB_cycSuffixB_finFive_5, one_mul]
  exact unfoldB_cycB_finFive_41

private lemma unfoldB_cycSuffixB_finFive_3 :
    unfoldB 5 (cycSuffixB 5 3 ![2, 5, 1, 1, 1]) =
      ⟨![0, 1, 2, 5, 3, 6, 4, 7, 8, 9], ![0, 1, 2, 4, 6, 3, 5, 7, 8, 9],
        by decide, by decide⟩ := by
  rw [cycSuffixB_eq_mul_cycB (by omega), map_mul, unfoldB_cycSuffixB_finFive_4,
    show (![2, 5, 1, 1, 1] : Fin 5 → ℕ) ⟨3, by omega⟩ = 1 from rfl, unfoldB_cycB_finFive_31]
  ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply]; fin_cases i <;> decide

private lemma unfoldB_cycSuffixB_finFive_2 :
    unfoldB 5 (cycSuffixB 5 2 ![2, 5, 1, 1, 1]) =
      ⟨![0, 1, 5, 2, 3, 6, 7, 4, 8, 9], ![0, 1, 3, 4, 7, 2, 5, 6, 8, 9],
        by decide, by decide⟩ := by
  rw [cycSuffixB_eq_mul_cycB (by omega), map_mul, unfoldB_cycSuffixB_finFive_3,
    show (![2, 5, 1, 1, 1] : Fin 5 → ℕ) ⟨2, by omega⟩ = 1 from rfl, unfoldB_cycB_finFive_21]
  ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply]; fin_cases i <;> decide

private lemma unfoldB_cycSuffixB_finFive_1 :
    unfoldB 5 (cycSuffixB 5 1 ![2, 5, 1, 1, 1]) =
      ⟨![0, 5, 2, 8, 3, 6, 1, 7, 4, 9], ![0, 6, 2, 4, 8, 1, 5, 7, 3, 9],
        by decide, by decide⟩ := by
  rw [cycSuffixB_eq_mul_cycB (by omega), map_mul, unfoldB_cycSuffixB_finFive_2,
    show (![2, 5, 1, 1, 1] : Fin 5 → ℕ) ⟨1, by omega⟩ = 5 from rfl, unfoldB_cycB_finFive_15]
  ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply]; fin_cases i <;> decide

private lemma unfoldB_hopListFromB_finFive (u : SignedPerm 5) :
    unfoldB 5 (hopListFromB 5 ![2, 5, 1, 1, 1] 0 u) =
      hopUnfoldB 4 [5] (hopUnfoldB 3 [5] (hopUnfoldB 2 [5]
        (hopUnfoldB 1 [5, 2, 3, 8, 6] (hopUnfoldB 0 [5, 2] (unfoldB 5 u))))) := by
  rw [hopListFromB_of_lt 5 _ (by omega), hopListFromB_of_lt 5 _ (by omega),
    hopListFromB_of_lt 5 _ (by omega), hopListFromB_of_lt 5 _ (by omega),
    hopListFromB_of_lt 5 _ (by omega), hopListFromB_of_ge 5 _ le_rfl]
  have hj0 : (![2, 5, 1, 1, 1] : Fin 5 → ℕ) ⟨0, by omega⟩ = 2 := rfl
  have hj1 : (![2, 5, 1, 1, 1] : Fin 5 → ℕ) ⟨1, by omega⟩ = 5 := rfl
  have hj2 : (![2, 5, 1, 1, 1] : Fin 5 → ℕ) ⟨2, by omega⟩ = 1 := rfl
  have hj3 : (![2, 5, 1, 1, 1] : Fin 5 → ℕ) ⟨3, by omega⟩ = 1 := rfl
  have hj4 : (![2, 5, 1, 1, 1] : Fin 5 → ℕ) ⟨4, by omega⟩ = 1 := rfl
  rw [hj0, hj1, hj2, hj3, hj4, cycHopList_finFive_02, cycHopList_finFive_15,
    cycHopList_finFive_21, cycHopList_finFive_31, cycHopList_finFive_41,
    unfoldB_cycSuffixB_finFive_1, unfoldB_cycSuffixB_finFive_2, unfoldB_cycSuffixB_finFive_3,
    unfoldB_cycSuffixB_finFive_4, unfoldB_cycSuffixB_finFive_5]
  have hm0 : ([1, 2] : List (Fin 10)).map
      (⟨![0, 5, 2, 8, 3, 6, 1, 7, 4, 9], ![0, 6, 2, 4, 8, 1, 5, 7, 3, 9],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) = [5, 2] := by decide
  have hm1 : ([2, 3, 4, 8, 5] : List (Fin 10)).map
      (⟨![0, 1, 5, 2, 3, 6, 7, 4, 8, 9], ![0, 1, 3, 4, 7, 2, 5, 6, 8, 9],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) = [5, 2, 3, 8, 6] := by decide
  have hm2 : ([3] : List (Fin 10)).map
      (⟨![0, 1, 2, 5, 3, 6, 4, 7, 8, 9], ![0, 1, 2, 4, 6, 3, 5, 7, 8, 9],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) = [5] := by decide
  have hm3 : ([4] : List (Fin 10)).map
      (⟨![0, 1, 2, 3, 5, 4, 6, 7, 8, 9], ![0, 1, 2, 3, 5, 4, 6, 7, 8, 9],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) = [5] := by decide
  have hm4 : ([5] : List (Fin 10)).map (1 : Equiv.Perm (Fin 10)) = [5] := by decide
  rw [hm0, hm1, hm2, hm3, hm4]
  simp only [unfoldB_hopB]
  rfl

private lemma unfoldB_hopProdB_finFive (u : SignedPerm 5) :
    let w : SignedPerm 5 :=
      ⟨{ toFun := ![4, 2, 0, 1, 3], invFun := ![2, 3, 1, 4, 0],
         left_inv := by decide, right_inv := by decide }, ![true, false, false, true, false]⟩
    unfoldB 5 (hopProdB w u) =
      hopUnfoldB 4 [5] (hopUnfoldB 3 [5] (hopUnfoldB 2 [5]
        (hopUnfoldB 1 [5, 2, 8, 3, 6] (hopUnfoldB 0 [5, 2] (unfoldB 5 u))))) := by
  intro w
  have hl0 : leftSubwordB w 0 = [5, 2] := leftSubwordB_example_one
  have hl1 : leftSubwordB w 1 = [5, 2, 8, 3, 6] := leftSubwordB_example_two
  have hl2 : leftSubwordB w 2 = [5] := by rw [leftSubwordB_def, unfoldB_finFive_w]; decide
  have hl3 : leftSubwordB w 3 = [5] := by rw [leftSubwordB_def, unfoldB_finFive_w]; decide
  have hl4 : leftSubwordB w 4 = [5] := by rw [leftSubwordB_def, unfoldB_finFive_w]; decide
  rw [hopProdB_def, hopProdFromB_of_lt w (by omega), hopProdFromB_of_lt w (by omega),
    hopProdFromB_of_lt w (by omega), hopProdFromB_of_lt w (by omega),
    hopProdFromB_of_lt w (by omega), hopProdFromB_of_ge w le_rfl]
  change unfoldB 5 (hopB 4 (leftSubwordB w 4) (hopB 3 (leftSubwordB w 3)
    (hopB 2 (leftSubwordB w 2) (hopB 1 (leftSubwordB w 1) (hopB 0 (leftSubwordB w 0) u))))) = _
  rw [hl0, hl1, hl2, hl3, hl4]
  simp only [unfoldB_hopB]

/-- Erratum counterexample for `\label{thm:b_main}` on the paper's `B_5` element
`w = [-5, 3, 1, -2, 4]` with `v = [1, 2, 3, -4, -5]`:
`(signedPermCoxeterSystem 5).demazureMul w v ≠ hopProdB w (w * v)`. -/
theorem thm_b_main_finFive_counterexample :
    let w : SignedPerm 5 :=
      ⟨{ toFun := ![4, 2, 0, 1, 3], invFun := ![2, 3, 1, 4, 0],
         left_inv := by decide, right_inv := by decide }, ![true, false, false, true, false]⟩
    let v : SignedPerm 5 := ⟨1, ![false, false, false, true, true]⟩
    (signedPermCoxeterSystem 5).demazureMul w v ≠ hopProdB w (w * v) := by
  intro w v h
  have hj : ∀ r : Fin 5, (![2, 5, 1, 1, 1] : Fin 5 → ℕ) r < 2 * (5 - r.val) := by
    intro r; fin_cases r <;> decide
  have hu := congrArg (unfoldB 5) h
  rw [demazureMul_signedPerm_eq_hopListB hj cycProdB_example_finFive v,
    unfoldB_hopListFromB_finFive, unfoldB_hopProdB_finFive] at hu
  have hwv : unfoldB 5 (w * v) =
      ⟨![5, 2, 0, 1, 6, 3, 8, 9, 7, 4], ![2, 3, 1, 5, 9, 0, 4, 8, 6, 7],
        by decide, by decide⟩ := by
    have hv : unfoldB 5 v =
        ⟨![0, 1, 2, 6, 5, 4, 3, 7, 8, 9], ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9],
          by decide, by decide⟩ := by
      ext i; rw [val_unfoldB_apply]; fin_cases i <;> decide
    rw [map_mul, unfoldB_finFive_w, hv]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply]; fin_cases i <;> decide
  rw [hwv] at hu
  have h0 : hopUnfoldB (n := 5) 0 [5, 2]
      (⟨![5, 2, 0, 1, 6, 3, 8, 9, 7, 4], ![2, 3, 1, 5, 9, 0, 4, 8, 6, 7],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![5, 2, 0, 1, 6, 3, 8, 9, 7, 4], ![2, 3, 1, 5, 9, 0, 4, 8, 6, 7],
        by decide, by decide⟩ := hopUnfoldB_of_none (by simp only [hopStepB_def]; decide)
  have hL1 : hopUnfoldB (n := 5) 1 [5, 2, 3, 8, 6]
      (⟨![5, 2, 0, 1, 6, 3, 8, 9, 7, 4], ![2, 3, 1, 5, 9, 0, 4, 8, 6, 7],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![5, 2, 0, 8, 6, 3, 1, 9, 7, 4], ![2, 6, 1, 5, 9, 0, 4, 8, 3, 7],
        by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 6) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_some (q := 8) (by simp only [hopStepB_def, hopUnfoldStep_def]; decide),
      hopUnfoldB_of_some (q := 3) (by simp only [hopStepB_def, hopUnfoldStep_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  have hR1 : hopUnfoldB (n := 5) 1 [5, 2, 8, 3, 6]
      (⟨![5, 2, 0, 1, 6, 3, 8, 9, 7, 4], ![2, 3, 1, 5, 9, 0, 4, 8, 6, 7],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![5, 2, 0, 8, 3, 6, 1, 9, 7, 4], ![2, 6, 1, 4, 9, 0, 5, 8, 3, 7],
        by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 6) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_some (q := 3) (by simp only [hopStepB_def, hopUnfoldStep_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  rw [h0, hL1, hR1] at hu
  have hL2 : hopUnfoldB (n := 5) 2 [5]
      (⟨![5, 2, 0, 8, 6, 3, 1, 9, 7, 4], ![2, 6, 1, 5, 9, 0, 4, 8, 3, 7],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![5, 2, 0, 8, 6, 3, 1, 9, 7, 4], ![2, 6, 1, 5, 9, 0, 4, 8, 3, 7],
        by decide, by decide⟩ := hopUnfoldB_of_none (by simp only [hopStepB_def]; decide)
  have hL3 : hopUnfoldB (n := 5) 3 [5]
      (⟨![5, 2, 0, 8, 6, 3, 1, 9, 7, 4], ![2, 6, 1, 5, 9, 0, 4, 8, 3, 7],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![5, 2, 0, 8, 6, 3, 1, 9, 7, 4], ![2, 6, 1, 5, 9, 0, 4, 8, 3, 7],
        by decide, by decide⟩ := hopUnfoldB_of_none (by simp only [hopStepB_def]; decide)
  have hL4 : hopUnfoldB (n := 5) 4 [5]
      (⟨![5, 2, 0, 8, 6, 3, 1, 9, 7, 4], ![2, 6, 1, 5, 9, 0, 4, 8, 3, 7],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![5, 2, 0, 8, 6, 3, 1, 9, 7, 4], ![2, 6, 1, 5, 9, 0, 4, 8, 3, 7],
        by decide, by decide⟩ := hopUnfoldB_of_none (by simp only [hopStepB_def]; decide)
  have hR2 : hopUnfoldB (n := 5) 2 [5]
      (⟨![5, 2, 0, 8, 3, 6, 1, 9, 7, 4], ![2, 6, 1, 4, 9, 0, 5, 8, 3, 7],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![5, 2, 0, 8, 3, 6, 1, 9, 7, 4], ![2, 6, 1, 4, 9, 0, 5, 8, 3, 7],
        by decide, by decide⟩ := hopUnfoldB_of_none (by simp only [hopStepB_def]; decide)
  have hR3 : hopUnfoldB (n := 5) 3 [5]
      (⟨![5, 2, 0, 8, 3, 6, 1, 9, 7, 4], ![2, 6, 1, 4, 9, 0, 5, 8, 3, 7],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![5, 2, 0, 8, 3, 6, 1, 9, 7, 4], ![2, 6, 1, 4, 9, 0, 5, 8, 3, 7],
        by decide, by decide⟩ := hopUnfoldB_of_none (by simp only [hopStepB_def]; decide)
  have hR4 : hopUnfoldB (n := 5) 4 [5]
      (⟨![5, 2, 0, 8, 3, 6, 1, 9, 7, 4], ![2, 6, 1, 4, 9, 0, 5, 8, 3, 7],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![5, 2, 0, 8, 3, 6, 1, 9, 7, 4], ![2, 6, 1, 4, 9, 0, 5, 8, 3, 7],
        by decide, by decide⟩ := hopUnfoldB_of_none (by simp only [hopStepB_def]; decide)
  rw [hL2, hL3, hL4, hR2, hR3, hR4] at hu
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 10) ↦ (σ 4 : ℕ)) hu) (by decide)

/-- Worked `B_5` example from `main.tex` lines 689–698: for `w = [-5, 3, 1, -2, 4]` and
`v = [-4, 2, -1, -3, 5]`, both `(signedPermCoxeterSystem 5).demazureMul w v` and
`hopProdB w (w * v)` equal `[-2, -5, -1, -3, -4]`. -/
theorem demazureMul_signedPerm_eq_hopProdB_example_finFive :
    let w : SignedPerm 5 :=
      ⟨{ toFun := ![4, 2, 0, 1, 3], invFun := ![2, 3, 1, 4, 0],
         left_inv := by decide, right_inv := by decide }, ![true, false, false, true, false]⟩
    let v : SignedPerm 5 :=
      ⟨{ toFun := ![3, 1, 0, 2, 4], invFun := ![2, 1, 3, 0, 4],
         left_inv := by decide, right_inv := by decide }, ![true, false, true, true, false]⟩
    let res : SignedPerm 5 :=
      ⟨{ toFun := ![1, 4, 0, 2, 3], invFun := ![2, 0, 3, 4, 1],
         left_inv := by decide, right_inv := by decide }, ![true, true, true, true, true]⟩
    (signedPermCoxeterSystem 5).demazureMul w v = res ∧ hopProdB w (w * v) = res := by
  intro w v res
  have hwv : unfoldB 5 (w * v) =
      ⟨![1, 2, 4, 9, 3, 6, 0, 5, 7, 8], ![6, 0, 1, 4, 2, 7, 5, 8, 9, 3],
        by decide, by decide⟩ := by
    have hv : unfoldB 5 v =
        ⟨![6, 1, 9, 7, 4, 5, 2, 0, 8, 3], ![7, 1, 6, 9, 4, 5, 0, 3, 8, 2],
          by decide, by decide⟩ := by
      ext i; rw [val_unfoldB_apply]; fin_cases i <;> decide
    rw [map_mul, unfoldB_finFive_w, hv]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply]; fin_cases i <;> decide
  have hres : unfoldB 5 res =
      ⟨![8, 5, 9, 7, 6, 3, 2, 0, 4, 1], ![7, 9, 6, 5, 8, 1, 4, 3, 0, 2],
        by decide, by decide⟩ := by
    ext i; rw [val_unfoldB_apply]; fin_cases i <;> decide
  have h0 : hopUnfoldB (n := 5) 0 [5, 2]
      (⟨![1, 2, 4, 9, 3, 6, 0, 5, 7, 8], ![6, 0, 1, 4, 2, 7, 5, 8, 9, 3],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![1, 2, 9, 4, 3, 6, 5, 0, 7, 8], ![7, 0, 1, 4, 3, 6, 5, 8, 9, 2],
        by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 5) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  have h1L : hopUnfoldB (n := 5) 1 [5, 2, 3, 8, 6]
      (⟨![1, 2, 9, 4, 3, 6, 5, 0, 7, 8], ![7, 0, 1, 4, 3, 6, 5, 8, 9, 2],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![8, 2, 9, 4, 6, 3, 5, 0, 7, 1], ![7, 9, 1, 5, 3, 6, 4, 8, 0, 2],
        by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 6) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_some (q := 3) (by simp only [hopStepB_def, hopUnfoldStep_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  have h1R : hopUnfoldB (n := 5) 1 [5, 2, 8, 3, 6]
      (⟨![1, 2, 9, 4, 3, 6, 5, 0, 7, 8], ![7, 0, 1, 4, 3, 6, 5, 8, 9, 2],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![8, 2, 9, 4, 6, 3, 5, 0, 7, 1], ![7, 9, 1, 5, 3, 6, 4, 8, 0, 2],
        by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 6) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_some (q := 3) (by simp only [hopStepB_def, hopUnfoldStep_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  have h2 : hopUnfoldB (n := 5) 2 [5]
      (⟨![8, 2, 9, 4, 6, 3, 5, 0, 7, 1], ![7, 9, 1, 5, 3, 6, 4, 8, 0, 2],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![8, 5, 9, 7, 6, 3, 2, 0, 4, 1], ![7, 9, 6, 5, 8, 1, 4, 3, 0, 2],
        by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 5) (by simp only [hopStepB_def]; decide),
      hopUnfoldB_of_none (by simp only [hopStepB_def, hopUnfoldStep_def]; decide)]
    ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  have h3 : hopUnfoldB (n := 5) 3 [5]
      (⟨![8, 5, 9, 7, 6, 3, 2, 0, 4, 1], ![7, 9, 6, 5, 8, 1, 4, 3, 0, 2],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![8, 5, 9, 7, 6, 3, 2, 0, 4, 1], ![7, 9, 6, 5, 8, 1, 4, 3, 0, 2],
        by decide, by decide⟩ := hopUnfoldB_of_none (by simp only [hopStepB_def]; decide)
  have h4 : hopUnfoldB (n := 5) 4 [5]
      (⟨![8, 5, 9, 7, 6, 3, 2, 0, 4, 1], ![7, 9, 6, 5, 8, 1, 4, 3, 0, 2],
        by decide, by decide⟩ : Equiv.Perm (Fin 10)) =
      ⟨![8, 5, 9, 7, 6, 3, 2, 0, 4, 1], ![7, 9, 6, 5, 8, 1, 4, 3, 0, 2],
        by decide, by decide⟩ := hopUnfoldB_of_none (by simp only [hopStepB_def]; decide)
  have hj : ∀ r : Fin 5, (![2, 5, 1, 1, 1] : Fin 5 → ℕ) r < 2 * (5 - r.val) := by
    intro r; fin_cases r <;> decide
  refine ⟨unfoldB_injective 5 ?_, unfoldB_injective 5 ?_⟩
  · rw [demazureMul_signedPerm_eq_hopListB hj cycProdB_example_finFive v,
      unfoldB_hopListFromB_finFive, hwv, h0, h1L, h2, h3, h4, hres]
  · rw [unfoldB_hopProdB_finFive, hwv, h0, h1R, h2, h3, h4, hres]

end ExamplesAndCounterexamples

section MainTheoremB

/-- Equivalence between the cyclic-block bound `∀ r : Fin n, r.val + j r ≤ n` and the
no-inner-betweenness condition on `unfoldB n w`. -/
theorem cycProdB_bound_iff_no_inner_between {n : ℕ} {w : SignedPerm n} {j : Fin n → ℕ}
    (hj : ∀ r : Fin n, j r < 2 * (n - r.val)) (hw : cycProdB n n j = w) :
    (∀ r : Fin n, r.val + j r ≤ n) ↔
      ∀ a : Fin n, ∀ x : Fin (2 * n), a.val < x.val → x.val < 2 * n - 1 - a.val →
        ¬ ((unfoldB n w).symm (Fin.rev ⟨a.val, by omega⟩) < (unfoldB n w).symm x ∧
          (unfoldB n w).symm x < (unfoldB n w).symm ⟨a.val, by omega⟩) := by
  constructor
  · intro hbound a x hax1 hax2 hbet
    have hja : a.val + j a ≤ n := hbound a
    have hja2 : a.val + j a < 2 * n := by
      have := hj a
      omega
    let τ := unfoldB n (cycSuffixB n a.val j)
    let σ := unfoldB n (cycSuffixB n (a.val + 1) j)
    let c := unfoldB n (cycB n a.val (j a))
    have hτ_eq : τ = σ * c := by
      change unfoldB n (cycSuffixB n a.val j) = _
      rw [cycSuffixB_eq_mul_cycB a.isLt j, map_mul]
    have hord1 : τ.symm (Fin.rev ⟨a.val, by omega⟩) < τ.symm x := by
      have h1 := (unfoldB_cycSuffixB_order_iff a.isLt j hj
        (u := Fin.rev ⟨a.val, by omega⟩) (v := x)
        (by simp [Fin.val_rev]; omega) (by omega)).mpr
      rw [← hw] at hbet
      exact h1 hbet.1
    have hord2 : τ.symm x < τ.symm ⟨a.val, by omega⟩ := by
      have h2 := (unfoldB_cycSuffixB_order_iff a.isLt j hj
        (u := x) (v := ⟨a.val, by omega⟩)
        (by omega) (by dsimp only; omega)).mpr
      rw [← hw] at hbet
      exact h2 hbet.2
    have hsymm_a : τ.symm ⟨a.val, by omega⟩ = ⟨a.val + j a, hja2⟩ := by
      apply τ.symm_apply_eq.mpr
      rw [hτ_eq, Equiv.Perm.mul_apply]
      rw [show c ⟨a.val + j a, hja2⟩ = ⟨a.val, by omega⟩ from
          unfoldB_cycB_apply_add n a.val (j a) a.isLt hja2,
        unfoldB_cycSuffixB_fixes_lt j hj (Or.inl (by dsimp only; omega))]
    have hsymm_rev : τ.symm (Fin.rev ⟨a.val, by omega⟩) = Fin.rev ⟨a.val + j a, hja2⟩ := by
      apply τ.symm_apply_eq.mpr
      rw [hτ_eq, Equiv.Perm.mul_apply]
      rw [show c (Fin.rev ⟨a.val + j a, hja2⟩) = Fin.rev ⟨a.val, by omega⟩ from
          unfoldB_cycB_apply_rev_add n a.val (j a) a.isLt hja2,
        unfoldB_cycSuffixB_fixes_lt j hj (Or.inr (by simp [Fin.val_rev]; omega))]
    rw [hsymm_rev] at hord1
    rw [hsymm_a] at hord2
    have hv1 : (Fin.rev ⟨a.val + j a, hja2⟩).val < (τ.symm x).val := hord1
    have hv2 : (τ.symm x).val < a.val + j a := hord2
    rw [Fin.val_rev] at hv1
    dsimp only at hv1
    omega
  · intro hno r
    by_contra hbad
    have hgt : n < r.val + j r := Nat.not_le.mp hbad
    have hjr : j r < 2 * (n - r.val) := hj r
    have hrn : r.val + 2 ≤ n := by omega
    have hjr2 : r.val + j r < 2 * n := by omega
    let τ := unfoldB n (cycSuffixB n r.val j)
    let σ := unfoldB n (cycSuffixB n (r.val + 1) j)
    let c := unfoldB n (cycB n r.val (j r))
    have hτ_eq : τ = σ * c := by
      change unfoldB n (cycSuffixB n r.val j) = _
      rw [cycSuffixB_eq_mul_cycB r.isLt j, map_mul]
    let p : Fin (2 * n) := ⟨n, by omega⟩
    let y : Fin (2 * n) := c p
    have hy_gt : r.val < y.val := by
      by_contra hle
      rcases lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
      · have hfix := unfoldB_cycB_fixes_outside r.isLt hjr (x := y) (Or.inl hlt)
        have hpy : p = y := c.injective hfix.symm
        have := congrArg Fin.val hpy
        dsimp [p] at this
        omega
      · have hya : y = ⟨r.val, by omega⟩ := Fin.ext heq
        have hadd := unfoldB_cycB_apply_add n r.val (j r) r.isLt hjr2
        have hpy : p = ⟨r.val + j r, hjr2⟩ := c.injective (hya.trans hadd.symm)
        have := congrArg Fin.val hpy
        dsimp [p] at this
        omega
    have hy_lt : y.val < 2 * n - 1 - r.val := by
      by_contra hge
      rcases lt_or_eq_of_le (Nat.not_lt.mp hge) with hlt | heq
      · have hfix := unfoldB_cycB_fixes_outside r.isLt hjr (x := y) (Or.inr hlt)
        have hpy : p = y := c.injective hfix.symm
        have := congrArg Fin.val hpy
        dsimp [p] at this
        omega
      · have hyr : y = Fin.rev ⟨r.val, by omega⟩ := by
          ext; simp only [Fin.val_rev]; omega
        have hadd := unfoldB_cycB_apply_rev_add n r.val (j r) r.isLt hjr2
        have hpy : p = Fin.rev ⟨r.val + j r, hjr2⟩ := c.injective (hyr.trans hadd.symm)
        have := congrArg Fin.val hpy
        simp only [p, Fin.val_rev] at this
        omega
    let x : Fin (2 * n) := σ y
    have hx_gt : r.val < x.val := by
      by_contra hle
      have hlt : x.val < r.val + 1 := by omega
      have hfix := unfoldB_cycSuffixB_fixes_lt j hj (x := x) (Or.inl hlt)
      have hxy : y = x := σ.injective hfix.symm
      rw [← hxy] at hlt
      omega
    have hx_lt : x.val < 2 * n - 1 - r.val := by
      by_contra hge
      have hlt : 2 * n - 1 - (r.val + 1) < x.val := by omega
      have hfix := unfoldB_cycSuffixB_fixes_lt j hj (x := x) (Or.inr hlt)
      have hxy : y = x := σ.injective hfix.symm
      rw [← hxy] at hlt
      omega
    have hτx : τ.symm x = p := by
      apply τ.symm_apply_eq.mpr
      rw [hτ_eq, Equiv.Perm.mul_apply]
    have hsymm_r : τ.symm ⟨r.val, by omega⟩ = ⟨r.val + j r, hjr2⟩ := by
      apply τ.symm_apply_eq.mpr
      rw [hτ_eq, Equiv.Perm.mul_apply]
      rw [show c ⟨r.val + j r, hjr2⟩ = ⟨r.val, by omega⟩ from
          unfoldB_cycB_apply_add n r.val (j r) r.isLt hjr2,
        unfoldB_cycSuffixB_fixes_lt j hj (Or.inl (by dsimp only; omega))]
    have hsymm_rev : τ.symm (Fin.rev ⟨r.val, by omega⟩) = Fin.rev ⟨r.val + j r, hjr2⟩ := by
      apply τ.symm_apply_eq.mpr
      rw [hτ_eq, Equiv.Perm.mul_apply]
      rw [show c (Fin.rev ⟨r.val + j r, hjr2⟩) = Fin.rev ⟨r.val, by omega⟩ from
          unfoldB_cycB_apply_rev_add n r.val (j r) r.isLt hjr2,
        unfoldB_cycSuffixB_fixes_lt j hj (Or.inr (by simp [Fin.val_rev]; omega))]
    have hτ_ord1 : τ.symm (Fin.rev ⟨r.val, by omega⟩) < τ.symm x := by
      rw [hsymm_rev, hτx, Fin.lt_def, Fin.val_rev]
      dsimp only [p]
      omega
    have hτ_ord2 : τ.symm x < τ.symm ⟨r.val, by omega⟩ := by
      rw [hsymm_r, hτx, Fin.lt_def]
      dsimp only [p]
      omega
    have hw_ord1 : (unfoldB n w).symm (Fin.rev ⟨r.val, by omega⟩) < (unfoldB n w).symm x := by
      rw [← hw]
      exact (unfoldB_cycSuffixB_order_iff r.isLt j hj
        (u := Fin.rev ⟨r.val, by omega⟩) (v := x)
        (by simp [Fin.val_rev]; omega) (by omega)).mp hτ_ord1
    have hw_ord2 : (unfoldB n w).symm x < (unfoldB n w).symm ⟨r.val, by omega⟩ := by
      rw [← hw]
      exact (unfoldB_cycSuffixB_order_iff r.isLt j hj
        (u := x) (v := ⟨r.val, by omega⟩)
        (by omega) (by dsimp only; omega)).mp hτ_ord2
    exact hno r x hx_gt hx_lt ⟨hw_ord1, hw_ord2⟩

private lemma simpleB_foldIdxB_fix_between {n k : ℕ} {x : Fin (2 * n)}
    (hx1 : k + 1 < x.val) (hx2 : x.val < 2 * n - 2 - k) :
    unfoldB n (simpleB n (foldIdxB n k (by omega))) x = x := by
  apply Fin.ext
  rw [← hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB (by omega), hopUnfoldStep_def]
  have hxlt := x.isLt
  split_ifs
  · simp only [Equiv.swap_apply_def, apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff]
    split_ifs <;> omega
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega

private lemma simpleB_foldIdxB_apply_rev_succ {n k : ℕ} (hk : k < n - 1) :
    unfoldB n (simpleB n (foldIdxB n k (by omega))) ⟨2 * n - 1 - (k + 1), by omega⟩ =
      ⟨2 * n - 1 - k, by omega⟩ := by
  apply Fin.ext
  rw [← hopUnfoldStep_eq_unfoldB_simpleB_foldIdxB (by omega), hopUnfoldStep_def]
  split_ifs with hrev
  · have := congrArg Fin.val hrev; simp [Fin.val_rev] at this; omega
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      apply_ite (Fin.val (n := 2 * n)), Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega

/-- When `i < n` and `i + b ≤ n`, `cycHopList n i b` coincides with `leftSubwordB (cycB n i b) i`.
-/
theorem cycHopList_eq_leftSubwordB {n i b : ℕ} (hi : i < n) (hib : i + b ≤ n) :
    cycHopList n i b = leftSubwordB (cycB n i b) ⟨i, hi⟩ := by
  rw [leftSubwordB_cycB_of_add_le hi hib]
  induction b generalizing i with
  | zero =>
    rw [ite_eq_left (by omega), cycHopList_zero]
    rfl
  | succ b ih =>
    have hbi : i + b < 2 * n - 1 := by omega
    rw [cycHopList_succ_lt hbi]
    by_cases hlt : i + (b + 1) < n
    · rw [ite_eq_left hlt]
      have hib' : (i + 1) + b ≤ n := by omega
      have ih' := ih (by omega) hib'
      rw [ite_eq_left (by omega)] at ih'
      rw [ih', List.finRange_succ, List.map_cons, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      have hklt := k.isLt
      rw [Function.comp_apply, Function.comp_apply,
        simpleB_foldIdxB_fix_between (by dsimp; omega) (by dsimp; omega)]
      exact Fin.ext (by dsimp; omega)
    · rw [ite_eq_right hlt]
      have heq : i + (b + 1) = n := by omega
      cases b with
      | zero =>
        have hin : i = n - 1 := by omega
        subst hin
        rw [cycHopList_zero, List.map_nil]
        apply List.ext_getElem (by simp)
        intro m hm1 hm2
        have hm0 : m = 0 := by simp at hm1; omega
        subst hm0
        simp [Fin.ext_iff]
        omega
      | succ b =>
        have ih' := ih (i := i + 1) (by omega) (by omega)
        rw [ite_eq_right (by omega)] at ih'
        rw [ih', List.map_append, List.map_map, List.map_singleton,
          simpleB_foldIdxB_apply_rev_succ (by omega)]
        have hhead :
            (List.finRange (b + 1 + 1 - 1)).map
                (fun k ↦ (⟨i + 1 + k.val, by omega⟩ : Fin (2 * n))) =
              ⟨i + 1, by omega⟩ :: (List.finRange (b + 1 - 1)).map
                (unfoldB n (simpleB n (foldIdxB n i (by omega))) ∘
                  fun k ↦ ⟨i + 1 + 1 + k.val, by omega⟩) := by
          apply List.ext_getElem (by simp)
          intro m hm1 hm2
          cases m with
          | zero =>
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              List.getElem_cons_zero]
          | succ m =>
            have hklt : m < b + 1 - 1 := by simp at hm2; omega
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              List.getElem_cons_succ, Function.comp_apply]
            rw [simpleB_foldIdxB_fix_between (by dsimp; omega) (by dsimp; omega)]
            exact Fin.ext (by dsimp; omega)
        rw [← List.cons_append, ← hhead]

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

/-- Suffix-mapped cyclic-block hopping list matches `leftSubwordB w ⟨i, hi⟩` whenever
`i + j ⟨i, hi⟩ ≤ n`. -/
theorem map_cycSuffixB_cycHopList_eq_leftSubwordB {n i : ℕ} (hi : i < n)
    {w : SignedPerm n} {j : Fin n → ℕ}
    (hj : ∀ r : Fin n, j r < 2 * (n - r.val)) (hw : cycProdB n n j = w)
    (hib : i + j ⟨i, hi⟩ ≤ n) :
    (cycHopList n i (j ⟨i, hi⟩)).map (unfoldB n (cycSuffixB n (i + 1) j)) =
      leftSubwordB w ⟨i, hi⟩ := by
  rw [cycHopList_eq_leftSubwordB hi hib]
  set c := cycB n i (j ⟨i, hi⟩)
  set σ := unfoldB n (cycSuffixB n (i + 1) j)
  set τ := unfoldB n (cycSuffixB n i j)
  have hτ_eq : τ = σ * unfoldB n c := by
    change unfoldB n (cycSuffixB n i j) = _
    rw [cycSuffixB_eq_mul_cycB hi j, map_mul]
  have hmem_range : ∀ z : Fin (2 * n),
      (i < (σ.symm z).val ∧ (σ.symm z).val ≤ 2 * n - 1 - i) ↔
        (i < z.val ∧ z.val ≤ 2 * n - 1 - i) := by
    intro z
    have hfix_inv : ∀ y : Fin (2 * n), y.val ≤ i ∨ 2 * n - 1 - i < y.val → σ y = y :=
      fun y hy ↦ unfoldB_cycSuffixB_fixes_lt j hj (by rcases hy with h | h <;> omega)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hle
        have hfix := hfix_inv z (Or.inl (Nat.not_lt.mp hle))
        have hzeq : σ.symm z = z := σ.symm_apply_eq.mpr hfix.symm
        rw [hzeq] at h1
        omega
      · by_contra hgt
        have hfix := hfix_inv z (Or.inr (Nat.not_le.mp hgt))
        have hzeq : σ.symm z = z := σ.symm_apply_eq.mpr hfix.symm
        rw [hzeq] at h2
        omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hle
        have hfix := hfix_inv (σ.symm z) (Or.inl (Nat.not_lt.mp hle))
        rw [σ.apply_symm_apply] at hfix
        rw [← hfix] at hle
        exact hle h1
      · by_contra hgt
        have hfix := hfix_inv (σ.symm z) (Or.inr (Nat.not_le.mp hgt))
        rw [σ.apply_symm_apply] at hfix
        rw [← hfix] at hgt
        exact hgt h2
  have hσ_i : σ ⟨i, by omega⟩ = ⟨i, by omega⟩ :=
    unfoldB_cycSuffixB_fixes_lt j hj (Or.inl (by dsimp only; omega))
  have hτ_symm_apply : ∀ z : Fin (2 * n), τ.symm z = (unfoldB n c).symm (σ.symm z) := by
    intro z
    change (τ⁻¹) z = _
    rw [hτ_eq, mul_inv_rev, Equiv.Perm.mul_apply]
    rfl
  let r : Fin (2 * n) → Fin (2 * n) → Prop := fun u v ↦ (unfoldB n w).symm u < (unfoldB n w).symm v
  apply eq_of_pairwise_of_mem_iff (r := r) (fun _ ↦ lt_irrefl _) (fun _ _ ↦ lt_asymm)
  · rw [List.pairwise_map, leftSubwordB_def]
    have hpair_c : (((List.finRange (2 * n)).map (unfoldB n c)).filter fun x ↦
        decide ((unfoldB n c).symm x < (unfoldB n c).symm ⟨i, by omega⟩ ∧
          i < x.val ∧ x.val ≤ 2 * n - 1 - i)).Pairwise
        (fun u v ↦ (unfoldB n c).symm u < (unfoldB n c).symm v) := by
      apply List.Pairwise.filter
      rw [List.pairwise_map]
      exact (pairwise_lt_finRange (2 * n)).imp fun hab ↦ by simpa using hab
    refine hpair_c.imp_of_mem ?_
    intro u v hu hv huv
    rw [List.mem_filter] at hu hv
    have hu_b := (decide_eq_true_eq.mp hu.2).2
    have hv_b := (decide_eq_true_eq.mp hv.2).2
    have hσu_b : i < (σ u).val ∧ (σ u).val ≤ 2 * n - 1 - i :=
      (hmem_range (σ u)).mp (by simpa [Equiv.symm_apply_apply] using hu_b)
    have hσv_b : i < (σ v).val ∧ (σ v).val ≤ 2 * n - 1 - i :=
      (hmem_range (σ v)).mp (by simpa [Equiv.symm_apply_apply] using hv_b)
    change (unfoldB n w).symm (σ u) < (unfoldB n w).symm (σ v)
    rw [← hw]
    refine (unfoldB_cycSuffixB_order_iff hi j hj
      (u := σ u) (v := σ v) (by omega) (by omega)).mp ?_
    change τ.symm (σ u) < τ.symm (σ v)
    rw [hτ_symm_apply, hτ_symm_apply, σ.symm_apply_apply, σ.symm_apply_apply]
    exact huv
  · rw [leftSubwordB_def]
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (pairwise_lt_finRange (2 * n)).imp fun hab ↦ by
      change (unfoldB n w).symm (unfoldB n w _) < (unfoldB n w).symm (unfoldB n w _)
      simpa using hab
  · intro z
    rw [List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_leftSubwordB] at hu ⊢
      have hσu_b : i < (σ u).val ∧ (σ u).val ≤ 2 * n - 1 - i :=
        (hmem_range (σ u)).mp (by simpa [Equiv.symm_apply_apply] using hu.2)
      refine ⟨?_, hσu_b.1, hσu_b.2⟩
      rw [← hw]
      refine (unfoldB_cycSuffixB_order_iff hi j hj
        (u := σ u) (v := ⟨i, by omega⟩) (by omega) (by dsimp only; omega)).mp ?_
      change τ.symm (σ u) < τ.symm ⟨i, by omega⟩
      rw [hτ_symm_apply, hτ_symm_apply, σ.symm_apply_apply, σ.symm_apply_eq.mpr hσ_i.symm]
      exact hu.1
    · intro hz
      rw [mem_leftSubwordB] at hz
      refine ⟨σ.symm z, ?_, σ.apply_symm_apply z⟩
      rw [mem_leftSubwordB]
      have hsz_b : i < (σ.symm z).val ∧ (σ.symm z).val ≤ 2 * n - 1 - i :=
        (hmem_range z).mpr hz.2
      refine ⟨?_, hsz_b.1, hsz_b.2⟩
      have hτ_ord : τ.symm z < τ.symm ⟨i, by omega⟩ := by
        dsimp only at hz
        refine (unfoldB_cycSuffixB_order_iff hi j hj
          (u := z) (v := ⟨i, by omega⟩) (by omega) (by dsimp only; omega)).mpr ?_
        rw [hw]
        exact hz.1
      rw [hτ_symm_apply, hτ_symm_apply, σ.symm_apply_eq.mpr hσ_i.symm] at hτ_ord
      exact hτ_ord

/-- Repaired type-`B` main theorem in terms of the cyclic-block
decomposition (sufficient condition, sharp for blockwise `cycHopList`/`leftSubwordB` matching):
if `w = cycProdB n n j` and `∀ r : Fin n, r.val + j r ≤ n`, then
`w ⋆ v = hopProdB w (w * v)`. -/
theorem demazureMul_signedPerm_eq_hopProdB {n : ℕ} {w : SignedPerm n} {j : Fin n → ℕ}
    (hw : cycProdB n n j = w) (hbound : ∀ r : Fin n, r.val + j r ≤ n) (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul w v = hopProdB w (w * v) := by
  have hj : ∀ r : Fin n, j r < 2 * (n - r.val) := fun r ↦ by
    have hr := hbound r
    have hrlt := r.isLt
    omega
  rw [demazureMul_signedPerm_eq_hopListB hj hw v, hopProdB_def]
  suffices h : ∀ k i (hi : i ≤ n) (hk : k = n - i) (u : SignedPerm n),
      hopListFromB n j i u = hopProdFromB w i u from h n 0 (Nat.zero_le n) rfl (w * v)
  intro k
  induction k with
  | zero =>
    intro i hi hk u
    have heq : i = n := by omega
    rw [heq, hopListFromB_of_ge n j le_rfl, hopProdFromB_of_ge w le_rfl]
  | succ k ih =>
    intro i hi hk u
    have hin : i < n := by omega
    rw [hopListFromB_of_lt n j hin, hopProdFromB_of_lt w hin,
      map_cycSuffixB_cycHopList_eq_leftSubwordB hin hj hw (hbound ⟨i, hin⟩)]
    exact ih (i + 1) (by omega) (by omega) _

/-- Repaired type-`B` main theorem in intrinsic one-line form (sufficient
condition, sharp for blockwise `cycHopList`/`leftSubwordB` matching): if no index
`x ∈ (a, 2n - 1 - a)` lies strictly between `Fin.rev a` and `a` in `unfoldB n w`, then
`w ⋆ v = hopProdB w (w * v)`. -/
theorem demazureMul_signedPerm_eq_hopProdB_of_no_inner {n : ℕ} {w : SignedPerm n}
    (hw : ∀ a : Fin n, ∀ x : Fin (2 * n), a.val < x.val → x.val < 2 * n - 1 - a.val →
      ¬ ((unfoldB n w).symm (Fin.rev ⟨a.val, by omega⟩) < (unfoldB n w).symm x ∧
        (unfoldB n w).symm x < (unfoldB n w).symm ⟨a.val, by omega⟩))
    (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul w v = hopProdB w (w * v) := by
  obtain ⟨j, ⟨hj, hcw⟩, _⟩ := existsUnique_cycProdB n w
  have hbound := (cycProdB_bound_iff_no_inner_between hj hcw).mpr hw
  exact demazureMul_signedPerm_eq_hopProdB hcw hbound v

/-- Specialization of `\label{thm:b_main}` to positive signed permutations (`∀ k, w.sign k = false`,
i.e., `w ∈ S_n ⊆ B_n`): `w ⋆ v = hopProdB w (w * v)` holds for all `v : SignedPerm n`. -/
theorem demazureMul_signedPerm_eq_hopProdB_of_sign_false {n : ℕ} {w : SignedPerm n}
    (hw : ∀ k : Fin n, w.sign k = false) (v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul w v = hopProdB w (w * v) := by
  refine demazureMul_signedPerm_eq_hopProdB_of_no_inner (fun a x _ _ hbad ↦ ?_) v
  let k : Fin n := w.perm.symm a
  have hpos : (unfoldB n w).symm ⟨a.val, by omega⟩ = ⟨k.val, by omega⟩ := by
    apply (unfoldB n w).symm_apply_eq.mpr
    rw [unfoldB_apply_castPos, ite_eq_right (by simp [hw k])]
    simp [k]
  have hrev : (unfoldB n w).symm (Fin.rev ⟨a.val, by omega⟩) = Fin.rev ⟨k.val, by omega⟩ := by
    apply (unfoldB n w).symm_apply_eq.mpr
    rw [unfoldB_apply_rev, unfoldB_apply_castPos, ite_eq_right (by simp [hw k])]
    simp [k]
  have hlt := lt_trans hbad.1 hbad.2
  rw [hrev, hpos, Fin.lt_def, Fin.val_rev] at hlt
  have hklt := k.isLt
  dsimp only at hlt
  omega

end MainTheoremB

end Papers.arxiv_2303_03618
