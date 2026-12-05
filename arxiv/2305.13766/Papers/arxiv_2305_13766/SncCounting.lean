module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Élisabeth Remy, Paul Ruet, "From
   multivalued to Boolean functions: preservation of soft nested canalization",
   arXiv:2305.13766, https://arxiv.org/abs/2305.13766, DOI:
   https://doi.org/10.1016/j.tcs.2023.114277. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13766.CanalizingBoolean
public import Papers.arxiv_2305_13766.CanalizingMultivalued
public import Papers.arxiv_2305_13766.CanalizingSegments
public import PaperLib.Combinatorics.BooleanFunction.VanHam
public import Papers.arxiv_2305_13766.Canalization

import Mathlib.Tactic

/-!
# Counting Upper Bounds for Softly Nested Canalizing Functions (`arXiv:2305.13766`)

Formalizes Sections 6 and 7 of Remy–Ruet
(`arXiv:2305.13766`), implementing the paper's combinatorial upper-bound algorithm `upSNC`,
`upPropSNCByArity`, and `upPropSNCByNbVars`, and proving that `upSNC (List.ofFn k)` bounds the
cardinality of softly nested canalizing functions `((i : Fin n) → Fin (k i)) → Fin 3` for
`0 < n` and `2 ≤ k i ≤ 3`.

## Main declarations

- `sumsList`, `removeZeroRows`, `listProduct`, `transposeMat`, `upSNCSet`, `rowCount`, `upSNC`,
  `upPropSNCByArity`, `upPropSNCByNbVars`: exact formalization of the Section 7 Python
  enumeration algorithm.
- `mem_upSNCSet_iff`: exact characterization of matrices in `upSNCSet`.
- `SncPlan`, `card_sncPlan`, `evalSncPlan`, `card_snc_le_upSNC`: proof of the Section 6 upper bound
  showing that the cardinality of SNC functions on `((i : Fin n) → Fin (k i)) → Fin 3` (`0 < n`,
  `2 ≤ k i ≤ 3`) is at most `upSNC (List.ofFn k)`.

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{python}` (lines 1349–1411): `sumsList`, `removeZeroRows`, `listProduct`,
  `transposeMat`, `upSNCSet`, `upSNC`, `upPropSNCByArity`, `upPropSNCByNbVars`.
- `\label{comment}` (lines 1332–1345): `SncPlan`, `evalSncPlan`, `card_snc_le_upSNC`.

## Formalization Notes

None in this module (Section 4.3 numerical comparisons and dataset discrepancies in Table `tab:prop`
are formalized in `Enrichment.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2305_13766

open MultivaluedFunction PaperLib.MultivaluedFunction

/-! ### Section 7 Algorithm: `sumsList`, `upSNCSet`, `upSNC`, and Proportions -/

section PythonDefinitions

/-- Ordered partitions `sums(length, totalsum)` of `totalsum` into `length` nonnegative parts
(returning `[]` when `length = 0`). -/
def sumsList : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | 1, totalsum => [[totalsum]]
  | len + 2, totalsum =>
    (List.range (totalsum + 1)).flatMap fun v ↦
      (sumsList (len + 1) (totalsum - v)).map fun p ↦ v :: p

/-- Definitional unfolding of `sumsList` at `length = 1`. -/
lemma sumsList_one (t : ℕ) : sumsList 1 t = [[t]] := rfl

/-- Definitional unfolding of `sumsList` at `length + 2`. -/
lemma sumsList_succ_succ (len t : ℕ) :
    sumsList (len + 2) t =
      (List.range (t + 1)).flatMap fun v ↦ (sumsList (len + 1) (t - v)).map fun p ↦ v :: p := rfl

/-- Membership characterization of `sumsList len t` for `1 ≤ len`. -/
lemma mem_sumsList_iff :
    ∀ (len t : ℕ), 1 ≤ len → ∀ (xs : List ℕ), xs ∈ sumsList len t ↔ xs.length = len ∧ xs.sum = t
  | 0, _, h, _ => by omega
  | 1, t, _, xs => by
    simp only [sumsList_one, List.mem_singleton]
    refine ⟨fun h ↦ by subst h; simp, fun ⟨hl, hs⟩ ↦ ?_⟩
    cases xs with
    | nil => simp at hl
    | cons a l =>
      cases l with
      | nil => simp at hs; simp [hs]
      | cons _ _ => simp at hl
  | len + 2, t, _, xs => by
    rw [sumsList_succ_succ, List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hxs⟩
      rw [List.mem_range] at hv
      rcases List.mem_map.mp hxs with ⟨p, hp, rfl⟩
      obtain ⟨hpl, hps⟩ := (mem_sumsList_iff (len + 1) (t - v) (by omega) p).mp hp
      exact ⟨by simp [hpl], by simp [hps]; omega⟩
    · rintro ⟨hxl, hxs⟩
      cases xs with
      | nil => simp at hxl
      | cons v p =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hxl
        simp only [List.sum_cons] at hxs
        refine ⟨v, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨p, ?_, rfl⟩⟩
        exact (mem_sumsList_iff (len + 1) (t - v) (by omega) p).mpr ⟨hxl, by omega⟩

/-- Removes all length-`n` zero rows from a matrix stored as a list of rows. -/
def removeZeroRows (n : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  rows.filter fun row ↦ decide (row ≠ List.replicate n 0)

/-- Definitional unfolding of `MultivaluedFunction.removeZeroRows`. -/
lemma removeZeroRows_def (n : ℕ) (rows : List (List ℕ)) :
    removeZeroRows n rows = rows.filter fun row ↦ decide (row ≠ List.replicate n 0) := rfl

/-- Membership characterization for `MultivaluedFunction.removeZeroRows`. -/
@[simp, grind =]
lemma mem_removeZeroRows_iff {n : ℕ} {rows : List (List ℕ)} {row : List ℕ} :
    row ∈ removeZeroRows n rows ↔ row ∈ rows ∧ row ≠ List.replicate n 0 := by
  simp [removeZeroRows]

/-- Cartesian product of a list of lists, matching Python `itertools.product(*l)`. -/
def listProduct {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x ↦ (listProduct xss).map fun rest ↦ x :: rest

/-- Definitional unfolding of `listProduct` on `[]`. -/
lemma listProduct_nil {α : Type*} : (listProduct ([] : List (List α))) = [[]] := rfl

/-- Definitional unfolding of `listProduct` on `xs :: xss`. -/
lemma listProduct_cons {α : Type*} (xs : List α) (xss : List (List α)) :
    listProduct (xs :: xss) = xs.flatMap fun x ↦ (listProduct xss).map fun rest ↦ x :: rest := rfl

/-- Membership characterization of `listProduct`. -/
lemma mem_listProduct_iff {α : Type*} :
    ∀ (xss : List (List α)) (ys : List α),
      ys ∈ listProduct xss ↔ List.Forall₂ (· ∈ ·) ys xss
  | [], ys => by
    simp only [listProduct_nil, List.mem_singleton, List.forall₂_nil_right_iff]
  | xs :: xss, ys => by
    rw [listProduct_cons, List.mem_flatMap, List.forall₂_cons_right_iff]
    constructor
    · rintro ⟨x, hx, hys⟩
      rcases List.mem_map.mp hys with ⟨rest, hr, rfl⟩
      exact ⟨x, rest, hx, (mem_listProduct_iff xss rest).mp hr, rfl⟩
    · rintro ⟨x, rest, hx, hr, rfl⟩
      exact ⟨x, hx, List.mem_map.mpr ⟨rest, (mem_listProduct_iff xss rest).mpr hr, rfl⟩⟩

/-- Matrix transpose turning a list of column vectors of length `rows` into `rows` row vectors. -/
def transposeMat (rows : ℕ) (cols : List (List ℕ)) : List (List ℕ) :=
  List.ofFn fun r : Fin rows ↦ cols.map fun col ↦ col[r.1]?.getD 0

/-- Definitional unfolding of `MultivaluedFunction.transposeMat`. -/
lemma transposeMat_def (rows : ℕ) (cols : List (List ℕ)) :
    transposeMat rows cols = List.ofFn fun r : Fin rows ↦ cols.map fun col ↦ col[r.1]?.getD 0 :=
  rfl

/-- Length of `transposeMat rows cols` equals `rows`. -/
@[simp, grind =]
lemma length_transposeMat (rows : ℕ) (cols : List (List ℕ)) :
    (transposeMat rows cols).length = rows := by
  simp [transposeMat]

/-- Finite set of reduced SNC peeling matrices `s` produced by Section 7 `upSNC`. -/
def upSNCSet (arities : List ℕ) : Finset (List (List ℕ)) :=
  let totalsums := arities.map (· - 1)
  let len := totalsums.sum
  let l := totalsums.map (sumsList len)
  ((listProduct l).map fun pr ↦ removeZeroRows arities.length (transposeMat len pr)).toFinset

/-- Definitional unfolding of `MultivaluedFunction.upSNCSet`. -/
lemma upSNCSet_def (arities : List ℕ) :
    upSNCSet arities =
      let totalsums := arities.map (· - 1)
      let len := totalsums.sum
      let l := totalsums.map (sumsList len)
      ((listProduct l).map fun pr ↦
        removeZeroRows arities.length (transposeMat len pr)).toFinset := rfl

/-- Total occurrences of entry `v` across all rows of a matrix `x`. -/
def rowCount (v : ℕ) (x : List (List ℕ)) : ℕ :=
  (x.map (·.count v)).sum

/-- Definitional unfolding of `MultivaluedFunction.rowCount`. -/
lemma rowCount_def (v : ℕ) (x : List (List ℕ)) :
    rowCount v x = (x.map (·.count v)).sum := rfl

@[simp, grind =]
lemma rowCount_nil (v : ℕ) : rowCount v [] = 0 := rfl

@[simp, grind =]
lemma rowCount_cons (v : ℕ) (r : List ℕ) (rs : List (List ℕ)) :
    rowCount v (r :: rs) = r.count v + rowCount v rs := rfl

/-- Upper bound `upSNC(arities)` on the number of ternary SNC functions of mixed arity
`arities`. -/
def upSNC (arities : List ℕ) : ℕ :=
  ∑ x ∈ upSNCSet arities, 2 ^ rowCount 1 x * 3 ^ rowCount 2 x * (9 * 2 ^ (x.length - 1))

/-- Definitional unfolding of `MultivaluedFunction.upSNC`. -/
lemma upSNC_def (arities : List ℕ) :
    upSNC arities =
      ∑ x ∈ upSNCSet arities, 2 ^ rowCount 1 x * 3 ^ rowCount 2 x * (9 * 2 ^ (x.length - 1)) :=
  rfl

/-- Upper bound `uppropSNCbyarity(arities)` on the proportion of ternary SNC functions for a fixed
arity tuple `arities`. -/
def upPropSNCByArity (arities : List ℕ) : ℚ :=
  (upSNC arities : ℚ) / (3 ^ arities.prod : ℕ)

/-- Definitional unfolding of `MultivaluedFunction.upPropSNCByArity`. -/
lemma upPropSNCByArity_def (arities : List ℕ) :
    upPropSNCByArity arities = (upSNC arities : ℚ) / (3 ^ arities.prod : ℕ) := rfl

/-- Upper bound `uppropSNCbynbvars(n)` on the proportion of ternary SNC functions across all
arities `i ∈ {2, 3}^n` with `n` variables. -/
def upPropSNCByNbVars (n : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (n + 1),
    (upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i : ℕ) : ℚ) /
  (∑ i ∈ Finset.range (n + 1),
    (3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i : ℕ) : ℚ)

/-- Definitional unfolding of `MultivaluedFunction.upPropSNCByNbVars`. -/
lemma upPropSNCByNbVars_def (n : ℕ) :
    upPropSNCByNbVars n =
      (∑ i ∈ Finset.range (n + 1),
        (upSNC (List.replicate (n - i) 2 ++ List.replicate i 3) * n.choose i : ℕ) : ℚ) /
      (∑ i ∈ Finset.range (n + 1),
        (3 ^ (2 ^ i * 3 ^ (n - i)) * n.choose i : ℕ) : ℚ) := rfl

end PythonDefinitions

/-! ### Characterization of `upSNCSet` -/

section UpSNCSetCharacterization

private lemma sum_map_getD_transposeMat {rows : ℕ} (cols : List (List ℕ))
    (hlen : ∀ col ∈ cols, col.length = rows) (c : Fin cols.length) :
    ((transposeMat rows cols).map fun row ↦ row[c.1]?.getD 0).sum = (cols[c.1]'c.2).sum := by
  simp only [transposeMat, List.map_ofFn, Function.comp_def]
  have hfn : (fun r : Fin rows ↦ (cols.map fun col ↦ col[r.1]?.getD 0)[c.1]?.getD 0) =
      fun r : Fin rows ↦
        (cols[c.1]'c.2)[r.1]'(by rw [hlen _ (List.getElem_mem c.2)]; exact r.2) := by
    ext r
    rw [List.getElem?_eq_getElem (by simp), List.getElem_map, Option.getD_some,
      List.getElem?_eq_getElem (by rw [hlen _ (List.getElem_mem c.2)]; exact r.2),
      Option.getD_some]
  rw [List.sum_ofFn, hfn]
  have hc_len : (cols[c.1]'c.2).length = rows := hlen _ (List.getElem_mem c.2)
  conv_rhs => rw [← List.ofFn_getElem (xs := cols[c.1]'c.2)]
  rw [List.sum_ofFn]
  exact (Fin.sum_congr' (fun i ↦ (cols[c.1]'c.2)[i.1]) hc_len).symm

private lemma sum_map_getD_removeZeroRows (n : ℕ) (rows : List (List ℕ))
    (hlen : ∀ row ∈ rows, row.length = n) (c : Fin n) :
    ((removeZeroRows n rows).map fun row ↦ row[c.1]?.getD 0).sum =
      (rows.map fun row ↦ row[c.1]?.getD 0).sum := by
  induction rows with
  | nil => simp [removeZeroRows]
  | cons r rs ih =>
    have hrs : ∀ row ∈ rs, row.length = n := fun row h ↦ hlen row (by simp [h])
    by_cases hz : r = List.replicate n 0
    · have h0 : r[c.1]?.getD 0 = 0 := by
        rw [hz, List.getElem?_eq_getElem (by simp), List.getElem_replicate, Option.getD_some]
      have hfil : removeZeroRows n (r :: rs) = removeZeroRows n rs := by
        simp [removeZeroRows, hz]
      rw [hfil, List.map_cons, List.sum_cons, h0, Nat.zero_add, ih hrs]
    · have hfil : removeZeroRows n (r :: rs) = r :: removeZeroRows n rs := by
        simp [removeZeroRows, hz]
      rw [hfil, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih hrs]

private lemma sum_row_eq_sum_cols {n : ℕ} (row : List ℕ) (hrow : row.length = n) :
    row.sum = ∑ c : Fin n, row[c.1]?.getD 0 := by
  conv_lhs => rw [← List.ofFn_getElem (xs := row)]
  rw [List.sum_ofFn]
  subst hrow
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [List.getElem?_eq_getElem c.2, Option.getD_some]

private lemma exists_pos_of_ne_replicate_zero {n : ℕ} {row : List ℕ} (hlen : row.length = n)
    (hne : row ≠ List.replicate n 0) : ∃ c : Fin n, 0 < row[c.1]?.getD 0 := by
  by_contra hall
  push Not at hall
  apply hne
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ ?_
  have hi : i < n := hlen ▸ h1
  have hle := hall ⟨i, hi⟩
  rw [List.getElem?_eq_getElem h1, Option.getD_some] at hle
  simp only [List.getElem_replicate]
  omega

/-- Exact characterization of matrices in `upSNCSet arities` when total peeling length is at least
`1`: they are lists of nonzero length-`n` rows whose `c`-th column sums to `arities[c] - 1`. -/
theorem mem_upSNCSet_iff (arities : List ℕ) (hK : 1 ≤ (arities.map (· - 1)).sum)
    (M : List (List ℕ)) :
    M ∈ upSNCSet arities ↔
      (∀ row ∈ M, row.length = arities.length ∧ row ≠ List.replicate arities.length 0) ∧
      (∀ c : Fin arities.length,
        (M.map fun row ↦ row[c.1]?.getD 0).sum = arities[c.1] - 1) := by
  let totalsums := arities.map (· - 1)
  let len := totalsums.sum
  let l := totalsums.map (sumsList len)
  constructor
  · intro hM
    simp only [upSNCSet, List.mem_toFinset, List.mem_map] at hM
    rcases hM with ⟨pr, hpr, rfl⟩
    have hfor : List.Forall₂ (· ∈ ·) pr l := (mem_listProduct_iff l pr).mp hpr
    have hpr_len : pr.length = arities.length := by simpa [l, totalsums] using hfor.length_eq
    have hcol_spec : ∀ c : Fin pr.length,
        (pr[c.1]'c.2).length = len ∧
        (pr[c.1]'c.2).sum = arities[c.1]'(hpr_len ▸ c.2) - 1 := by
      intro c
      have hc := (List.forall₂_iff_get.mp hfor).2 c.1 c.2 (hfor.length_eq ▸ c.2)
      simp only [List.get_eq_getElem, l, totalsums, List.getElem_map] at hc
      exact (mem_sumsList_iff len _ hK _).mp hc
    have hrow_len : ∀ row ∈ transposeMat len pr, row.length = arities.length := fun row hrow ↦ by
      simp only [transposeMat, List.mem_ofFn] at hrow
      rcases hrow with ⟨r, rfl⟩
      simp [hpr_len]
    refine ⟨fun row hrow ↦ ?_, fun c ↦ ?_⟩
    · rw [mem_removeZeroRows_iff] at hrow
      exact ⟨hrow_len row hrow.1, hrow.2⟩
    · rw [sum_map_getD_removeZeroRows arities.length (transposeMat len pr) hrow_len c]
      let c' : Fin pr.length := ⟨c.1, hpr_len.symm ▸ c.2⟩
      have h1 := sum_map_getD_transposeMat pr (fun col hcol ↦ by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcol
        exact (hcol_spec ⟨idx, hidx⟩).1) c'
      have h2 := (hcol_spec c').2
      exact h1.trans h2
  · rintro ⟨hrows, hcols⟩
    have hlen_le : M.length ≤ len := by
      have h1 : ∀ row ∈ M, 1 ≤ row.sum := fun row hrow ↦ by
        obtain ⟨rl, rnz⟩ := hrows row hrow
        obtain ⟨c, hc⟩ := exists_pos_of_ne_replicate_zero rl rnz
        rw [sum_row_eq_sum_cols row rl]
        calc 1 ≤ row[c.1]?.getD 0 := hc
          _ ≤ ∑ c' : Fin arities.length, row[c'.1]?.getD 0 :=
            Finset.single_le_sum (f := fun c' : Fin arities.length ↦ row[c'.1]?.getD 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
      have hsum1 : M.length ≤ (M.map List.sum).sum := by
        have hlen_eq : M.length = (M.map fun _ ↦ 1).sum := by simp
        rw [hlen_eq]
        clear hlen_eq hcols
        induction M with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h1 r (by simp))
            (ih (fun row hw ↦ hrows row (by simp [hw])) (fun row hw ↦ h1 row (by simp [hw])))
      have hsum2 : (M.map List.sum).sum = len := by
        have hrow_sums : M.map List.sum =
            M.map fun row ↦ ∑ c : Fin arities.length, row[c.1]?.getD 0 :=
          List.map_congr_left fun row hrow ↦ sum_row_eq_sum_cols row (hrows row hrow).1
        rw [hrow_sums]
        have hswap : ∀ (N : List (List ℕ)),
            (N.map fun row ↦ ∑ c : Fin arities.length, row[c.1]?.getD 0).sum =
              ∑ c : Fin arities.length, (N.map fun row ↦ row[c.1]?.getD 0).sum := by
          intro N
          induction N with
          | nil => simp
          | cons r rs ih =>
            simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
        rw [hswap M]
        simp only [len, totalsums]
        conv_rhs => rw [← List.ofFn_getElem (xs := arities)]
        simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn]
        exact Finset.sum_congr rfl fun c _ ↦ hcols c
      omega
    let padded : List (List ℕ) :=
      M ++ List.replicate (len - M.length) (List.replicate arities.length 0)
    have hpad_len : padded.length = len := by simp [padded]; omega
    let pr : List (List ℕ) := List.ofFn fun c : Fin arities.length ↦
      padded.map fun row ↦ row[c.1]?.getD 0
    have hpr_mem : pr ∈ listProduct l := by
      rw [mem_listProduct_iff, List.forall₂_iff_get]
      refine ⟨by simp [pr, l, totalsums], fun c h1 h2 ↦ ?_⟩
      have hc_lt : c < arities.length := by simpa [l, totalsums] using h2
      simp only [List.get_eq_getElem, pr, l, totalsums, List.getElem_ofFn, List.getElem_map]
      rw [mem_sumsList_iff len _ hK]
      refine ⟨by simp [padded]; omega, ?_⟩
      simp only [padded, List.map_append, List.sum_append]
      have hrep0 : (List.map (fun row : List ℕ ↦ row[c]?.getD 0)
          (List.replicate (len - M.length) (List.replicate arities.length 0))).sum = 0 := by
        simp only [List.map_replicate]
        rw [show (List.replicate arities.length 0)[c]?.getD 0 = 0 by
          rw [List.getElem?_eq_getElem (by simp only [List.length_replicate]; exact hc_lt)]; simp]
        simp
      rw [hrep0, Nat.add_zero]
      exact hcols ⟨c, hc_lt⟩
    have hpad_row_len : ∀ row ∈ padded, row.length = arities.length := by
      intro row hrow
      rcases List.mem_append.mp hrow with hM | hrep
      · exact (hrows row hM).1
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep
        simp
    have htrans_eq : transposeMat len pr = padded := by
      refine List.ext_getElem (by simp [hpad_len]) fun r hr1 hr2 ↦ ?_
      have hpr_row_len :
          (List.map (fun col : List ℕ ↦ col[r]?.getD 0) pr).length = arities.length := by
        simp [pr]
      have hpad_r_len : padded[r].length = arities.length :=
        hpad_row_len padded[r] (List.getElem_mem hr2)
      simp only [transposeMat, List.getElem_ofFn]
      refine List.ext_getElem (hpr_row_len.trans hpad_r_len.symm) fun c hc1 hc2 ↦ ?_
      have hc_lt : c < arities.length := hpr_row_len ▸ hc1
      have hr_lt : r < padded.length := hpad_len ▸ (length_transposeMat len pr ▸ hr1)
      simp only [List.getElem_map, pr, List.getElem_ofFn]
      rw [List.getElem?_eq_getElem (by simp only [List.length_map]; exact hr_lt),
        List.getElem_map, Option.getD_some,
        List.getElem?_eq_getElem (by rw [hpad_r_len]; exact hc_lt), Option.getD_some]
    have hrem : removeZeroRows arities.length padded = M := by
      rw [removeZeroRows, List.filter_append]
      have hM_keep : List.filter (fun row ↦ decide (row ≠ List.replicate arities.length 0)) M = M :=
        List.filter_eq_self.mpr fun row hrow ↦ decide_eq_true (hrows row hrow).2
      have hrep_drop : List.filter (fun row ↦ decide (row ≠ List.replicate arities.length 0))
          (List.replicate (len - M.length) (List.replicate arities.length 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro row hrow
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrow
        simp
      rw [hM_keep, hrep_drop, List.append_nil]
    simp only [upSNCSet, List.mem_toFinset, List.mem_map]
    refine ⟨pr, hpr_mem, ?_⟩
    rw [htrans_eq, hrem]

end UpSNCSetCharacterization

/-! ### Section 6 Upper Bound: `Fintype.card {f // IsSoftlyNestedCanalizingFun f} ≤ upSNC` -/

section SncUpperBound

/-- Number of peeling-direction choices for a matrix entry `x ∈ {0, 1, 2}`: `1` for `0` (unused),
`2` for `1` (`min` or `max`), and `3` for `2` (`{lo, lo+1}`, `{lo, hi}`, or `{hi-1, hi}`). -/
def cellCard (x : ℕ) : ℕ :=
  if x = 1 then 2 else if x = 2 then 3 else 1

/-- Definitional unfolding of `cellCard`. -/
lemma cellCard_def (x : ℕ) : cellCard x = if x = 1 then 2 else if x = 2 then 3 else 1 := rfl

@[simp, grind =] lemma cellCard_zero : cellCard 0 = 1 := rfl
@[simp, grind =] lemma cellCard_one : cellCard 1 = 2 := rfl
@[simp, grind =] lemma cellCard_two : cellCard 2 = 3 := rfl

/-- Canonical Sigma type enumerating all grouped peeling plans counted by `upSNC (List.ofFn k)`. -/
abbrev SncPlan {n : ℕ} (k : Fin n → ℕ) : Type :=
  (M : upSNCSet (List.ofFn k)) × Fin 3 × (Fin (M.1.length - 1) → Fin 2) × Fin 3 ×
    ((r : Fin M.1.length) → (c : Fin n) → Fin (cellCard (M.1[r.1][c.1]?.getD 0)))

private lemma prod_cellCard_fin :
    ∀ (row : List ℕ), (∀ e ∈ row, e ≤ 2) →
      (∏ c : Fin row.length, cellCard row[c.1]) = 2 ^ row.count 1 * 3 ^ row.count 2
  | [], _ => by simp
  | e :: rs, hle => by
    have he : e ≤ 2 := hle e (by simp)
    have ih := prod_cellCard_fin rs fun x hx ↦ hle x (by simp [hx])
    let g : Fin (rs.length + 1) → ℕ := fun c ↦ cellCard (e :: rs)[c.1]
    change (∏ c : Fin (rs.length + 1), g c) = _
    rw [Fin.prod_univ_succ]
    simp only [g, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih]
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · simp
    · simp [pow_add]; ring
    · simp [pow_add]; ring

private lemma prod_cellCard_row {n : ℕ} (row : List ℕ) (hlen : row.length = n)
    (hle : ∀ e ∈ row, e ≤ 2) :
    (∏ c : Fin n, cellCard (row[c.1]?.getD 0)) = 2 ^ row.count 1 * 3 ^ row.count 2 := by
  subst hlen
  have heq : (∏ c : Fin row.length, cellCard (row[c.1]?.getD 0)) =
      ∏ c : Fin row.length, cellCard row[c.1] :=
    Finset.prod_congr rfl fun c _ ↦ by rw [List.getElem?_eq_getElem c.2, Option.getD_some]
  rw [heq, prod_cellCard_fin row hle]

private lemma prod_cellCard_mat {n : ℕ} :
    ∀ (M : List (List ℕ)), (∀ row ∈ M, row.length = n ∧ ∀ e ∈ row, e ≤ 2) →
      (∏ r : Fin M.length, ∏ c : Fin n, cellCard (M[r.1][c.1]?.getD 0)) =
        2 ^ rowCount 1 M * 3 ^ rowCount 2 M
  | [], _ => by simp
  | row :: rs, h => by
    have hr := h row (by simp)
    have ih := prod_cellCard_mat rs fun r' hr' ↦ h r' (by simp [hr'])
    let g : Fin (rs.length + 1) → ℕ :=
      fun r ↦ ∏ c : Fin n, cellCard ((row :: rs)[r.1][c.1]?.getD 0)
    change (∏ r : Fin (rs.length + 1), g r) = _
    rw [Fin.prod_univ_succ]
    simp only [g, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih, prod_cellCard_row row hr.1 hr.2, rowCount_cons, rowCount_cons, pow_add, pow_add]
    ring

private lemma ofFn_sum_pos {n : ℕ} (hn : 0 < n) {k : Fin n → ℕ} (hk : ∀ i, 2 ≤ k i) :
    1 ≤ ((List.ofFn k).map (· - 1)).sum := by
  let i0 : Fin n := ⟨0, hn⟩
  have hmem : k i0 - 1 ∈ (List.ofFn k).map (· - 1) :=
    List.mem_map.mpr ⟨k i0, List.mem_ofFn.mpr ⟨i0, rfl⟩, rfl⟩
  have h1 : 1 ≤ k i0 - 1 := by have := hk i0; omega
  exact h1.trans (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem)

/-- Exact cardinality of `SncPlan k`: equals `upSNC (List.ofFn k)` for `0 < n` and arities
`2 ≤ k i ≤ 3`. -/
theorem card_sncPlan {n : ℕ} (hn : 0 < n) {k : Fin n → ℕ} (hk : ∀ i, 2 ≤ k i ∧ k i ≤ 3) :
    Fintype.card (SncPlan k) = upSNC (List.ofFn k) := by
  have hK : 1 ≤ ((List.ofFn k).map (· - 1)).sum := ofFn_sum_pos hn fun i ↦ (hk i).1
  rw [Fintype.card_sigma, upSNC_def, ← Finset.sum_coe_sort (upSNCSet (List.ofFn k))]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ]
  have hM := (mem_upSNCSet_iff (List.ofFn k) hK M.1).mp M.2
  have hrows : ∀ row ∈ M.1, row.length = n ∧ ∀ e ∈ row, e ≤ 2 := fun row hrow ↦ by
    have hlen : row.length = n := by simpa using (hM.1 row hrow).1
    refine ⟨hlen, fun e he ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    let c : Fin (List.ofFn k).length := ⟨idx, by simpa only [List.length_ofFn, ← hlen] using hidx⟩
    have hcol := hM.2 c
    have hle_sum : row[idx] ≤ (M.1.map fun r ↦ r[c.1]?.getD 0).sum := by
      have hmem : row[idx] ∈ M.1.map fun r ↦ r[c.1]?.getD 0 :=
        List.mem_map.mpr ⟨row, hrow, by
          change row[idx]?.getD 0 = row[idx]
          rw [List.getElem?_eq_getElem hidx, Option.getD_some]⟩
      exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem
    have hkc : (List.ofFn k)[c.1] - 1 ≤ 2 := by
      simp only [List.getElem_ofFn]
      have hc_lt : c.1 < n := by simpa only [List.length_ofFn] using c.2
      have hk2 := (hk ⟨c.1, hc_lt⟩).2
      omega
    omega
  rw [prod_cellCard_mat M.1 hrows]
  ring

private def nextNeq (v : Fin 3) (d : Fin 2) : Fin 3 :=
  ⟨(v.1 + 1 + d.1) % 3, Nat.mod_lt _ (by decide)⟩

private lemma nextNeq_ne (v : Fin 3) (d : Fin 2) : nextNeq v d ≠ v := by
  fin_cases v <;> fin_cases d <;> decide

private def diffCode (u v : Fin 3) : Fin 2 :=
  if (v.1 + 3 - u.1) % 3 = 1 then 0 else 1

private lemma nextNeq_diffCode {u v : Fin 3} (h : u ≠ v) : nextNeq u (diffCode u v) = v := by
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl h | decide

private def updateInterval (lo hi e ch : ℕ) : ℕ × ℕ :=
  if e = 1 then if ch = 0 then (lo + 1, hi) else (lo, hi - 1)
  else if e = 2 then
    if ch = 0 then (lo + 2, hi) else if ch = 1 then (lo + 1, hi - 1) else (lo, hi - 2)
  else (lo, hi)

private def hitsCell (x lo hi e ch : ℕ) : Bool :=
  if e = 1 then if ch = 0 then decide (x = lo) else decide (x = hi)
  else if e = 2 then
    if ch = 0 then decide (x = lo ∨ x = lo + 1)
    else if ch = 1 then decide (x = lo ∨ x = hi)
    else decide (x = hi - 1 ∨ x = hi)
  else false

private def evalSncPlanLoop {n : ℕ} {k : Fin n → ℕ} (M : List (List ℕ))
    (diffs : Fin (M.length - 1) → Fin 2) (vLast : Fin 3)
    (ch : (r : Fin M.length) → (c : Fin n) → Fin (cellCard (M[r.1][c.1]?.getD 0)))
    (r : ℕ) (vcur : Fin 3) (lo hi : Fin n → ℕ) (x : (i : Fin n) → Fin (k i)) : Fin 3 :=
  if hr : r < M.length then
    if ∃ c : Fin n, hitsCell (x c).1 (lo c) (hi c) (M[r][c.1]?.getD 0) (ch ⟨r, hr⟩ c).1 then
      vcur
    else
      let lo' := fun c ↦ (updateInterval (lo c) (hi c) (M[r][c.1]?.getD 0) (ch ⟨r, hr⟩ c).1).1
      let hi' := fun c ↦ (updateInterval (lo c) (hi c) (M[r][c.1]?.getD 0) (ch ⟨r, hr⟩ c).1).2
      let vnext := if hr1 : r < M.length - 1 then nextNeq vcur (diffs ⟨r, hr1⟩) else vcur
      evalSncPlanLoop M diffs vLast ch (r + 1) vnext lo' hi' x
  else vLast
termination_by M.length - r

private def evalSncPlan {n : ℕ} {k : Fin n → ℕ} (p : SncPlan k)
    (x : (i : Fin n) → Fin (k i)) : Fin 3 :=
  evalSncPlanLoop p.1.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 0 p.2.1 (fun _ ↦ 0) (fun i ↦ k i - 1) x

private def nextDiff (K : ℕ) (b : Fin K → Fin 3) (s : ℕ) (hs : s < K) : ℕ :=
  if h1 : s + 1 < K then
    if b ⟨s + 1, h1⟩ = b ⟨s, hs⟩ then nextDiff K b (s + 1) h1 else s + 1
  else K
termination_by K - s

private lemma nextDiff_bounds (K : ℕ) (b : Fin K → Fin 3) :
    ∀ (s : ℕ) (hs : s < K), s < nextDiff K b s hs ∧ nextDiff K b s hs ≤ K := by
  intro s hs
  fun_induction nextDiff K b s hs with
  | case1 s hs h1 heq ih => exact ⟨by omega, ih.2⟩
  | case2 s hs h1 hne => exact ⟨by omega, by omega⟩
  | case3 s hs h1 => exact ⟨hs, le_rfl⟩

private lemma nextDiff_const (K : ℕ) (b : Fin K → Fin 3) :
    ∀ (s : ℕ) (hs : s < K) (j : ℕ) (hj : j < K),
      s ≤ j → j < nextDiff K b s hs → b ⟨j, hj⟩ = b ⟨s, hs⟩ := by
  intro s hs
  fun_induction nextDiff K b s hs with
  | case1 s hs h1 heq ih =>
    intro j hj hle hlt
    by_cases hjs : j = s
    · subst hjs; rfl
    · exact (ih j hj (by omega) hlt).trans heq
  | case2 s hs h1 hne =>
    intro j hj hle hlt
    have hjs : j = s := by omega
    subst hjs; rfl
  | case3 s hs h1 =>
    intro j hj hle hlt
    have hjs : j = s := by omega
    subst hjs; rfl

private lemma nextDiff_ne (K : ℕ) (b : Fin K → Fin 3) :
    ∀ (s : ℕ) (hs : s < K) (he : nextDiff K b s hs < K),
      b ⟨nextDiff K b s hs, he⟩ ≠ b ⟨s, hs⟩ := by
  intro s hs
  fun_induction nextDiff K b s hs with
  | case1 s hs h1 heq ih =>
    intro he hcontra
    exact ih he (hcontra.trans heq.symm)
  | case2 s hs h1 hne =>
    intro _; exact hne
  | case3 s hs h1 =>
    intro he; omega

private def buildRuns (K : ℕ) (b : Fin K → Fin 3) (s : ℕ) : List (ℕ × ℕ) :=
  if hs : s < K then
    let e := nextDiff K b s hs
    (s, e) :: buildRuns K b e
  else []
termination_by K - s
decreasing_by exact Nat.sub_lt_sub_left hs (nextDiff_bounds K b s hs).1

private lemma buildRuns_ne_nil {K : ℕ} (b : Fin K → Fin 3) (s : ℕ) (hs : s < K) :
    buildRuns K b s ≠ [] := by
  rw [buildRuns]; simp [hs]

private lemma buildRuns_spec_aux (K : ℕ) (b : Fin K → Fin 3) :
    ∀ (m s₀ : ℕ), K - s₀ = m →
      ∀ (L : List (ℕ × ℕ)), L = buildRuns K b s₀ →
        (∀ (r : Fin L.length),
          let se := L[r.1]
          s₀ ≤ se.1 ∧ se.1 < se.2 ∧ se.2 ≤ K ∧
          (∀ hs1 : se.1 < K,
            (∀ j (hj : j < K), se.1 ≤ j → j < se.2 → b ⟨j, hj⟩ = b ⟨se.1, hs1⟩) ∧
            (∀ he : se.2 < K, b ⟨se.2, he⟩ ≠ b ⟨se.1, hs1⟩))) ∧
        (∀ (hne : L ≠ []) (_hs₀ : s₀ < K),
          (L[0]'(List.length_pos_of_ne_nil hne)).1 = s₀ ∧
          (L[L.length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)).2 = K) ∧
        (∀ (r : ℕ) (hr : r + 1 < L.length), (L[r + 1]).1 = (L[r]).2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s₀ hm L hL
    by_cases hs : s₀ < K
    · set e := nextDiff K b s₀ hs
      have heb := nextDiff_bounds K b s₀ hs
      have hbr : L = (s₀, e) :: buildRuns K b e := by
        rw [hL, buildRuns]; simp [hs, e]
      subst hbr
      obtain ⟨ih_each, ih_end, ih_adj⟩ := ih (K - e) (by omega) e rfl (buildRuns K b e) rfl
      refine ⟨fun r ↦ ?_, fun _ _ ↦ ?_, fun r hr ↦ ?_⟩
      · refine Fin.cases ?_ (fun r' ↦ ?_) r
        · exact ⟨le_rfl, heb.1, heb.2, fun _ ↦
            ⟨fun j hj h1 h2 ↦ nextDiff_const K b s₀ hs j hj h1 h2,
             fun he ↦ nextDiff_ne K b s₀ hs he⟩⟩
        · obtain ⟨h1, h2, h3, h4⟩ := ih_each r'
          exact ⟨le_trans heb.1.le h1, h2, h3, fun hs1 ↦ h4 hs1⟩
      · refine ⟨rfl, ?_⟩
        by_cases he : e < K
        · have hne := buildRuns_ne_nil b e he
          obtain ⟨hd, tl, hbr'⟩ := List.exists_cons_of_ne_nil hne
          have hlast := (ih_end hne he).2
          simp only [hbr'] at hlast ⊢
          simpa using hlast
        · have heq : e = K := by omega
          have hnil : buildRuns K b e = [] := by rw [buildRuns]; simp [he]
          simp only [hnil]
          simp [heq]
      · cases r with
        | zero =>
          simp only [List.length_cons] at hr
          have hr' : 0 < (buildRuns K b e).length := by omega
          have he : e < K := by
            by_contra hge
            have hnil : buildRuns K b e = [] := by rw [buildRuns]; simp [hge]
            simp [hnil] at hr'
          have hne := buildRuns_ne_nil b e he
          simpa using (ih_end hne he).1
        | succ r' =>
          simp only [List.length_cons] at hr
          exact ih_adj r' (by omega)
    · have hnil : L = [] := by rw [hL, buildRuns]; simp [hs]
      subst hnil
      refine ⟨fun r ↦ Fin.elim0 r, fun hne _ ↦ absurd rfl hne, fun r hr ↦ by simp at hr⟩

private lemma buildRuns_spec (K : ℕ) (b : Fin K → Fin 3) (s₀ : ℕ) :
    (∀ (r : Fin (buildRuns K b s₀).length),
      let se := (buildRuns K b s₀)[r.1]
      s₀ ≤ se.1 ∧ se.1 < se.2 ∧ se.2 ≤ K ∧
      (∀ hs1 : se.1 < K,
        (∀ j (hj : j < K), se.1 ≤ j → j < se.2 → b ⟨j, hj⟩ = b ⟨se.1, hs1⟩) ∧
        (∀ he : se.2 < K, b ⟨se.2, he⟩ ≠ b ⟨se.1, hs1⟩))) ∧
    (∀ hs₀ : s₀ < K,
      ((buildRuns K b s₀)[0]'(List.length_pos_of_ne_nil (buildRuns_ne_nil b s₀ hs₀))).1 = s₀ ∧
      ((buildRuns K b s₀)[(buildRuns K b s₀).length - 1]'(Nat.sub_lt
        (List.length_pos_of_ne_nil (buildRuns_ne_nil b s₀ hs₀)) Nat.zero_lt_one)).2 = K) ∧
    (∀ (r : ℕ) (hr : r + 1 < (buildRuns K b s₀).length),
      ((buildRuns K b s₀)[r + 1]).1 = ((buildRuns K b s₀)[r]).2) :=
  have h := buildRuns_spec_aux K b (K - s₀) s₀ rfl (buildRuns K b s₀) rfl
  ⟨h.1, fun hs₀ ↦ h.2.1 (buildRuns_ne_nil b s₀ hs₀) hs₀, h.2.2⟩

private noncomputable def peelLoHi {n K : ℕ} (k : Fin n → ℕ) (v : Fin K → Fin n)
    (a : Fin K → ℤ) (lo hi : Fin n → ℕ) : ℕ → (Fin n → ℕ) × (Fin n → ℕ)
  | 0 => (lo, hi)
  | t + 1 =>
    let prev := peelLoHi k v a lo hi t
    if ht : t < K then
      let c := v ⟨t, ht⟩
      if a ⟨t, ht⟩ = (prev.1 c : ℤ) then
        (Function.update prev.1 c (prev.1 c + 1), prev.2)
      else
        (prev.1, Function.update prev.2 c (prev.2 c - 1))
    else prev

private def remSet {n K : ℕ} (k : Fin n → ℕ) (v : Fin K → Fin n) (a : Fin K → ℤ)
    (t : ℕ) (c : Fin n) : Finset ℤ :=
  intRange (k c) \ (Finset.univ.filter (fun j : Fin K ↦ j.1 < t ∧ v j = c)).image a

private lemma peelLoHi_inv {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    {f : Domain (fun i ↦ intRange (k i)) → Fin 3}
    {v : Fin (peelLen (fun i ↦ intRange (k i))) → Fin n}
    {a : Fin (peelLen (fun i ↦ intRange (k i))) → ℤ}
    {b : Fin (peelLen (fun i ↦ intRange (k i))) → Fin 3}
    (hp : IsPeelingData (fun i ↦ intRange (k i)) f v a b) :
    ∀ (t : ℕ), t ≤ peelLen (fun i ↦ intRange (k i)) → ∀ c : Fin n,
      let lh := peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t
      lh.1 c ≤ lh.2 c ∧ lh.2 c < k c ∧
      remSet k v a t c = Finset.Icc (lh.1 c : ℤ) (lh.2 c : ℤ)
  | 0, _, c => by
    have hkc := hk c
    dsimp only [peelLoHi]
    refine ⟨Nat.zero_le _, by omega, ?_⟩
    ext z
    simp only [remSet, Nat.not_lt_zero, false_and, Finset.filter_false,
      Finset.image_empty, Finset.sdiff_empty, mem_intRange_iff, Finset.mem_Icc]
    omega
  | t + 1, ht, c => by
    have ht' : t < peelLen (fun i ↦ intRange (k i)) := by omega
    have ih := peelLoHi_inv hk hp t ht'.le
    let r : Fin (peelLen (fun i ↦ intRange (k i))) := ⟨t, ht'⟩
    have hpeel_eq : peeledSet (fun i ↦ intRange (k i)) v a r = remSet k v a t (v r) := by
      ext z; simp only [peeledSet_def, remSet, Finset.mem_sdiff, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    have hrem_erase : ∀ c', remSet k v a (t + 1) c' =
        if v r = c' then (remSet k v a t c').erase (a r) else remSet k v a t c' := by
      intro c'
      by_cases hvc : v r = c'
      · simp only [hvc, ↓reduceIte]; ext z
        simp only [remSet, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        constructor
        · rintro ⟨hz, hnot⟩
          refine ⟨fun hza ↦ hnot r ⟨by dsimp [r]; omega, hvc⟩ hza.symm,
            hz, fun j ⟨hj, hvc'⟩ hja ↦ hnot j ⟨by omega, hvc'⟩ hja⟩
        · rintro ⟨hza, hz, hnot⟩
          refine ⟨hz, fun j ⟨hj, hvc'⟩ hja ↦ ?_⟩
          by_cases hjr : j = r
          · subst hjr; exact hza hja.symm
          · exact hnot j ⟨by have : j.1 ≠ t := fun h ↦ hjr (Fin.ext h); omega, hvc'⟩ hja
      · simp only [hvc, ↓reduceIte]; ext z
        simp only [remSet, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine and_congr_right fun _ ↦ not_congr <| exists_congr fun j ↦ ?_
        constructor
        · rintro ⟨⟨hj, hvc'⟩, hja⟩
          have hjr : j ≠ r := fun heq ↦ hvc (heq ▸ hvc')
          exact ⟨⟨by have : j.1 ≠ t := fun h ↦ hjr (Fin.ext h); omega, hvc'⟩, hja⟩
        · rintro ⟨⟨hj, hvc'⟩, hja⟩; exact ⟨⟨by omega, hvc'⟩, hja⟩
    rw [hrem_erase c]
    dsimp only [peelLoHi]
    simp only [ht', ↓reduceDIte]
    change (let prev := peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t
      let lh := if a r = (prev.1 (v r) : ℤ) then
        (Function.update prev.1 (v r) (prev.1 (v r) + 1), prev.2)
      else (prev.1, Function.update prev.2 (v r) (prev.2 (v r) - 1))
      lh.1 c ≤ lh.2 c ∧ lh.2 c < k c ∧
        (if v r = c then (remSet k v a t c).erase (a r) else remSet k v a t c) =
          Finset.Icc (lh.1 c : ℤ) (lh.2 c : ℤ))
    by_cases hvc : v r = c
    · simp only [hvc, ↓reduceIte]
      obtain ⟨hne, hcard2, hext, _⟩ := hp r
      obtain ⟨hlo_le, hhi_lt, hrem_eq⟩ := ih c
      have hpeel_eq' : peeledSet (fun i ↦ intRange (k i)) v a r = remSet k v a t c :=
        hvc ▸ hpeel_eq
      have hcard_peel : 2 ≤ (Finset.Icc
          ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).1 c : ℤ)
          ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).2 c : ℤ)).card := by
        simpa [hpeel_eq', hrem_eq] using hcard2
      rw [Int.card_Icc] at hcard_peel
      have hlt_lh : (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).1 c <
          (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).2 c := by omega
      have hmin_eq : (peeledSet (fun i ↦ intRange (k i)) v a r).min' hne =
          ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).1 c : ℤ) := by
        refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun z hz ↦ ?_)
        · rw [hpeel_eq', hrem_eq, Finset.mem_Icc]; omega
        · rw [hpeel_eq', hrem_eq, Finset.mem_Icc] at hz; exact hz.1
      have hmax_eq : (peeledSet (fun i ↦ intRange (k i)) v a r).max' hne =
          ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).2 c : ℤ) := by
        refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_) (Finset.le_max' _ _ ?_)
        · rw [hpeel_eq', hrem_eq, Finset.mem_Icc] at hz; exact hz.2
        · rw [hpeel_eq', hrem_eq, Finset.mem_Icc]; omega
      rw [hmin_eq, hmax_eq] at hext
      split_ifs with ha_lo
      · dsimp only
        rw [Function.update_self]
        refine ⟨by omega, hhi_lt, ?_⟩
        rw [hrem_eq, ha_lo]; ext z; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      · have ha_hi : a r = ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).2 c : ℤ) :=
          hext.resolve_left ha_lo
        dsimp only
        rw [Function.update_self]
        refine ⟨by omega, by omega, ?_⟩
        rw [hrem_eq, ha_hi]; ext z; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    · simp only [hvc, ↓reduceIte]
      obtain ⟨hlo_le, hhi_lt, hrem_eq⟩ := ih c
      split_ifs with ha_lo
      · dsimp only
        rw [Function.update_of_ne (Ne.symm hvc)]
        exact ⟨hlo_le, hhi_lt, hrem_eq⟩
      · dsimp only
        rw [Function.update_of_ne (Ne.symm hvc)]
        exact ⟨hlo_le, hhi_lt, hrem_eq⟩

private lemma peelLoHi_sum_eq {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    {f : Domain (fun i ↦ intRange (k i)) → Fin 3}
    {v : Fin (peelLen (fun i ↦ intRange (k i))) → Fin n}
    {a : Fin (peelLen (fun i ↦ intRange (k i))) → ℤ}
    {b : Fin (peelLen (fun i ↦ intRange (k i))) → Fin 3}
    (hp : IsPeelingData (fun i ↦ intRange (k i)) f v a b) :
    ∀ (t : ℕ), t ≤ peelLen (fun i ↦ intRange (k i)) → ∀ c : Fin n,
      let lh := peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t
      lh.1 c + (k c - 1 - lh.2 c) =
        (Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦
          j.1 < t ∧ v j = c)).card
  | 0, _, c => by
    have hkc := hk c
    simp [peelLoHi]
  | t + 1, ht, c => by
    have ht' : t < peelLen (fun i ↦ intRange (k i)) := by omega
    have ih := peelLoHi_sum_eq hk hp t ht'.le c
    have hinv := peelLoHi_inv hk hp t ht'.le c
    let r : Fin (peelLen (fun i ↦ intRange (k i))) := ⟨t, ht'⟩
    have hnot : r ∉ Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦
        j.1 < t ∧ v j = c) := by
      simp [r]
    have hfilt : Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦
        j.1 < t + 1 ∧ v j = c) =
        if v r = c then
          insert r (Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦
            j.1 < t ∧ v j = c))
        else
          Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦
            j.1 < t ∧ v j = c) := by
      split_ifs with hvc
      · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hj, hjv⟩
          by_cases hjr : j = r
          · exact Or.inl hjr
          · exact Or.inr ⟨by have : j.1 ≠ t := fun h ↦ hjr (Fin.ext h); omega, hjv⟩
        · rintro (rfl | ⟨hj, hjv⟩)
          · exact ⟨by dsimp [r]; omega, hvc⟩
          · exact ⟨by omega, hjv⟩
      · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun hjv ↦ ⟨fun hj ↦ ?_, fun hj ↦ by omega⟩
        have hjr : j ≠ r := fun heq ↦ hvc (heq ▸ hjv)
        have : j.1 ≠ t := fun h ↦ hjr (Fin.ext h); omega
    rw [hfilt]
    dsimp only [peelLoHi] at hinv ⊢
    simp only [ht', ↓reduceDIte]
    change (let prev := peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t
      let lh := if a r = (prev.1 (v r) : ℤ) then
        (Function.update prev.1 (v r) (prev.1 (v r) + 1), prev.2)
      else (prev.1, Function.update prev.2 (v r) (prev.2 (v r) - 1))
      lh.1 c + (k c - 1 - lh.2 c) = (if v r = c then
        insert r (Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦
          j.1 < t ∧ v j = c))
      else Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦
        j.1 < t ∧ v j = c)).card)
    by_cases hvc : v r = c
    · simp only [hvc, ↓reduceIte, Finset.card_insert_of_notMem hnot]
      have hcard2 := (hp r).2.1
      have hpeel_eq : peeledSet (fun i ↦ intRange (k i)) v a r = remSet k v a t c := by
        rw [← hvc]
        ext z; simp only [peeledSet_def, remSet, Finset.mem_sdiff, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      have hcard_peel : 2 ≤ (Finset.Icc
          ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).1 c : ℤ)
          ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).2 c : ℤ)).card := by
        simpa [hpeel_eq, hinv.2.2] using hcard2
      rw [Int.card_Icc] at hcard_peel
      have hlt_lh : (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).1 c <
          (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).2 c := by omega
      split_ifs
      · dsimp only; rw [Function.update_self]; omega
      · dsimp only; rw [Function.update_self]; omega
    · simp only [hvc, ↓reduceIte]
      split_ifs
      · dsimp only; rw [Function.update_of_ne (Ne.symm hvc)]; exact ih
      · dsimp only; rw [Function.update_of_ne (Ne.symm hvc)]; exact ih

private lemma peelLoHi_mono {n K : ℕ} (k : Fin n → ℕ) (v : Fin K → Fin n) (a : Fin K → ℤ) :
    ∀ (s t : ℕ), s ≤ t → ∀ c : Fin n,
      (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) s).1 c ≤
        (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).1 c ∧
      (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) t).2 c ≤
        (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) s).2 c
  | s, 0, hst, c => by
      obtain rfl : s = 0 := by omega
      exact ⟨le_rfl, le_rfl⟩
  | s, t + 1, hst, c => by
    by_cases heq : s = t + 1
    · subst heq; exact ⟨le_rfl, le_rfl⟩
    · have ih := peelLoHi_mono k v a s t (by omega) c
      dsimp only [peelLoHi]
      split_ifs with ht ha
      · dsimp only
        by_cases hvc : v ⟨t, ht⟩ = c
        · subst hvc; rw [Function.update_self]; exact ⟨by omega, ih.2⟩
        · rw [Function.update_of_ne (Ne.symm hvc)]; exact ih
      · dsimp only
        by_cases hvc : v ⟨t, ht⟩ = c
        · subst hvc; rw [Function.update_self]; exact ⟨ih.1, by omega⟩
        · rw [Function.update_of_ne (Ne.symm hvc)]; exact ih
      · exact ih

private def encodeCellCh (dLo dHi : ℕ) : Fin (cellCard (dLo + dHi)) :=
  if h : dLo + dHi = 1 then
    ⟨if dLo = 1 then 0 else 1,
      by dsimp only [cellCard]; rw [ite_eq_left h]; split_ifs <;> decide⟩
  else if h2 : dLo + dHi = 2 then
    ⟨if dLo = 2 then 0 else if dLo = 1 then 1 else 2,
      by dsimp only [cellCard]; rw [ite_eq_right h, ite_eq_left h2]; split_ifs <;> decide⟩
  else ⟨0, by dsimp only [cellCard]; rw [ite_eq_right h, ite_eq_right h2]; decide⟩

private lemma updateInterval_encodeCellCh {lo_s hi_s lo_e hi_e : ℕ}
    (h1 : lo_s ≤ lo_e) (h2 : hi_e ≤ hi_s) (_hle : lo_e ≤ hi_e)
    (hsum : (lo_e - lo_s) + (hi_s - hi_e) ≤ 2) :
    updateInterval lo_s hi_s ((lo_e - lo_s) + (hi_s - hi_e))
      (encodeCellCh (lo_e - lo_s) (hi_s - hi_e)).1 = (lo_e, hi_e) := by
  rcases (by omega :
      (lo_e - lo_s = 0 ∧ hi_s - hi_e = 0) ∨
      (lo_e - lo_s = 1 ∧ hi_s - hi_e = 0) ∨
      (lo_e - lo_s = 0 ∧ hi_s - hi_e = 1) ∨
      (lo_e - lo_s = 2 ∧ hi_s - hi_e = 0) ∨
      (lo_e - lo_s = 1 ∧ hi_s - hi_e = 1) ∨
      (lo_e - lo_s = 0 ∧ hi_s - hi_e = 2)) with
    ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ <;>
    · rw [hd1, hd2]
      norm_num [updateInterval, encodeCellCh]
      constructor <;> omega

private lemma hitsCell_encodeCellCh {x lo_s hi_s lo_e hi_e : ℕ}
    (h1 : lo_s ≤ lo_e) (h2 : hi_e ≤ hi_s) (hle : lo_e ≤ hi_e)
    (hsum : (lo_e - lo_s) + (hi_s - hi_e) ≤ 2) (hin : lo_s ≤ x ∧ x ≤ hi_s) :
    hitsCell x lo_s hi_s ((lo_e - lo_s) + (hi_s - hi_e))
      (encodeCellCh (lo_e - lo_s) (hi_s - hi_e)).1 = true ↔
      ¬ (lo_e ≤ x ∧ x ≤ hi_e) := by
  rcases (by omega :
      (lo_e - lo_s = 0 ∧ hi_s - hi_e = 0) ∨
      (lo_e - lo_s = 1 ∧ hi_s - hi_e = 0) ∨
      (lo_e - lo_s = 0 ∧ hi_s - hi_e = 1) ∨
      (lo_e - lo_s = 2 ∧ hi_s - hi_e = 0) ∨
      (lo_e - lo_s = 1 ∧ hi_s - hi_e = 1) ∨
      (lo_e - lo_s = 0 ∧ hi_s - hi_e = 2)) with
    ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ <;>
    · rw [hd1, hd2]
      norm_num [hitsCell, encodeCellCh]
      omega

private def castCellCh {u v : ℕ} (h : u = v) (y : Fin (cellCard v)) : Fin (cellCard u) :=
  ⟨y.1, h ▸ y.2⟩

private lemma evalSncPlanLoop_eq {n : ℕ} {k : Fin n → ℕ}
    (hk_pos : ∀ i, 0 < k i) {f : ((i : Fin n) → Fin (k i)) → Fin 3}
    {v : Fin (peelLen (fun i ↦ intRange (k i))) → Fin n}
    {a : Fin (peelLen (fun i ↦ intRange (k i))) → ℤ}
    {b : Fin (peelLen (fun i ↦ intRange (k i))) → Fin 3}
    (hp : IsPeelingData (fun i ↦ intRange (k i)) (liftFun f) v a b)
    (_hK_pos : 0 < peelLen (fun i ↦ intRange (k i)))
    (runs : List (ℕ × ℕ)) (hruns_pos : 0 < runs.length)
    (hruns_spec :
      (∀ (r : Fin runs.length),
        let se := runs[r.1]
        0 ≤ se.1 ∧ se.1 < se.2 ∧ se.2 ≤ peelLen (fun i ↦ intRange (k i)) ∧
        (∀ hs1 : se.1 < peelLen (fun i ↦ intRange (k i)),
          (∀ j (hj : j < peelLen (fun i ↦ intRange (k i))),
            se.1 ≤ j → j < se.2 → b ⟨j, hj⟩ = b ⟨se.1, hs1⟩) ∧
          (∀ he : se.2 < peelLen (fun i ↦ intRange (k i)), b ⟨se.2, he⟩ ≠ b ⟨se.1, hs1⟩))) ∧
      ((runs[0]'hruns_pos).1 = 0 ∧
        (runs[runs.length - 1]'(Nat.sub_lt hruns_pos Nat.zero_lt_one)).2 =
          peelLen (fun i ↦ intRange (k i))) ∧
      (∀ (r : ℕ) (hr : r + 1 < runs.length), (runs[r + 1]).1 = (runs[r]).2))
    (M : List (List ℕ)) (hM_len : M.length = runs.length)
    (diffs : Fin (M.length - 1) → Fin 2)
    (hdiffs : ∀ (r : ℕ) (hr : r < M.length - 1),
      have hr0 : r < runs.length := hM_len ▸ Nat.lt_of_lt_of_le hr (Nat.sub_le _ _)
      have hr1 : r + 1 < runs.length := by rw [← hM_len]; exact Nat.add_lt_of_lt_sub hr
      have hs0 : runs[r].1 < peelLen (fun i ↦ intRange (k i)) := by
        have h := hruns_spec.1 ⟨r, hr0⟩; exact lt_of_lt_of_le h.2.1 h.2.2.1
      have hs1 : runs[r + 1].1 < peelLen (fun i ↦ intRange (k i)) := by
        have h := hruns_spec.1 ⟨r + 1, hr1⟩; exact lt_of_lt_of_le h.2.1 h.2.2.1
      diffs ⟨r, hr⟩ = diffCode (b ⟨runs[r].1, hs0⟩) (b ⟨runs[r + 1].1, hs1⟩))
    (x₀ : Domain (fun i ↦ intRange (k i)))
    (hx₀ : ∀ r, (x₀ (v r)).1 ≠ a r)
    (vLast : Fin 3) (hvLast : vLast = f (fun i ↦ finEquivIntRange.symm (x₀ i)))
    (ch : (r : Fin M.length) → (c : Fin n) → Fin (cellCard (M[r.1][c.1]?.getD 0)))
    (hget_elem_all : ∀ (r : ℕ) (hr : r < runs.length) (c : Fin n),
      M[r][c.1]?.getD 0 =
        ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].2).1 c -
          (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].1).1 c) +
        ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].1).2 c -
          (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].2).2 c))
    (hch_eq_all : ∀ (r : ℕ) (hr : r < runs.length) (c : Fin n),
      (ch ⟨r, hM_len ▸ hr⟩ c).1 =
        (encodeCellCh
          ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].2).1 c -
            (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].1).1 c)
          ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].1).2 c -
            (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].2).2 c)).1)
    (hcell_le2 : ∀ (r : ℕ) (hr : r < runs.length) (c : Fin n),
      ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].2).1 c -
        (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].1).1 c) +
      ((peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].1).2 c -
        (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1) runs[r].2).2 c) ≤ 2)
    (x : (i : Fin n) → Fin (k i)) :
    ∀ (m r : ℕ), runs.length - r = m → r ≤ runs.length →
      (∀ j : Fin (peelLen (fun i ↦ intRange (k i))),
        j.1 < (if _hlt : r < runs.length then runs[r].1 else peelLen (fun i ↦ intRange (k i))) →
        ((x (v j)).1 : ℤ) ≠ a j) →
      ∀ vcur : Fin 3,
        (∀ hlt : r < runs.length, vcur = b ⟨runs[r].1,
          by have hs := hruns_spec.1 ⟨r, hlt⟩; exact lt_of_lt_of_le hs.2.1 hs.2.2.1⟩) →
        evalSncPlanLoop M diffs vLast ch r vcur
          (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1)
            (if _hlt : r < runs.length then runs[r].1 else peelLen (fun i ↦ intRange (k i)))).1
          (peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1)
            (if _hlt : r < runs.length then runs[r].1 else peelLen (fun i ↦ intRange (k i)))).2 x =
          liftFun f (fun i ↦ finEquivIntRange (x i)) := by
  let K := peelLen (fun i ↦ intRange (k i))
  let xDom : Domain (fun i ↦ intRange (k i)) := fun i ↦ finEquivIntRange (x i)
  let lh := peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hm hr hprev vcur hvcur
    rw [evalSncPlanLoop]
    by_cases hr_lt : r < runs.length
    · have hrM : r < M.length := hM_len ▸ hr_lt
      simp only [hrM, hr_lt, ↓reduceDIte] at hprev ⊢
      have hspec := hruns_spec.1 ⟨r, hr_lt⟩
      dsimp only at hspec
      have hr1_le : runs[r].1 ≤ K := le_trans hspec.2.1.le hspec.2.2.1
      have hr1_lt : runs[r].1 < K := lt_of_lt_of_le hspec.2.1 hspec.2.2.1
      have hinv_s := peelLoHi_inv hk_pos hp runs[r].1 hr1_le
      have hinv_e := peelLoHi_inv hk_pos hp runs[r].2 hspec.2.2.1
      have hmono := peelLoHi_mono k v a runs[r].1 runs[r].2 hspec.2.1.le
      have hxin_s : ∀ c : Fin n,
          (lh runs[r].1).1 c ≤ (x c).1 ∧ (x c).1 ≤ (lh runs[r].1).2 c := fun c ↦ by
        have hrem_x : ((x c).1 : ℤ) ∈ remSet k v a runs[r].1 c := by
          rw [remSet, Finset.mem_sdiff]
          refine ⟨mem_intRange_iff.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (x c).2⟩, ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hja⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hne := hprev j hj.1
          rw [hj.2] at hne
          exact hne hja.symm
        rw [(hinv_s c).2.2, Finset.mem_Icc] at hrem_x
        exact ⟨by exact_mod_cast hrem_x.1, by exact_mod_cast hrem_x.2⟩
      change (if ∃ c : Fin n, hitsCell (x c).1 ((lh runs[r].1).1 c) ((lh runs[r].1).2 c)
          (M[r][c.1]?.getD 0) (ch ⟨r, hrM⟩ c).1 then vcur else _) = _
      by_cases hhit : ∃ c : Fin n, hitsCell (x c).1 ((lh runs[r].1).1 c)
          ((lh runs[r].1).2 c) (M[r][c.1]?.getD 0) (ch ⟨r, hrM⟩ c).1
      · rw [ite_eq_left hhit]
        obtain ⟨c, hc⟩ := hhit
        rw [hch_eq_all r hr_lt c, hget_elem_all r hr_lt c,
          hitsCell_encodeCellCh (hmono c).1 (hmono c).2 (hinv_e c).1
            (hcell_le2 r hr_lt c) (hxin_s c)] at hc
        have hnot_rem : ((x c).1 : ℤ) ∉ remSet k v a runs[r].2 c := by
          rw [(hinv_e c).2.2, Finset.mem_Icc]
          omega
        rw [remSet, Finset.mem_sdiff] at hnot_rem
        have hx_mem : ((x c).1 : ℤ) ∈ intRange (k c) :=
          mem_intRange_iff.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (x c).2⟩
        have hex_j : ∃ j : Fin K, j.1 < runs[r].2 ∧ v j = c ∧ ((x c).1 : ℤ) = a j := by
          by_contra hnone
          apply hnot_rem
          refine ⟨hx_mem, ?_⟩
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            not_exists, not_and]
          intro j hj1 hj2
          exact hnone ⟨j, hj1.1, hj1.2, hj2.symm⟩
        let S := Finset.univ.filter fun j : Fin K ↦
          j.1 < runs[r].2 ∧ ((x (v j)).1 : ℤ) = a j
        have hSne : S.Nonempty := by
          obtain ⟨j, hj1, hj2, hja⟩ := hex_j
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2 ▸ hja⟩⟩
        let j₀ := S.min' hSne
        have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hSne
        have hj₀_lt : j₀.1 < runs[r].2 := (Finset.mem_filter.mp hj₀_mem).2.1
        have hj₀_eq : (xDom (v j₀)).1 = a j₀ := by
          simpa [xDom] using (Finset.mem_filter.mp hj₀_mem).2.2
        have hj₀_ge : runs[r].1 ≤ j₀.1 := by
          by_contra hlt
          exact hprev j₀ (by omega) ((Finset.mem_filter.mp hj₀_mem).2.2)
        have hj₀_prev : ∀ j' : Fin K, j' < j₀ → (xDom (v j')).1 ≠ a j' := by
          intro j' hj' hcontra
          have hj'mem : j' ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_trans hj' hj₀_lt, by simpa [xDom] using hcontra⟩
          have := Finset.min'_le S j' hj'mem
          exact (not_le_of_gt hj') this
        have heval := hp.eval_eq j₀ hj₀_prev hj₀_eq
        have hbeq := (hspec.2.2.2 hr1_lt).1 j₀.1 j₀.2 hj₀_ge hj₀_lt
        rw [hvcur hr_lt, ← hbeq, ← heval]
      · rw [ite_eq_right hhit]
        have hno_step : ∀ c : Fin n,
            (lh runs[r].2).1 c ≤ (x c).1 ∧ (x c).1 ≤ (lh runs[r].2).2 c := by
          intro c
          have hc_not : ¬ hitsCell (x c).1 ((lh runs[r].1).1 c) ((lh runs[r].1).2 c)
              (M[r][c.1]?.getD 0) (ch ⟨r, hrM⟩ c).1 = true :=
            fun h ↦ hhit ⟨c, h⟩
          rw [hch_eq_all r hr_lt c, hget_elem_all r hr_lt c,
            hitsCell_encodeCellCh (hmono c).1 (hmono c).2 (hinv_e c).1
              (hcell_le2 r hr_lt c) (hxin_s c)] at hc_not
          exact not_not.mp hc_not
        have hprev' : ∀ j : Fin K, j.1 < runs[r].2 → ((x (v j)).1 : ℤ) ≠ a j := by
          intro j hj hja
          have hrem_x : ((x (v j)).1 : ℤ) ∈ remSet k v a runs[r].2 (v j) := by
            rw [(hinv_e (v j)).2.2, Finset.mem_Icc]
            have hstep := hno_step (v j)
            dsimp only [lh] at hstep
            omega
          rw [remSet, Finset.mem_sdiff] at hrem_x
          exact hrem_x.2 (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, rfl⟩, hja.symm⟩)
        have hupd_eq : (fun c ↦ (updateInterval ((lh runs[r].1).1 c) ((lh runs[r].1).2 c)
              (M[r][c.1]?.getD 0) (ch ⟨r, hrM⟩ c).1).1) = (lh runs[r].2).1 ∧
            (fun c ↦ (updateInterval ((lh runs[r].1).1 c) ((lh runs[r].1).2 c)
              (M[r][c.1]?.getD 0) (ch ⟨r, hrM⟩ c).1).2) = (lh runs[r].2).2 := by
          constructor <;> funext c <;>
            rw [hch_eq_all r hr_lt c, hget_elem_all r hr_lt c,
              updateInterval_encodeCellCh (hmono c).1 (hmono c).2 (hinv_e c).1
                (hcell_le2 r hr_lt c)]
        have hnext_end :
            (if _hlt : r + 1 < runs.length then runs[r + 1].1 else K) = runs[r].2 := by
          split_ifs with h1
          · exact hruns_spec.2.2 r h1
          · have hlast : r = runs.length - 1 := by omega
            subst hlast; exact hruns_spec.2.1.2.symm
        change evalSncPlanLoop M diffs vLast ch (r + 1) _
            (fun c ↦ (updateInterval ((lh runs[r].1).1 c) ((lh runs[r].1).2 c)
              (M[r][c.1]?.getD 0) (ch ⟨r, hrM⟩ c).1).1)
            (fun c ↦ (updateInterval ((lh runs[r].1).1 c) ((lh runs[r].1).2 c)
              (M[r][c.1]?.getD 0) (ch ⟨r, hrM⟩ c).1).2) x = _
        rw [hupd_eq.1, hupd_eq.2]
        have hprev_next : ∀ j : Fin K,
            j.1 < (if _hlt : r + 1 < runs.length then runs[r + 1].1 else K) →
            ((x (v j)).1 : ℤ) ≠ a j :=
          fun j hj ↦ hprev' j (hnext_end ▸ hj)
        have hlh_eq :
            (lh (if _hlt : r + 1 < runs.length then runs[r + 1].1 else K)).1 = (lh runs[r].2).1 ∧
            (lh (if _hlt : r + 1 < runs.length then runs[r + 1].1 else K)).2 =
              (lh runs[r].2).2 := by
          rw [hnext_end]; exact ⟨rfl, rfl⟩
        rw [← hlh_eq.1, ← hlh_eq.2]
        refine ih (runs.length - (r + 1)) (by omega) (r + 1) rfl (by omega) hprev_next _ fun h1 ↦ ?_
        have hr1M : r < M.length - 1 := by rw [hM_len]; omega
        simp only [hr1M, ↓reduceDIte]
        have h1spec := hruns_spec.1 ⟨r + 1, h1⟩
        dsimp only at h1spec
        have hadj := hruns_spec.2.2 r h1
        have hne := (hspec.2.2.2 hr1_lt).2
          (by have := h1spec.2.1; have := h1spec.2.2.1; omega)
        have hne' : b ⟨runs[r].1, hr1_lt⟩ ≠ b ⟨runs[r + 1].1, by
            have := h1spec.2.1; have := h1spec.2.2.1; omega⟩ := by
          intro heq
          apply hne
          rw [heq]
          congr 1; ext; exact hadj.symm
        rw [hvcur hr_lt, hdiffs r hr1M]
        exact nextNeq_diffCode hne'
    · have hrM : ¬ r < M.length := by rw [hM_len]; exact hr_lt
      simp only [hrM, hr_lt, ↓reduceDIte] at hprev ⊢
      have hx_eq : xDom = x₀ := by
        apply (peelingData_existsUnique_unpeeled hp (fun i ↦ intRange_nonempty (hk_pos i))).unique
        · intro j; simpa [xDom] using hprev j j.2
        · exact hx₀
      have hvLast' : vLast = liftFun f x₀ := by rw [hvLast, liftFun_apply]
      exact hvLast'.trans (congrArg (liftFun f) hx_eq.symm)

/-- Every softly nested canalizing function `f : ((i : Fin n) → Fin (k i)) → Fin 3` (with `0 < n`
and `2 ≤ k i ≤ 3`) has cardinality bounded above by `upSNC (List.ofFn k)`. -/
theorem card_snc_le_upSNC {n : ℕ} (hn : 0 < n) {k : Fin n → ℕ}
    (hk : ∀ i, 2 ≤ k i ∧ k i ≤ 3) :
    @Fintype.card {f : ((i : Fin n) → Fin (k i)) → Fin 3 // IsSoftlyNestedCanalizingFun f}
      (@Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance) ≤
      upSNC (List.ofFn k) := by
  classical
  rw [← card_sncPlan hn hk]
  have hk_pos : ∀ i, 0 < k i := fun i ↦ by have := (hk i).1; omega
  have hK_pos : 1 ≤ peelLen (fun i ↦ intRange (k i)) := by
    rw [peelLen_eq_sum_card_sub_one (fun i ↦ intRange_nonempty (hk_pos i))]
    have hK' : 1 ≤ ((List.ofFn k).map (· - 1)).sum := ofFn_sum_pos hn fun i ↦ (hk i).1
    rw [List.map_ofFn, List.sum_ofFn] at hK'
    simpa [card_intRange] using hK'
  have hplan : ∀ f : {f : ((i : Fin n) → Fin (k i)) → Fin 3 // IsSoftlyNestedCanalizingFun f},
      ∃ p : SncPlan k, evalSncPlan p = f.1 := by
    rintro ⟨f, hf⟩
    rw [isSoftlyNestedCanalizingFun_def,
      isSoftlyNestedCanalizing_iff_exists_peeling (fun i ↦ intRange_nonempty (hk_pos i))] at hf
    rcases hf with ⟨v, a, b, hp⟩
    let runs := buildRuns (peelLen (fun i ↦ intRange (k i))) b 0
    have hruns_ne : runs ≠ [] := buildRuns_ne_nil b 0 hK_pos
    have hruns_pos : 0 < runs.length := List.length_pos_of_ne_nil hruns_ne
    have hruns_spec_raw := buildRuns_spec (peelLen (fun i ↦ intRange (k i))) b 0
    have hruns_spec :
        (∀ (r : Fin runs.length),
          let se := runs[r.1]
          0 ≤ se.1 ∧ se.1 < se.2 ∧ se.2 ≤ peelLen (fun i ↦ intRange (k i)) ∧
          (∀ hs1 : se.1 < peelLen (fun i ↦ intRange (k i)),
            (∀ j (hj : j < peelLen (fun i ↦ intRange (k i))),
              se.1 ≤ j → j < se.2 → b ⟨j, hj⟩ = b ⟨se.1, hs1⟩) ∧
            (∀ he : se.2 < peelLen (fun i ↦ intRange (k i)), b ⟨se.2, he⟩ ≠ b ⟨se.1, hs1⟩))) ∧
        ((runs[0]'hruns_pos).1 = 0 ∧
          (runs[runs.length - 1]'(Nat.sub_lt hruns_pos Nat.zero_lt_one)).2 =
            peelLen (fun i ↦ intRange (k i))) ∧
        (∀ (r : ℕ) (hr : r + 1 < runs.length), (runs[r + 1]).1 = (runs[r]).2) :=
      ⟨hruns_spec_raw.1, hruns_spec_raw.2.1 hK_pos, hruns_spec_raw.2.2⟩
    let lh := peelLoHi k v a (fun _ ↦ 0) (fun i ↦ k i - 1)
    let M : List (List ℕ) := runs.map fun se ↦
      List.ofFn fun c : Fin n ↦ ((lh se.2).1 c - (lh se.1).1 c) + ((lh se.1).2 c - (lh se.2).2 c)
    have hM_len : M.length = runs.length := by simp [M]
    have hM_mem : M ∈ upSNCSet (List.ofFn k) := by
      have hK_list : 1 ≤ ((List.ofFn k).map (· - 1)).sum := ofFn_sum_pos hn fun i ↦ (hk i).1
      rw [mem_upSNCSet_iff (List.ofFn k) hK_list M]
      refine ⟨fun row hrow ↦ ?_, fun c ↦ ?_⟩
      · simp only [M, List.mem_map] at hrow
        rcases hrow with ⟨se, hse, rfl⟩
        refine ⟨by simp, fun hzero ↦ ?_⟩
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hse
        have hspec := hruns_spec.1 ⟨r, hr⟩
        dsimp only at hspec
        rw [hget] at hspec
        let j : Fin (peelLen (fun i ↦ intRange (k i))) :=
          ⟨se.1, lt_of_lt_of_le hspec.2.1 hspec.2.2.1⟩
        have hj_lt : j.1 < se.2 := hspec.2.1
        have hvc : (List.ofFn fun c : Fin n ↦
            ((lh se.2).1 c - (lh se.1).1 c) +
            ((lh se.1).2 c - (lh se.2).2 c))[(v j).1]'(by simp) = 0 := by
          have hlhs := congrArg (fun l : List ℕ ↦ l[(v j).1]?.getD 0) hzero
          rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
            Option.getD_some, Option.getD_some, List.getElem_replicate] at hlhs
          exact hlhs
        simp only [List.getElem_ofFn, Fin.eta] at hvc
        have hsum_s := peelLoHi_sum_eq hk_pos hp se.1
          (le_trans hspec.2.1.le hspec.2.2.1) (v j)
        have hsum_e := peelLoHi_sum_eq hk_pos hp se.2 hspec.2.2.1 (v j)
        have hmono := peelLoHi_mono k v a se.1 se.2 hspec.2.1.le (v j)
        have hfilt_sub :
            Finset.univ.filter (fun t : Fin (peelLen (fun i ↦ intRange (k i))) ↦
              t.1 < se.1 ∧ v t = v j) ⊂
            Finset.univ.filter (fun t : Fin (peelLen (fun i ↦ intRange (k i))) ↦
              t.1 < se.2 ∧ v t = v j) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt, rfl⟩,
              fun hm ↦ by have := (Finset.mem_filter.mp hm).2.1; dsimp [j] at this; omega⟩
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact ⟨by omega, ht.2⟩
        have hcard_lt := Finset.card_lt_card hfilt_sub
        have hinv_s := peelLoHi_inv hk_pos hp se.1
          (le_trans hspec.2.1.le hspec.2.2.1) (v j)
        have hinv_e := peelLoHi_inv hk_pos hp se.2 hspec.2.2.1 (v j)
        dsimp only [lh] at hvc hsum_s hsum_e hmono hinv_s hinv_e
        omega
      · have hc' : c.1 < n := by simpa using c.2
        let ci : Fin n := ⟨c.1, hc'⟩
        have hcol_sum : ∀ (m : ℕ) (hm : m ≤ runs.length),
            ((runs.take m).map fun se ↦
              ((lh se.2).1 ci - (lh se.1).1 ci) + ((lh se.1).2 ci - (lh se.2).2 ci)).sum =
            if hm0 : m = 0 then 0 else
              ((lh (runs[m - 1]'(by omega)).2).1 ci - (lh (runs[0]).1).1 ci) +
              ((lh (runs[0]).1).2 ci - (lh (runs[m - 1]'(by omega)).2).2 ci) := by
          intro m hm
          induction m with
          | zero => simp
          | succ m' ih =>
            rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton, ih (by omega)]
            by_cases hm0 : m' = 0
            · subst hm0; simp
            · simp only [hm0, ↓reduceDIte, Nat.add_sub_cancel, Nat.succ_ne_zero]
              have hadj : runs[m'].1 = runs[m' - 1].2 := by
                have hadj0 := hruns_spec.2.2 (m' - 1) (by omega)
                have hidx : (m' - 1) + 1 = m' := by omega
                simpa only [hidx] using hadj0
              have h0_spec := hruns_spec.1 ⟨0, hruns_pos⟩
              have hm'_spec := hruns_spec.1 ⟨m' - 1, by omega⟩
              have hm''_spec := hruns_spec.1 ⟨m', by omega⟩
              dsimp only at h0_spec hm'_spec hm''_spec
              have hle_0m' : runs[0].1 ≤ runs[m' - 1].2 := by
                have h00 := hruns_spec.2.1.1
                have := hm'_spec.1; have := hm'_spec.2.1; omega
              have hle_mm : runs[m'].1 ≤ runs[m'].2 := hm''_spec.2.1.le
              have hm1 := peelLoHi_mono k v a (runs[0]).1 (runs[m' - 1]).2 hle_0m' ci
              have hm2 := peelLoHi_mono k v a (runs[m']).1 (runs[m']).2 hle_mm ci
              rw [← hadj] at hm1 ⊢
              have hinv0 := peelLoHi_inv hk_pos hp (runs[0]).1
                (le_trans h0_spec.2.1.le h0_spec.2.2.1) ci
              have hinv_m := peelLoHi_inv hk_pos hp (runs[m']).2 hm''_spec.2.2.1 ci
              dsimp only [lh] at hm1 hm2 hinv0 hinv_m ⊢
              omega
        have hfull := hcol_sum runs.length le_rfl
        rw [List.take_length] at hfull
        simp only [hruns_pos.ne', ↓reduceDIte] at hfull
        have hmap_eq : (M.map fun row ↦ row[c.1]?.getD 0) =
            runs.map fun se ↦
              ((lh se.2).1 ci - (lh se.1).1 ci) + ((lh se.1).2 ci - (lh se.2).2 ci) := by
          simp only [M, List.map_map]
          refine List.map_congr_left fun se _ ↦ ?_
          change (List.ofFn fun c' : Fin n ↦
            ((lh se.2).1 c' - (lh se.1).1 c') +
            ((lh se.1).2 c' - (lh se.2).2 c'))[c.1]?.getD 0 = _
          rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hc'),
            Option.getD_some, List.getElem_ofFn]
        rw [hmap_eq, hfull, hruns_spec.2.1.1, hruns_spec.2.1.2]
        have hsum_K := peelLoHi_sum_eq hk_pos hp (peelLen (fun i ↦ intRange (k i))) le_rfl ci
        have hcnt := peelingData_count_eq_card_sub_one hp (fun i ↦ intRange_nonempty (hk_pos i)) ci
        have hfilt_eq :
            Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦
              j.1 < peelLen (fun i ↦ intRange (k i)) ∧ v j = ci) =
            Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦ v j = ci) := by
          ext j; simp
        rw [hfilt_eq, hcnt, card_intRange] at hsum_K
        simpa [lh, peelLoHi, ci] using hsum_K
    have hcell_le2 : ∀ (r : ℕ) (hr : r < runs.length) (c : Fin n),
        ((lh runs[r].2).1 c - (lh runs[r].1).1 c) +
        ((lh runs[r].1).2 c - (lh runs[r].2).2 c) ≤ 2 := by
      intro r hr c
      have hspec := hruns_spec.1 ⟨r, hr⟩
      dsimp only at hspec
      have hr1_le : runs[r].1 ≤ peelLen (fun i ↦ intRange (k i)) :=
        le_trans hspec.2.1.le hspec.2.2.1
      have hsum_s := peelLoHi_sum_eq hk_pos hp runs[r].1 hr1_le c
      have hsum_e := peelLoHi_sum_eq hk_pos hp runs[r].2 hspec.2.2.1 c
      have hmono := peelLoHi_mono k v a runs[r].1 runs[r].2 hspec.2.1.le c
      have hcnt := peelingData_count_eq_card_sub_one hp (fun i ↦ intRange_nonempty (hk_pos i)) c
      have hsub_le :
          (Finset.univ.filter (fun j : Fin (peelLen (fun i ↦ intRange (k i))) ↦
            j.1 < runs[r].2 ∧ v j = c)).card ≤ k c - 1 := by
        rw [← card_intRange (k c), ← hcnt]
        exact Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      have hinv_s := peelLoHi_inv hk_pos hp runs[r].1 hr1_le c
      have hinv_e := peelLoHi_inv hk_pos hp runs[r].2 hspec.2.2.1 c
      have hkc := (hk c).2
      dsimp only [lh] at hsum_s hsum_e hmono hinv_s hinv_e ⊢
      omega
    let v0 : Fin 3 := b ⟨0, hK_pos⟩
    let diffs : Fin (M.length - 1) → Fin 2 := fun r ↦
      have hr : r.1 < runs.length - 1 := hM_len ▸ r.2
      have h0 := hruns_spec.1 ⟨r.1, by omega⟩
      have h1 := hruns_spec.1 ⟨r.1 + 1, by omega⟩
      have hr0_lt : runs[r.1].1 < peelLen (fun i ↦ intRange (k i)) :=
        lt_of_lt_of_le h0.2.1 h0.2.2.1
      have hr1_lt : runs[r.1 + 1].1 < peelLen (fun i ↦ intRange (k i)) :=
        lt_of_lt_of_le h1.2.1 h1.2.2.1
      diffCode (b ⟨runs[r.1].1, hr0_lt⟩) (b ⟨runs[r.1 + 1].1, hr1_lt⟩)
    obtain ⟨x₀, hx₀, _⟩ :=
      peelingData_existsUnique_unpeeled hp (fun i ↦ intRange_nonempty (hk_pos i))
    let vLast : Fin 3 := f (fun i ↦ finEquivIntRange.symm (x₀ i))
    let ch : (r : Fin M.length) → (c : Fin n) → Fin (cellCard (M[r.1][c.1]?.getD 0)) := fun r c ↦
      have hr : r.1 < runs.length := hM_len ▸ r.2
      have hget_elem : M[r.1][c.1]?.getD 0 =
          ((lh runs[r.1].2).1 c - (lh runs[r.1].1).1 c) +
          ((lh runs[r.1].1).2 c - (lh runs[r.1].2).2 c) := by
        simp [M]
      castCellCh hget_elem (encodeCellCh ((lh runs[r.1].2).1 c - (lh runs[r.1].1).1 c)
        ((lh runs[r.1].1).2 c - (lh runs[r.1].2).2 c))
    refine ⟨⟨⟨M, hM_mem⟩, v0, diffs, vLast, ch⟩, funext fun x ↦ ?_⟩
    have hdiffs : ∀ (r : ℕ) (hr : r < M.length - 1),
        have hr0 : r < runs.length := hM_len ▸ Nat.lt_of_lt_of_le hr (Nat.sub_le _ _)
        have hr1 : r + 1 < runs.length := by rw [← hM_len]; exact Nat.add_lt_of_lt_sub hr
        have hs0 : runs[r].1 < peelLen (fun i ↦ intRange (k i)) := by
          have h := hruns_spec.1 ⟨r, hr0⟩; exact lt_of_lt_of_le h.2.1 h.2.2.1
        have hs1 : runs[r + 1].1 < peelLen (fun i ↦ intRange (k i)) := by
          have h := hruns_spec.1 ⟨r + 1, hr1⟩; exact lt_of_lt_of_le h.2.1 h.2.2.1
        diffs ⟨r, hr⟩ = diffCode (b ⟨runs[r].1, hs0⟩) (b ⟨runs[r + 1].1, hs1⟩) :=
      fun _ _ ↦ rfl
    have hget_elem_all : ∀ (r : ℕ) (hr : r < runs.length) (c : Fin n),
        M[r][c.1]?.getD 0 =
          ((lh runs[r].2).1 c - (lh runs[r].1).1 c) +
          ((lh runs[r].1).2 c - (lh runs[r].2).2 c) :=
      fun r hr c ↦ by simp [M]
    have hch_eq_all : ∀ (r : ℕ) (hr : r < runs.length) (c : Fin n),
        (ch ⟨r, hM_len ▸ hr⟩ c).1 =
          (encodeCellCh ((lh runs[r].2).1 c - (lh runs[r].1).1 c)
            ((lh runs[r].1).2 c - (lh runs[r].2).2 c)).1 :=
      fun _ _ _ ↦ rfl
    have h0_eq :
        (if _hlt : 0 < runs.length then runs[0].1 else peelLen (fun i ↦ intRange (k i))) = 0 := by
      simp only [hruns_pos, ↓reduceDIte]; exact hruns_spec.2.1.1
    have hfin := evalSncPlanLoop_eq hk_pos hp hK_pos runs hruns_pos hruns_spec M hM_len
      diffs hdiffs x₀ hx₀ vLast rfl ch hget_elem_all hch_eq_all hcell_le2 x
      runs.length 0 rfl (Nat.zero_le _) (fun j hj ↦ by rw [h0_eq] at hj; omega)
      v0 fun _ ↦ by simp only [v0]; congr 1; ext; exact hruns_spec.2.1.1.symm
    have hfin' : evalSncPlan ⟨⟨M, hM_mem⟩, v0, diffs, vLast, ch⟩ x =
        liftFun f (fun i ↦ finEquivIntRange (x i)) := by
      simpa [evalSncPlan, h0_eq, lh, peelLoHi] using hfin
    exact hfin'.trans (by simp [liftFun_apply])
  let toPlan : {f : ((i : Fin n) → Fin (k i)) → Fin 3 // IsSoftlyNestedCanalizingFun f} →
      SncPlan k := fun f ↦ (hplan f).choose
  have hinj : Function.Injective toPlan := fun f₁ f₂ h ↦ by
    apply Subtype.ext
    have h1 := (hplan f₁).choose_spec
    have h2 := (hplan f₂).choose_spec
    change evalSncPlan (toPlan f₁) = f₁.1 at h1
    change evalSncPlan (toPlan f₂) = f₂.1 at h2
    rw [← h1, ← h2, h]
  exact @Fintype.card_le_of_injective _ _
    (@Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance) _ toPlan hinj

end SncUpperBound

end Papers.arxiv_2305_13766
