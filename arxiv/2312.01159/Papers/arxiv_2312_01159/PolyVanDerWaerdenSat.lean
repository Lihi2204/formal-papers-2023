module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Canakci, Hannah Christenson, Robert
   Fleischman, William Gasarch, Nicole McNabb, and Daniel Smolyak, "On SAT Solvers and Ramsey-type
   Numbers", arXiv:2312.01159 (ramseysat.tex, 2023-12-02), https://arxiv.org/abs/2312.01159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import Mathlib.Logic.Equiv.Fin.Basic
public import «Papers».arxiv_2312_01159.«PolyVanDerWaerden»

import Mathlib.Tactic.FinCases

/-!
# SAT Encoding and Computational Lower Bounds for $R_c(VS)$ and $R_c(VC)$ (Section 5)

This module formalizes the CNF encoding and computational lower bounds in Section 5 and the
Abstract of *"On SAT Solvers and Ramsey-type Numbers"* (`arXiv:2312.01159`, `ramseysat.tex`):

1. **CNF Encoding of Power-Difference Avoidance (`powDiffCnf p n c`)**: Over `n * c` Boolean
   variables indexed by `finProdFinEquiv : Fin n × Fin c ≃ Fin (n * c)` using canonical literals
   (`BooleanFunction.Literal`) and CNF satisfiability (`BooleanFunction.IsCNFSatisfiable`), we
   encode one-hot color assignments and binary exclusion clauses for monochromatic pairs
   `{a, a + d ^ p}` (`1 ≤ d`). We prove that every clause of `powDiffCnf p n 2` has cardinality at
   most `2` (`powDiffCnf_two_card_le`), so its indicator lies in `BooleanFunction.kCNFClass`
   (`powDiffCnf_two_mem_kCNFClass`), and that `powDiffCnf p n c` is satisfiable if and only if
   `[n]` admits a `c`-coloring avoiding monochromatic `p`-th power differences
   (`powDiffCnf_satisfiable_iff`).
2. **Exact Base Case $R_1(VS) = 2$**: Verified in `vanDerSquare_one_eq_two` (Table 3, `c = 1`).
3. **Computational Lower Bounds via Verified Colorings**:
   - $R_3(VS) > 28$ (`vsThreeSeq28`, `twentyEight_lt_vanDerSquare_three`, Table 3 `c = 3`),
   - $R_4(VS) > 57$ (`vsFourSeq57`, `fiftySeven_lt_vanDerSquare_four`, Table 3 `c = 4`),
   - $R_5(VS) > 180$ (`vsFiveSeq180`, `vanDerSquare_five_gt_180`, Table 3 `c = 5`),
   - $R_6(VS) > 333$ (`vsSixSeq333`, `vanDerSquare_six_gt_333`, Table 3 `c = 6`),
   - $R_2(VC) > 8$ (`vcTwoSeq8`, `eight_lt_vanDerCube_two`, Section 5 line 245),
   - $R_3(VC) > 521$ (`vcThreeSeq521`, `vanDerCube_three_gt_521`, Section 5 line 245 & Abstract).

## Main declarations

- `Papers.«arxiv-2312.01159».seqColorVar`, `Papers.«arxiv-2312.01159».powDiffCnf`,
  `Papers.«arxiv-2312.01159».powDiffCnf_two_card_le`,
  `Papers.«arxiv-2312.01159».powDiffCnf_two_mem_kCNFClass`,
  `Papers.«arxiv-2312.01159».powDiffCnf_satisfiable_iff`,
  `Papers.«arxiv-2312.01159».vanDerPow_le_iff_not_powDiffCnf_satisfiable`: CNF formulation of
  $R_c(VS)$ and $R_c(VC)$.
- `Papers.«arxiv-2312.01159».vanDerSquare_one_eq_two`: $R_1(VS) = 2$.
- `Papers.«arxiv-2312.01159».vsThreeSeq28`,
  `Papers.«arxiv-2312.01159».twentyEight_lt_vanDerSquare_three`,
  `Papers.«arxiv-2312.01159».vsFourSeq57`,
  `Papers.«arxiv-2312.01159».fiftySeven_lt_vanDerSquare_four`,
  `Papers.«arxiv-2312.01159».vsFiveSeq180`,
  `Papers.«arxiv-2312.01159».vanDerSquare_five_gt_180`,
  `Papers.«arxiv-2312.01159».vsSixSeq333`,
  `Papers.«arxiv-2312.01159».vanDerSquare_six_gt_333`: computational lower bounds for van der
  Square numbers (Table 3).
- `Papers.«arxiv-2312.01159».vcTwoSeq8`, `Papers.«arxiv-2312.01159».eight_lt_vanDerCube_two`,
  `Papers.«arxiv-2312.01159».vcThreeSeq521`,
  `Papers.«arxiv-2312.01159».vanDerCube_three_gt_521`: computational lower bounds for van der Cube
  numbers (Section 5 & Abstract).

## Source correspondence

Formalizes Section 5 and the Abstract of `ramseysat.tex`
(`arXiv:2312.01159`):
- Table 3 `c = 1` (`ramseysat.tex`, lines 237–241):
  `Papers.«arxiv-2312.01159».vanDerSquare_one_eq_two`.
- Table 3 `c = 3` lower bound (`ramseysat.tex`, lines 237–241):
  `Papers.«arxiv-2312.01159».vsThreeSeq28`,
  `Papers.«arxiv-2312.01159».twentyEight_lt_vanDerSquare_three`.
- Table 3 `c = 4` lower bound (`ramseysat.tex`, lines 237–241):
  `Papers.«arxiv-2312.01159».vsFourSeq57`,
  `Papers.«arxiv-2312.01159».fiftySeven_lt_vanDerSquare_four`.
- Table 3 `c = 5` bound $R_5(VS) > 180$ (`ramseysat.tex`, lines 47, 237–241):
  `Papers.«arxiv-2312.01159».vsFiveSeq180`, `Papers.«arxiv-2312.01159».vanDerSquare_five_gt_180`.
- Table 3 `c = 6` bound $R_6(VS) > 333$ (`ramseysat.tex`, lines 47, 237–241):
  `Papers.«arxiv-2312.01159».vsSixSeq333`, `Papers.«arxiv-2312.01159».vanDerSquare_six_gt_333`.
- Van der Cube bounds $R_2(VC) > 8$ and $R_3(VC) > 521$ (`ramseysat.tex`, lines 47, 245):
  `Papers.«arxiv-2312.01159».vcTwoSeq8`, `Papers.«arxiv-2312.01159».eight_lt_vanDerCube_two`,
  `Papers.«arxiv-2312.01159».vcThreeSeq521`, `Papers.«arxiv-2312.01159».vanDerCube_three_gt_521`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01159

open BooleanFunction

/-! ### 1. CNF encoding of $p$-th power difference avoidance on canonical literals -/

/-- Propositional variable index for "integer `i` receives color `col`". -/
def seqColorVar (n c : ℕ) (i : Fin n) (col : Fin c) : Fin (n * c) :=
  finProdFinEquiv (i, col)

/-- Definitional equality for `seqColorVar`. -/
theorem seqColorVar_def (n c : ℕ) (i : Fin n) (col : Fin c) :
    seqColorVar n c i col = finProdFinEquiv (i, col) := rfl

/-- At-least-one-color clause for position `i : Fin n`. -/
def powDiffAtLeastOneClause (n c : ℕ) (i : Fin n) : Finset (Literal (n * c)) :=
  Finset.univ.image fun col : Fin c ↦ Literal.mk (seqColorVar n c i col) true

/-- At-most-one-color binary clause for position `i` and colors `col₁, col₂`. -/
def powDiffAtMostOneClause (n c : ℕ) (i : Fin n) (col₁ col₂ : Fin c) :
    Finset (Literal (n * c)) :=
  {Literal.mk (seqColorVar n c i col₁) false, Literal.mk (seqColorVar n c i col₂) false}

/-- Binary exclusion clause forbidding monochromatic `{a, a + d ^ p}` in color `col`. -/
def powDiffForbidClause (p n c : ℕ) (a : Fin n) (d : ℕ) (had : a.1 + d ^ p < n)
    (col : Fin c) : Finset (Literal (n * c)) :=
  {Literal.mk (seqColorVar n c a col) false,
   Literal.mk (seqColorVar n c ⟨a.1 + d ^ p, had⟩ col) false}

/-- At-least-one-color clauses for every element of `Fin n`. -/
def powDiffAtLeastOneClauses (n c : ℕ) : List (Finset (Literal (n * c))) :=
  (List.finRange n).map fun i ↦ powDiffAtLeastOneClause n c i

/-- At-most-one-color binary clauses for every element of `Fin n`. -/
def powDiffAtMostOneClauses (n c : ℕ) : List (Finset (Literal (n * c))) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange c).flatMap fun col₁ ↦
      (List.finRange c).filterMap fun col₂ ↦
        if col₁.1 < col₂.1 then
          some (powDiffAtMostOneClause n c i col₁ col₂)
        else none

/-- Binary clauses forbidding monochromatic pairs `{a, a + d ^ p}` (`1 ≤ d`). -/
def powDiffForbidClauses (p n c : ℕ) : List (Finset (Literal (n * c))) :=
  (List.finRange n).flatMap fun a ↦
    (List.range n).flatMap fun d ↦
      if 1 ≤ d then
        if had : a.1 + d ^ p < n then
          (List.finRange c).map fun col ↦ powDiffForbidClause p n c a d had col
        else []
      else []

/-- Complete CNF encoding of `p`-th power difference `c`-coloring avoidance on `Fin n`. -/
def powDiffCnf (p n c : ℕ) : List (Finset (Literal (n * c))) :=
  powDiffAtLeastOneClauses n c ++ powDiffAtMostOneClauses n c ++ powDiffForbidClauses p n c

/-- For `c = 2`, every clause in `powDiffCnf p n 2` has cardinality at most `2` (`2`-CNF). -/
theorem powDiffCnf_two_card_le (p n : ℕ) : ∀ C ∈ powDiffCnf p n 2, C.card ≤ 2 := by
  intro C hC
  simp only [powDiffCnf, List.mem_append, powDiffAtLeastOneClauses, powDiffAtMostOneClauses,
    powDiffForbidClauses, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    List.mem_finRange, List.mem_range] at hC
  rcases hC with (⟨i, _, rfl⟩ | ⟨i, _, col₁, _, col₂, _, hC⟩) | ⟨a, _, d, _, hC⟩
  · exact Finset.card_image_le.trans_eq (Fintype.card_fin 2)
  · split_ifs at hC with hlt
    obtain rfl := Option.some.inj hC
    exact Finset.card_le_two
  · split_ifs at hC with hd had
    · rw [List.mem_map] at hC
      rcases hC with ⟨col, _, rfl⟩
      exact Finset.card_le_two
    all_goals cases hC

/-- For `c = 2`, the Boolean function encoded by `powDiffCnf p n 2` belongs to
`BooleanFunction.kCNFClass (n * 2) 2`. -/
theorem powDiffCnf_two_mem_kCNFClass (p n : ℕ) :
    (fun x : Fin (n * 2) → Bool ↦
        decide (∀ C ∈ powDiffCnf p n 2, evalClause C x = true)) ∈
      kCNFClass (n * 2) 2 := by
  classical
  rw [kCNFClass_def, mem_cspClass_iff]
  refine ⟨(powDiffCnf p n 2).toFinset.image evalClause, ?_, ?_⟩
  · intro f hf
    simp only [Finset.coe_image, List.coe_toFinset, Set.mem_image, Set.mem_ofPred_eq] at hf
    rcases hf with ⟨C, hC, rfl⟩
    exact mem_atMostKClauseSet_iff.mpr ⟨C, powDiffCnf_two_card_le p n C hC, rfl⟩
  · ext x
    simp [boolConj_apply]

/-- Equisatisfiability between `powDiffCnf p n c` and the existence of a `Fin c`-coloring of
`Fin n` with no monochromatic `p`-th power difference. -/
theorem powDiffCnf_satisfiable_iff (p n c : ℕ) :
    IsCNFSatisfiable (powDiffCnf p n c) ↔ ∃ col : Fin n → Fin c, ¬ HasMonoPowDiff p n col := by
  classical
  rw [isCNFSatisfiable_iff]
  constructor
  · rintro ⟨a, ha⟩
    have halo : ∀ i : Fin n, ∃ col : Fin c, a (seqColorVar n c i col) = true := by
      intro i
      have hmem : powDiffAtLeastOneClause n c i ∈ powDiffCnf p n c := by
        simp only [powDiffCnf, List.mem_append, powDiffAtLeastOneClauses, List.mem_map,
          List.mem_finRange]
        exact Or.inl (Or.inl ⟨i, trivial, rfl⟩)
      obtain ⟨l, hl, heval⟩ := evalClause_eq_true_iff.mp (ha _ hmem)
      rcases Finset.mem_image.mp hl with ⟨col, _, rfl⟩
      exact ⟨col, by simpa using heval⟩
    let col : Fin n → Fin c := fun i ↦ (halo i).choose
    have hcol_spec : ∀ i : Fin n, a (seqColorVar n c i (col i)) = true :=
      fun i ↦ (halo i).choose_spec
    refine ⟨col, ?_⟩
    rintro ⟨r, x, d, hd, hx, hxd, h1, h2⟩
    let d' : ℕ := if p = 0 then 1 else d
    have hd'_pos : 1 ≤ d' := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp [d']
      · simp [d', hp0, hd]
    have hd'_pow : d' ^ p = d ^ p := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp [d']
      · simp [d', hp0]
    have hd'_lt : d' < n := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp only [d', ↓reduceIte]
        simp only [pow_zero] at hxd
        omega
      · have hdp : d ≤ d ^ p := Nat.le_self_pow hp0 d
        simp only [d', hp0, ↓reduceIte]
        omega
    have hxd' : x + d' ^ p < n := hd'_pow ▸ hxd
    have hcl_mem : powDiffForbidClause p n c ⟨x, hx⟩ d' hxd' r ∈ powDiffCnf p n c := by
      simp only [powDiffCnf, List.mem_append, powDiffForbidClauses, List.mem_flatMap,
        List.mem_finRange, List.mem_range]
      refine Or.inr ⟨⟨x, hx⟩, trivial, d', hd'_lt, ?_⟩
      simp only [hd'_pos, ↓reduceIte, hxd', ↓reduceDIte]
      exact List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩
    obtain ⟨l, hl, heval⟩ := evalClause_eq_true_iff.mp (ha _ hcl_mem)
    have ha1 : a (seqColorVar n c ⟨x, hx⟩ r) = true := h1 ▸ hcol_spec ⟨x, hx⟩
    have ha2 : a (seqColorVar n c ⟨x + d' ^ p, hxd'⟩ r) = true := by
      have hfin : (⟨x + d' ^ p, hxd'⟩ : Fin n) = ⟨x + d ^ p, hxd⟩ :=
        Fin.ext (by simp [hd'_pow])
      rw [hfin]
      exact h2 ▸ hcol_spec ⟨x + d ^ p, hxd⟩
    simp only [powDiffForbidClause, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [ha1, ha2] at heval
  · rintro ⟨col, hno⟩
    let a : Fin (n * c) → Bool := fun v ↦
      let p := finProdFinEquiv.symm v
      decide (col p.1 = p.2)
    have ha_var : ∀ (i : Fin n) (r : Fin c),
        a (seqColorVar n c i r) = decide (col i = r) := by
      intro i r
      dsimp only [a, seqColorVar]
      rw [finProdFinEquiv.symm_apply_apply]
    refine ⟨a, fun C hC ↦ ?_⟩
    rw [evalClause_eq_true_iff]
    simp only [powDiffCnf, List.mem_append, powDiffAtLeastOneClauses, powDiffAtMostOneClauses,
      powDiffForbidClauses, List.mem_flatMap, List.mem_map, List.mem_filterMap,
      List.mem_finRange, List.mem_range] at hC
    rcases hC with (⟨i, _, rfl⟩ | ⟨i, _, col₁, _, col₂, _, hC⟩) | ⟨a', _, d, _, hC⟩
    · refine ⟨Literal.mk (seqColorVar n c i (col i)) true, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨col i, Finset.mem_univ _, rfl⟩
      · simp [ha_var]
    · split_ifs at hC with hlt
      obtain rfl := Option.some.inj hC
      by_cases hc1 : col i = col₁
      · refine ⟨Literal.mk (seqColorVar n c i col₂) false, by simp [powDiffAtMostOneClause], ?_⟩
        have hne : col₁ ≠ col₂ := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
        simp [ha_var, hc1, hne]
      · refine ⟨Literal.mk (seqColorVar n c i col₁) false, by simp [powDiffAtMostOneClause], ?_⟩
        simp [ha_var, hc1]
    · split_ifs at hC with hd had
      · rw [List.mem_map] at hC
        rcases hC with ⟨r, _, rfl⟩
        by_cases hc1 : col a' = r
        · by_cases hc2 : col ⟨a'.1 + d ^ p, had⟩ = r
          · exact absurd ⟨r, a'.1, d, hd, a'.2, had, hc1, hc2⟩ hno
          · refine ⟨Literal.mk (seqColorVar n c ⟨a'.1 + d ^ p, had⟩ r) false,
              by simp [powDiffForbidClause], by simp [ha_var, hc2]⟩
        · refine ⟨Literal.mk (seqColorVar n c a' r) false,
            by simp [powDiffForbidClause], by simp [ha_var, hc1]⟩
      all_goals cases hC

/-- Unsatisfiability of `powDiffCnf p n c` characterizes `vanDerPow p c ≤ n`. -/
theorem vanDerPow_le_iff_not_powDiffCnf_satisfiable {p c n : ℕ} (hp : 1 ≤ p) (hc : 1 ≤ c) :
    vanDerPow p c ≤ n ↔ ¬ IsCNFSatisfiable (powDiffCnf p n c) := by
  rw [vanDerPow_le_iff hp hc, powDiffCnf_satisfiable_iff, not_exists]
  simp only [not_not, IsPowDiffRamsey]

/-! ### 2. Exact base case $R_1(VS) = 2$ (Table 3, `c = 1`) -/

/-- For `c = 1`, `[1]` avoids square differences trivially (`1 + d ^ 2 ≥ 2 > 1`). -/
theorem not_isPowDiffRamsey_two_one_one : ¬ IsPowDiffRamsey 2 1 1 := by
  intro h
  obtain ⟨_, _, d, hd, _, had, _⟩ := h fun _ ↦ 0
  have hd2 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
  omega

/-- Every `1`-coloring of `[2]` has a monochromatic square difference (`0` and `0 + 1 ^ 2 = 1`). -/
theorem isPowDiffRamsey_two_two_one : IsPowDiffRamsey 2 2 1 := fun col ↦
  ⟨col 0, 0, 1, le_rfl, by omega, by omega, rfl, Subsingleton.elim _ _⟩

/-- **Table 3 (`c = 1`)**: Exact evaluation $R_1(VS) = 2$. -/
@[simp] theorem vanDerSquare_one_eq_two : vanDerSquare 1 = 2 := by
  apply le_antisymm
  · exact (vanDerPow_le_iff (by omega) (by omega)).mpr isPowDiffRamsey_two_two_one
  · have h1 : 1 < vanDerSquare 1 :=
      (lt_vanDerPow_iff (by omega) (by omega)).mpr not_isPowDiffRamsey_two_one_one
    omega

/-! ### 3. Word-packed sequence verifier and computational lower bounds -/

/-- Extract the `idx`-th `width`-bit entry from a list of `chunkLen`-entry `ℕ` words. -/
def packedSeqRaw (words : List ℕ) (chunkLen width idx : ℕ) : ℕ :=
  ((words.getD (idx / chunkLen) 0) >>> (width * (idx % chunkLen))) &&& ((1 <<< width) - 1)

private def checkPackedCell (p n c dMax width : ℕ) (words : List ℕ)
    (chunkLen i : ℕ) : Bool :=
  if i < n then
    let ci := packedSeqRaw words chunkLen width i
    (ci < c) &&
      (List.range dMax).all fun d0 ↦
        let d := d0 + 1
        if i + d ^ p < n then
          packedSeqRaw words chunkLen width (i + d ^ p) != ci
        else true
  else true

private lemma checkPackedCell_of_chunks {p n c dMax width chunkLen step numChunks : ℕ}
    {words : List ℕ} (hle : n ≤ numChunks * step) (hstep : 0 < step)
    (hchunks : ∀ k : Fin numChunks,
      (List.range step).all
        (fun j ↦ checkPackedCell p n c dMax width words chunkLen (k.1 * step + j)) = true) :
    ∀ i < n, checkPackedCell p n c dMax width words chunkLen i = true := by
  intro i hi
  have hle' : n ≤ step * numChunks := by simpa [Nat.mul_comm] using hle
  have hk : i / step < numChunks := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hi hle')
  have hj : i % step < step := Nat.mod_lt i hstep
  have hrow := hchunks ⟨i / step, hk⟩
  rw [List.all_eq_true] at hrow
  have hmem := hrow (i % step) (List.mem_range.mpr hj)
  rwa [mul_comm (i / step) step, Nat.div_add_mod] at hmem

private lemma packedSeqRaw_lt_of_check {p n c dMax width chunkLen : ℕ} {words : List ℕ}
    (hcheck : ∀ i < n, checkPackedCell p n c dMax width words chunkLen i = true)
    {i : ℕ} (hi : i < n) :
    packedSeqRaw words chunkLen width i < c := by
  have hi' := hcheck i hi
  simp only [checkPackedCell, hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hi'
  exact hi'.1

private lemma not_hasMonoPowDiff_of_check {p n c dMax width chunkLen : ℕ}
    {words : List ℕ} {col : Fin n → Fin c}
    (hcol : ∀ i : Fin n, (col i).1 = packedSeqRaw words chunkLen width i.1)
    (hdmax : n ≤ (dMax + 1) ^ p)
    (hcheck : ∀ i < n, checkPackedCell p n c dMax width words chunkLen i = true) :
    ¬ HasMonoPowDiff p n col := by
  rintro ⟨r, a, d, hd, ha, had, h1, h2⟩
  have hcell := hcheck a ha
  simp only [checkPackedCell, ha, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at hcell
  have hd_le : d ≤ dMax := by
    by_contra! hgt
    have hpow : (dMax + 1) ^ p ≤ d ^ p := Nat.pow_le_pow_left hgt p
    omega
  have hstep := hcell.2 (d - 1) (by omega)
  have hd1 : d - 1 + 1 = d := by omega
  simp only [hd1, had, ↓reduceIte, bne_iff_ne, ne_eq] at hstep
  have hv1 : packedSeqRaw words chunkLen width a = r.1 := by
    rw [← hcol ⟨a, ha⟩]; exact congrArg Fin.val h1
  have hv2 : packedSeqRaw words chunkLen width (a + d ^ p) = r.1 := by
    rw [← hcol ⟨a + d ^ p, had⟩]; exact congrArg Fin.val h2
  exact hstep (hv2.trans hv1.symm)

/-! #### 3a. Van der Square lower bounds ($R_3(VS) > 28$, $R_4(VS) > 57$, ...) -/

/-- Packed `2`-bit words encoding a square-difference-free `3`-coloring of `[28]`. -/
def vsThreeSeq28Words : List ℕ := [0x48912449926489]

private theorem check_vsThreeSeq28 :
    ∀ i < 28, checkPackedCell 2 28 3 5 2 vsThreeSeq28Words 28 i = true :=
  checkPackedCell_of_chunks (numChunks := 1) (step := 28) (by omega) (by omega)
    fun k ↦ by fin_cases k; decide

/-- Every entry of `vsThreeSeq28Words` on `Fin 28` is strictly below `3`. -/
theorem vsThreeSeq28Raw_lt {i : ℕ} (hi : i < 28) :
    packedSeqRaw vsThreeSeq28Words 28 2 i < 3 :=
  packedSeqRaw_lt_of_check check_vsThreeSeq28 hi

/-- Square-difference-free `3`-coloring of `Fin 28`. -/
def vsThreeSeq28 (i : Fin 28) : Fin 3 :=
  ⟨packedSeqRaw vsThreeSeq28Words 28 2 i.1, vsThreeSeq28Raw_lt i.2⟩

/-- `vsThreeSeq28` avoids monochromatic square differences on `Fin 28`. -/
theorem not_hasMonoPowDiff_vsThreeSeq28 : ¬ HasMonoPowDiff 2 28 vsThreeSeq28 :=
  not_hasMonoPowDiff_of_check (fun _ ↦ rfl) (by decide) check_vsThreeSeq28

/-- Lower bound `28 < R_3(VS)` (`29 ≤ R_3(VS)`). -/
theorem twentyEight_lt_vanDerSquare_three : 28 < vanDerSquare 3 :=
  (lt_vanDerPow_iff (by omega) (by omega)).mpr fun h ↦
    not_hasMonoPowDiff_vsThreeSeq28 (h vsThreeSeq28)

/-- `powDiffCnf 2 28 3` is satisfiable. -/
theorem powDiffCnf_two_28_three_satisfiable : IsCNFSatisfiable (powDiffCnf 2 28 3) :=
  (powDiffCnf_satisfiable_iff 2 28 3).mpr ⟨vsThreeSeq28, not_hasMonoPowDiff_vsThreeSeq28⟩

/-- Packed `2`-bit words (`30` entries/word) encoding a square-difference-free `4`-coloring of
`[57]`. -/
def vsFourSeq57Words : List ℕ := [0x9224c9336cdb72d, 0x349d364d9b26c8]

private theorem check_vsFourSeq57 :
    ∀ i < 57, checkPackedCell 2 57 4 7 2 vsFourSeq57Words 30 i = true :=
  checkPackedCell_of_chunks (numChunks := 2) (step := 30) (by omega) (by omega)
    fun k ↦ by fin_cases k <;> decide

/-- Every entry of `vsFourSeq57Words` on `Fin 57` is strictly below `4`. -/
theorem vsFourSeq57Raw_lt {i : ℕ} (hi : i < 57) :
    packedSeqRaw vsFourSeq57Words 30 2 i < 4 :=
  packedSeqRaw_lt_of_check check_vsFourSeq57 hi

/-- Square-difference-free `4`-coloring of `Fin 57`. -/
def vsFourSeq57 (i : Fin 57) : Fin 4 :=
  ⟨packedSeqRaw vsFourSeq57Words 30 2 i.1, vsFourSeq57Raw_lt i.2⟩

/-- `vsFourSeq57` avoids monochromatic square differences on `Fin 57`. -/
theorem not_hasMonoPowDiff_vsFourSeq57 : ¬ HasMonoPowDiff 2 57 vsFourSeq57 :=
  not_hasMonoPowDiff_of_check (fun _ ↦ rfl) (by decide) check_vsFourSeq57

/-- Lower bound `57 < R_4(VS)` (`58 ≤ R_4(VS)`). -/
theorem fiftySeven_lt_vanDerSquare_four : 57 < vanDerSquare 4 :=
  (lt_vanDerPow_iff (by omega) (by omega)).mpr fun h ↦
    not_hasMonoPowDiff_vsFourSeq57 (h vsFourSeq57)

/-- `powDiffCnf 2 57 4` is satisfiable. -/
theorem powDiffCnf_two_57_four_satisfiable : IsCNFSatisfiable (powDiffCnf 2 57 4) :=
  (powDiffCnf_satisfiable_iff 2 57 4).mpr ⟨vsFourSeq57, not_hasMonoPowDiff_vsFourSeq57⟩

/-- Packed `3`-bit words (`20` entries/word) encoding a square-difference-free `5`-coloring of
`[180]`. -/
def vsFiveSeq180Words : List ℕ := [
  0x65111c44310c2e3, 0x1114e3288822298, 0xca21888a619443, 0x622298651104453,
  0x6194431114c3288, 0x1044530ca22088a, 0x4c42888e2298851, 0x22088a619444111,
  0x8847130c44530ca
]

private theorem check_vsFiveSeq180 :
    ∀ i < 180, checkPackedCell 2 180 5 13 3 vsFiveSeq180Words 20 i = true :=
  checkPackedCell_of_chunks (numChunks := 10) (step := 18) (by omega) (by omega)
    fun k ↦ by fin_cases k <;> decide

/-- Every entry of `vsFiveSeq180Words` on `Fin 180` is strictly below `5`. -/
theorem vsFiveSeq180Raw_lt {i : ℕ} (hi : i < 180) :
    packedSeqRaw vsFiveSeq180Words 20 3 i < 5 :=
  packedSeqRaw_lt_of_check check_vsFiveSeq180 hi

/-- Square-difference-free `5`-coloring of `Fin 180`. -/
def vsFiveSeq180 (i : Fin 180) : Fin 5 :=
  ⟨packedSeqRaw vsFiveSeq180Words 20 3 i.1, vsFiveSeq180Raw_lt i.2⟩

/-- `vsFiveSeq180` avoids monochromatic square differences on `Fin 180`. -/
theorem not_hasMonoPowDiff_vsFiveSeq180 : ¬ HasMonoPowDiff 2 180 vsFiveSeq180 :=
  not_hasMonoPowDiff_of_check (fun _ ↦ rfl) (by decide) check_vsFiveSeq180

/-- **Table 3 (`c = 5`) & Abstract**: Computational lower bound $R_5(VS) > 180$. -/
theorem vanDerSquare_five_gt_180 : 180 < vanDerSquare 5 :=
  (lt_vanDerPow_iff (by omega) (by omega)).mpr fun h ↦
    not_hasMonoPowDiff_vsFiveSeq180 (h vsFiveSeq180)

/-- Packed `3`-bit words (`20` entries/word) encoding a square-difference-free `6`-coloring of
`[333]`. -/
def vsSixSeq333Words : List ℕ := [
  0xaca76186c29d961, 0x42b1058104c5650, 0x50d3594d470a161, 0x42c2c2623285863,
  0xaca763850a8d160, 0x42b118a114cc650, 0xb0c3594ec70a161, 0x22c0c5623285853,
  0xaca763850b0a150, 0x42b11942c31a651, 0xb1c285468b02161, 0x2c508a763285653,
  0xaca763850b0a158, 0x42b11942c29d861, 0xb1c285850a81160, 0x2cd1618d328d853,
  0x3810b0a158
]

private theorem check_vsSixSeq333 :
    ∀ i < 333, checkPackedCell 2 333 6 18 3 vsSixSeq333Words 20 i = true :=
  checkPackedCell_of_chunks (numChunks := 28) (step := 12) (by omega) (by omega)
    fun k ↦ by fin_cases k <;> decide

/-- Every entry of `vsSixSeq333Words` on `Fin 333` is strictly below `6`. -/
theorem vsSixSeq333Raw_lt {i : ℕ} (hi : i < 333) :
    packedSeqRaw vsSixSeq333Words 20 3 i < 6 :=
  packedSeqRaw_lt_of_check check_vsSixSeq333 hi

/-- Square-difference-free `6`-coloring of `Fin 333`. -/
def vsSixSeq333 (i : Fin 333) : Fin 6 :=
  ⟨packedSeqRaw vsSixSeq333Words 20 3 i.1, vsSixSeq333Raw_lt i.2⟩

/-- `vsSixSeq333` avoids monochromatic square differences on `Fin 333`. -/
theorem not_hasMonoPowDiff_vsSixSeq333 : ¬ HasMonoPowDiff 2 333 vsSixSeq333 :=
  not_hasMonoPowDiff_of_check (fun _ ↦ rfl) (by decide) check_vsSixSeq333

/-- **Table 3 (`c = 6`) & Abstract**: Computational lower bound $R_6(VS) > 333$. -/
theorem vanDerSquare_six_gt_333 : 333 < vanDerSquare 6 :=
  (lt_vanDerPow_iff (by omega) (by omega)).mpr fun h ↦
    not_hasMonoPowDiff_vsSixSeq333 (h vsSixSeq333)

/-! #### 3b. Van der Cube lower bounds ($R_2(VC) > 8$ and $R_3(VC) > 521$) -/

/-- Packed `1`-bit word encoding the alternating cube-difference-free `2`-coloring of `[8]`. -/
def vcTwoSeq8Words : List ℕ := [0xaa]

private theorem check_vcTwoSeq8 :
    ∀ i < 8, checkPackedCell 3 8 2 1 1 vcTwoSeq8Words 8 i = true :=
  checkPackedCell_of_chunks (numChunks := 1) (step := 8) (by omega) (by omega)
    fun k ↦ by fin_cases k; decide

/-- Every entry of `vcTwoSeq8Words` on `Fin 8` is strictly below `2`. -/
theorem vcTwoSeq8Raw_lt {i : ℕ} (hi : i < 8) :
    packedSeqRaw vcTwoSeq8Words 8 1 i < 2 :=
  packedSeqRaw_lt_of_check check_vcTwoSeq8 hi

/-- Cube-difference-free alternating `2`-coloring of `Fin 8`. -/
def vcTwoSeq8 (i : Fin 8) : Fin 2 :=
  ⟨packedSeqRaw vcTwoSeq8Words 8 1 i.1, vcTwoSeq8Raw_lt i.2⟩

/-- `vcTwoSeq8` avoids monochromatic cube differences on `Fin 8`. -/
theorem not_hasMonoPowDiff_vcTwoSeq8 : ¬ HasMonoPowDiff 3 8 vcTwoSeq8 :=
  not_hasMonoPowDiff_of_check (fun _ ↦ rfl) (by decide) check_vcTwoSeq8

/-- Lower bound `8 < R_2(VC)` (`9 ≤ R_2(VC)`). -/
theorem eight_lt_vanDerCube_two : 8 < vanDerCube 2 :=
  (lt_vanDerPow_iff (by omega) (by omega)).mpr fun h ↦
    not_hasMonoPowDiff_vcTwoSeq8 (h vcTwoSeq8)

/-- Packed `2`-bit words (`30` entries/word) encoding a cube-difference-free `3`-coloring of
`[521]`. -/
def vcThreeSeq521Words : List ℕ := [
  0x448912248992644, 0x644991224499926, 0x126449122489912, 0x122648992264991,
  0x991244891226489, 0x489122488922644, 0x649912644891264, 0x264491224899922,
  0x226489922649911, 0x992644912264899, 0x891224889226648, 0x499126448922644,
  0x644911244899226, 0x264891224489912, 0x926449122244892, 0x912644992266489,
  0x899264489122449, 0x91224
]

private theorem check_vcThreeSeq521 :
    ∀ i < 521, checkPackedCell 3 521 3 8 2 vcThreeSeq521Words 30 i = true :=
  checkPackedCell_of_chunks (numChunks := 21) (step := 25) (by omega) (by omega)
    fun k ↦ by fin_cases k <;> decide

/-- Every entry of `vcThreeSeq521Words` on `Fin 521` is strictly below `3`. -/
theorem vcThreeSeq521Raw_lt {i : ℕ} (hi : i < 521) :
    packedSeqRaw vcThreeSeq521Words 30 2 i < 3 :=
  packedSeqRaw_lt_of_check check_vcThreeSeq521 hi

/-- Cube-difference-free `3`-coloring of `Fin 521`. -/
def vcThreeSeq521 (i : Fin 521) : Fin 3 :=
  ⟨packedSeqRaw vcThreeSeq521Words 30 2 i.1, vcThreeSeq521Raw_lt i.2⟩

/-- `vcThreeSeq521` avoids monochromatic cube differences on `Fin 521`. -/
theorem not_hasMonoPowDiff_vcThreeSeq521 : ¬ HasMonoPowDiff 3 521 vcThreeSeq521 :=
  not_hasMonoPowDiff_of_check (fun _ ↦ rfl) (by decide) check_vcThreeSeq521

/-- **Section 5 & Abstract**: Computational lower bound $R_3(VC) > 521$. -/
theorem vanDerCube_three_gt_521 : 521 < vanDerCube 3 :=
  (lt_vanDerPow_iff (by omega) (by omega)).mpr fun h ↦
    not_hasMonoPowDiff_vcThreeSeq521 (h vcThreeSeq521)

end Papers.arxiv_2312_01159

end
