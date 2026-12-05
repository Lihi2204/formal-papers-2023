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

public import «Papers».arxiv_2312_01159.«PolyVanDerWaerdenSat»

import Mathlib.Logic.Equiv.Basic

/-!
# Bitmask Refutation Checker and Exact Evaluations $R_2(VC) = 9$, $R_3(VS) = 29$

This module develops the bitmask domain propagation and binary-branching UNSAT refutation checker
used for the exact van der Square evaluations in Section 5 of *"On SAT Solvers and Ramsey-type
Numbers"* (`arXiv:2312.01159`, `ramseysat.tex`), together with the exact evaluations $R_2(VC) = 9$
and $R_3(VS) = 29$:

1. **Exact van der Cube Number $R_2(VC) = 9$**: Proved via alternating parity forcing on `[9]`
   (`isPowDiffRamsey_three_nine_two`, `vanDerCube_two_eq_nine`, Section 5 line 245).
2. **Verified Bitmask Propagation and Binary-Branching Refutation Checker**: We formalize bitmask
   domain satisfaction (`DomSat`), hint-guided square-neighbor elimination (`clearSqList`,
   `applyHints`), cell restriction (`restrictCell`), and refutation certificates (`RefuteTree`,
   `checkRefuteFast`), proving soundness (`checkRefuteFast_unsat`) under standard Lean axioms.
3. **Exact van der Square Number $R_3(VS) = 29$**: Combining the verified lower bound
   `twentyEight_lt_vanDerSquare_three` with symmetry breaking (`exists_perm_three_colors`) and the
   refutation certificate `vs29Tree` yields $R_3(VS) = 29$ (`vanDerSquare_three_eq_29`, Table 3
   `c = 3`).

## Main declarations

- `Papers.«arxiv-2312.01159».isPowDiffRamsey_three_nine_two`,
  `Papers.«arxiv-2312.01159».vanDerCube_two_eq_nine`: exact evaluation $R_2(VC) = 9$.
- `Papers.«arxiv-2312.01159».DomSat`, `Papers.«arxiv-2312.01159».RefuteTree`,
  `Papers.«arxiv-2312.01159».clearBitNat`, `Papers.«arxiv-2312.01159».clearSqList`,
  `Papers.«arxiv-2312.01159».applyHints`, `Papers.«arxiv-2312.01159».restrictCell`,
  `Papers.«arxiv-2312.01159».checkRefuteFast`, `Papers.«arxiv-2312.01159».checkRefuteFast_unsat`:
  bitmask domain propagation and binary-branching UNSAT certificate verifier.
- `Papers.«arxiv-2312.01159».exists_perm_three_colors`: symmetry breaking for three colors.
- `Papers.«arxiv-2312.01159».isPowDiffRamsey_two_29_three`,
  `Papers.«arxiv-2312.01159».vanDerSquare_three_eq_29`: exact evaluation $R_3(VS) = 29$.
- `Papers.«arxiv-2312.01159».vs58InitDom`: initial seeded domain bitmask for `R_4(VS) ≤ 58`.

## Source correspondence

Formalizes exact evaluations from Section 5 of `ramseysat.tex`
(`arXiv:2312.01159`):
- $R_2(VC) = 9$ (`ramseysat.tex`, line 245): `Papers.«arxiv-2312.01159».vanDerCube_two_eq_nine`.
- Table 3 `c = 3` ($R_3(VS) = 29$, `ramseysat.tex`, lines 237–241):
  `Papers.«arxiv-2312.01159».isPowDiffRamsey_two_29_three`,
  `Papers.«arxiv-2312.01159».vanDerSquare_three_eq_29`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01159

/-! ### 1. Exact value $R_2(VC) = 9$ (Section 5, line 245) -/

/-- Every `2`-coloring of `[9]` contains two monochromatic integers a cube apart (`1^3 = 1`
forces alternating parity along `0..8`, making `0` and `0 + 2^3 = 8` monochromatic). -/
theorem isPowDiffRamsey_three_nine_two : IsPowDiffRamsey 3 9 2 := by
  intro col
  by_contra hno
  have hstep : ∀ i : Fin 8, col ⟨i.1, by omega⟩ ≠ col ⟨i.1 + 1, by omega⟩ := fun i heq ↦
    hno ⟨col ⟨i.1, by omega⟩, i.1, 1, le_rfl, by omega, by omega, rfl, heq.symm⟩
  have h01 := hstep 0; have h12 := hstep 1; have h23 := hstep 2; have h34 := hstep 3
  have h45 := hstep 4; have h56 := hstep 5; have h67 := hstep 6; have h78 := hstep 7
  have h08 : col 0 = col 8 := by
    have v0 := (col 0).2; have v1 := (col 1).2; have v2 := (col 2).2
    have v3 := (col 3).2; have v4 := (col 4).2; have v5 := (col 5).2
    have v6 := (col 6).2; have v7 := (col 7).2; have v8 := (col 8).2
    have n01 : (col 0).1 ≠ (col 1).1 := fun h ↦ h01 (Fin.ext h)
    have n12 : (col 1).1 ≠ (col 2).1 := fun h ↦ h12 (Fin.ext h)
    have n23 : (col 2).1 ≠ (col 3).1 := fun h ↦ h23 (Fin.ext h)
    have n34 : (col 3).1 ≠ (col 4).1 := fun h ↦ h34 (Fin.ext h)
    have n45 : (col 4).1 ≠ (col 5).1 := fun h ↦ h45 (Fin.ext h)
    have n56 : (col 5).1 ≠ (col 6).1 := fun h ↦ h56 (Fin.ext h)
    have n67 : (col 6).1 ≠ (col 7).1 := fun h ↦ h67 (Fin.ext h)
    have n78 : (col 7).1 ≠ (col 8).1 := fun h ↦ h78 (Fin.ext h)
    exact Fin.ext (by omega)
  exact hno ⟨col 0, 0, 2, by omega, by omega, by omega, rfl, by simpa using h08.symm⟩

/-- **Section 5 (line 245)**: Exact evaluation $R_2(VC) = 9$. -/
@[simp] theorem vanDerCube_two_eq_nine : vanDerCube 2 = 9 := by
  apply le_antisymm
  · exact (vanDerPow_le_iff (by omega) (by omega)).mpr isPowDiffRamsey_three_nine_two
  · have h8 : 8 < vanDerCube 2 := eight_lt_vanDerCube_two
    omega

/-! ### 2. Bitmask domain propagation and binary-branching refutation verifier -/

/-- A coloring `col : Fin n → Fin c` satisfies bitmask domain `dom` if bit `c * i + col i`
is `true` for every position `i : Fin n`. -/
def DomSat (n c dom : ℕ) (col : Fin n → Fin c) : Prop :=
  ∀ i : Fin n, dom.testBit (c * i.1 + (col i).1) = true

/-- Definitional equality for `DomSat`. -/
theorem domSat_def (n c dom : ℕ) (col : Fin n → Fin c) :
    DomSat n c dom col = ∀ i : Fin n, dom.testBit (c * i.1 + (col i).1) = true := rfl

/-- Unfolding equivalence for `DomSat`. -/
@[simp, grind =] theorem domSat_iff {n c dom : ℕ} {col : Fin n → Fin c} :
    DomSat n c dom col ↔ ∀ i : Fin n, dom.testBit (c * i.1 + (col i).1) = true := Iff.rfl

/-- Clear bit `k` in natural number bitmask `x`. -/
def clearBitNat (k x : ℕ) : ℕ :=
  x ^^^ (x &&& (1 <<< k))

private theorem testBit_clearBitNat {k x j : ℕ} :
    (clearBitNat k x).testBit j = (decide (j ≠ k) && x.testBit j) := by
  simp only [clearBitNat, Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_two_pow]
  by_cases heq : k = j
  · subst heq
    cases x.testBit k <;> simp
  · have hne : j ≠ k := Ne.symm heq
    simp [heq, hne]

private theorem domSat_clearCellBit {n c j r dom : ℕ} {col : Fin n → Fin c}
    (hr : r < c) (hsat : DomSat n c dom col) (hne : ∀ hj : j < n, (col ⟨j, hj⟩).1 ≠ r) :
    DomSat n c (clearBitNat (c * j + r) dom) col := by
  intro i
  rw [testBit_clearBitNat, hsat i, Bool.and_true, decide_eq_true_eq]
  intro heq
  have hi_eq : i.1 = j := by
    by_contra hne_ij
    have hc1 := (col i).2
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · have hm := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hm
      omega
    · have hm := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hm
      omega
  have hj : j < n := hi_eq ▸ i.2
  have hcol_eq : (col ⟨j, hj⟩).1 = r := by
    have hi_fin : (⟨j, hj⟩ : Fin n) = i := Fin.ext hi_eq.symm
    rw [hi_fin]
    rw [hi_eq] at heq
    omega
  exact hne hj hcol_eq

/-- Eliminate color `r` from square-distance neighbors `i ± d ^ 2` for `d ∈ ds`. -/
def clearSqList (n c i r : ℕ) : List ℕ → ℕ → ℕ
  | [], dom => dom
  | d :: ds, dom =>
    let dom₁ := if i + d ^ 2 < n then clearBitNat (c * (i + d ^ 2) + r) dom else dom
    let dom₂ := if d ^ 2 ≤ i then clearBitNat (c * (i - d ^ 2) + r) dom₁ else dom₁
    if dom₂ == 0 then clearSqList n c i r ds 0 else clearSqList n c i r ds dom₂

private theorem domSat_clearSqList {n c i r : ℕ} {ds : List ℕ} {dom : ℕ} {col : Fin n → Fin c}
    (hno : ¬ HasMonoPowDiff 2 n col) (hds : ∀ d ∈ ds, 1 ≤ d)
    (hi : i < n) (hcoli : (col ⟨i, hi⟩).1 = r) (hsat : DomSat n c dom col) :
    DomSat n c (clearSqList n c i r ds dom) col := by
  have hr : r < c := hcoli ▸ (col ⟨i, hi⟩).2
  induction ds generalizing dom with
  | nil => exact hsat
  | cons d ds ih =>
    have hd1 : 1 ≤ d := hds d (List.mem_cons_self ..)
    have hds' : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' ↦ hds d' (List.mem_cons_of_mem d hd')
    dsimp only [clearSqList]
    set dom₁ := if i + d ^ 2 < n then clearBitNat (c * (i + d ^ 2) + r) dom else dom
    have hsat₁ : DomSat n c dom₁ col := by
      dsimp only [dom₁]
      split_ifs with had
      · apply domSat_clearCellBit hr hsat
        intro _ heq
        apply hno ⟨col ⟨i, hi⟩, i, d, hd1, hi, had, rfl, ?_⟩
        ext
        exact heq.trans hcoli.symm
      · exact hsat
    set dom₂ := if d ^ 2 ≤ i then clearBitNat (c * (i - d ^ 2) + r) dom₁ else dom₁
    have hsat₂ : DomSat n c dom₂ col := by
      dsimp only [dom₂]
      split_ifs with hsub
      · apply domSat_clearCellBit hr hsat₁
        intro hlt heq
        have hplus : i - d ^ 2 + d ^ 2 = i := Nat.sub_add_cancel hsub
        apply hno ⟨col ⟨i - d ^ 2, hlt⟩, i - d ^ 2, d, hd1, hlt, by omega, rfl, ?_⟩
        ext
        have hfin : (⟨i - d ^ 2 + d ^ 2, by omega⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext hplus
        rw [hfin]
        exact hcoli.trans heq.symm
      · exact hsat₁
    split_ifs with hz
    · rw [eq_of_beq hz] at hsat₂
      exact ih hds' hsat₂
    · exact ih hds' hsat₂

/-- Apply hint-guided singleton propagation steps `(i, r)` over offset list `ds`. -/
def applyHints (n c : ℕ) (ds : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], dom => dom
  | (i, r) :: hs, dom =>
    let dom' :=
      if (i < n) && (r < c) && (((dom >>> (c * i)) &&& ((1 <<< c) - 1)) == (1 <<< r)) then
        clearSqList n c i r ds dom
      else dom
    if dom' == 0 then applyHints n c ds hs 0 else applyHints n c ds hs dom'

/-- Soundness of `applyHints`: if every offset in `ds` is positive and `col` avoids square
differences, `applyHints` preserves `DomSat`. -/
theorem domSat_applyHints {n c : ℕ} {ds : List ℕ} {hs : List (ℕ × ℕ)} {dom : ℕ}
    {col : Fin n → Fin c} (hno : ¬ HasMonoPowDiff 2 n col) (hds : ∀ d ∈ ds, 1 ≤ d)
    (hsat : DomSat n c dom col) :
    DomSat n c (applyHints n c ds hs dom) col := by
  induction hs generalizing dom with
  | nil => exact hsat
  | cons p hs ih =>
    rcases p with ⟨i, r⟩
    dsimp only [applyHints]
    set dom' :=
      if (i < n) && (r < c) && (((dom >>> (c * i)) &&& ((1 <<< c) - 1)) == (1 <<< r)) then
        clearSqList n c i r ds dom
      else dom
    have hsat' : DomSat n c dom' col := by
      dsimp only [dom']
      split_ifs with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hi, _⟩, hm⟩
        apply domSat_clearSqList hno hds hi _ hsat
        have hbit : dom.testBit (c * i + (col ⟨i, hi⟩).1) = true := hsat ⟨i, hi⟩
        have htb := congrArg (fun x ↦ x.testBit (col ⟨i, hi⟩).1) hm
        simp only [Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, hbit, Bool.true_and,
          Nat.testBit_two_pow_sub_one, decide_eq_true (col ⟨i, hi⟩).2,
          Nat.testBit_two_pow] at htb
        rw [eq_comm, decide_eq_true_eq] at htb
        exact htb.symm
      · exact hsat
    split_ifs with hz
    · rw [eq_of_beq hz] at hsat'
      exact ih hsat'
    · exact ih hsat'

/-- Restrict cell `idx` in `dom` to color `r` (keeping only bit `r` in slice `idx`). -/
def restrictCell (c idx r dom : ℕ) : ℕ :=
  let full := (1 <<< c) - 1
  (dom ^^^ (dom &&& (full <<< (c * idx)))) ||| (dom &&& (1 <<< (c * idx + r)))

/-- Soundness of `restrictCell`: restricting `idx` to `r` preserves `DomSat` when `col idx = r`. -/
theorem domSat_restrictCell {n c idx r dom : ℕ} {col : Fin n → Fin c}
    (hsat : DomSat n c dom col) (hidx : idx < n) (hcol : (col ⟨idx, hidx⟩).1 = r) :
    DomSat n c (restrictCell c idx r dom) col := by
  intro i
  simp only [restrictCell, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases hi_eq : i.1 = idx
  · have hfin : i = ⟨idx, hidx⟩ := Fin.ext hi_eq
    have hci : (col i).1 = r := hfin ▸ hcol
    have hpos : c * i.1 + (col i).1 = c * idx + r := by rw [hi_eq, hci]
    rw [hsat i, hpos]
    simp
  · have hc1 := (col i).2
    have hbit_full : (decide (c * idx ≤ c * i.1 + (col i).1) &&
        decide (c * i.1 + (col i).1 - c * idx < c)) = false := by
      rcases lt_or_gt_of_ne hi_eq with hlt | hgt
      · have hm := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hm
        have hlt' : ¬ (c * idx ≤ c * i.1 + (col i).1) := by omega
        simp [hlt']
      · have hm := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_succ] at hm
        have hnotlt : ¬ (c * i.1 + (col i).1 - c * idx < c) := by omega
        simp [hnotlt]
    rw [hsat i, hbit_full]
    simp

/-- Soundness of two-way color branching: if the active color mask of cell `idx` is contained in
`{c₁, c₂}`, then `col` satisfies either `restrictCell c idx c₁ dom` or
`restrictCell c idx c₂ dom`. -/
theorem domSat_branch_two {n c dom idx c₁ c₂ : ℕ} {col : Fin n → Fin c}
    (hsat : DomSat n c dom col) (hidx : idx < n)
    (hsub : ((((dom >>> (c * idx)) &&& ((1 <<< c) - 1)) ^^^
      (((dom >>> (c * idx)) &&& ((1 <<< c) - 1)) &&& ((1 <<< c₁) ||| (1 <<< c₂)))) == 0) =
      true) :
    DomSat n c (restrictCell c idx c₁ dom) col ∨
      DomSat n c (restrictCell c idx c₂ dom) col := by
  have hzero : (((dom >>> (c * idx)) &&& ((1 <<< c) - 1)) ^^^
      (((dom >>> (c * idx)) &&& ((1 <<< c) - 1)) &&& ((1 <<< c₁) ||| (1 <<< c₂)))) = 0 :=
    eq_of_beq hsub
  have hbit : dom.testBit (c * idx + (col ⟨idx, hidx⟩).1) = true := hsat ⟨idx, hidx⟩
  have htb := congrArg (fun x ↦ x.testBit (col ⟨idx, hidx⟩).1) hzero
  simp only [Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Nat.testBit_or, Nat.testBit_two_pow,
    Nat.zero_testBit, hbit, Bool.true_and, decide_eq_true (col ⟨idx, hidx⟩).2] at htb
  have hor : (col ⟨idx, hidx⟩).1 = c₁ ∨ (col ⟨idx, hidx⟩).1 = c₂ := by
    by_contra hneither
    push Not at hneither
    have hb1 : decide (c₁ = (col ⟨idx, hidx⟩).1) = false := decide_eq_false hneither.1.symm
    have hb2 : decide (c₂ = (col ⟨idx, hidx⟩).1) = false := decide_eq_false hneither.2.symm
    rw [hb1, hb2] at htb
    simp at htb
  rcases hor with heq1 | heq2
  · exact Or.inl (domSat_restrictCell hsat hidx heq1)
  · exact Or.inr (domSat_restrictCell hsat hidx heq2)

/-- Hint-guided binary-branching UNSAT refutation tree. -/
inductive RefuteTree where
  | dead (emptyIdx : ℕ)
  | prop (hints : List (ℕ × ℕ)) (next : RefuteTree)
  | branch (idx c₁ c₂ : ℕ) (left right : RefuteTree)
  deriving DecidableEq, Repr

/-- Verify that `tree` refutes bitmask `dom` using square offsets `ds`. -/
def checkRefuteFast (n c : ℕ) (ds : List ℕ) (dom : ℕ) : RefuteTree → Bool
  | .dead i => (i < n) && (((dom >>> (c * i)) &&& ((1 <<< c) - 1)) == 0)
  | .prop hs next => checkRefuteFast n c ds (applyHints n c ds hs dom) next
  | .branch idx c₁ c₂ left right =>
    (idx < n) && (c₁ < c) && (c₂ < c) &&
      ((((dom >>> (c * idx)) &&& ((1 <<< c) - 1)) ^^^
        (((dom >>> (c * idx)) &&& ((1 <<< c) - 1)) &&& ((1 <<< c₁) ||| (1 <<< c₂)))) == 0) &&
      checkRefuteFast n c ds (restrictCell c idx c₁ dom) left &&
      checkRefuteFast n c ds (restrictCell c idx c₂ dom) right

/-- Soundness of `checkRefuteFast`: if `checkRefuteFast n c ds dom tree = true` with positive
offsets `ds`, no square-difference-free coloring `col : Fin n → Fin c` can satisfy `dom`. -/
theorem checkRefuteFast_unsat {n c : ℕ} {ds : List ℕ} {dom : ℕ} {tree : RefuteTree}
    (hds : ∀ d ∈ ds, 1 ≤ d) (hcheck : checkRefuteFast n c ds dom tree = true)
    {col : Fin n → Fin c} (hno : ¬ HasMonoPowDiff 2 n col)
    (hsat : DomSat n c dom col) : False := by
  induction tree generalizing dom with
  | dead i =>
    simp only [checkRefuteFast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    rcases hcheck with ⟨hi, hzero⟩
    have hbit : dom.testBit (c * i + (col ⟨i, hi⟩).1) = true := hsat ⟨i, hi⟩
    have htb : ((dom >>> (c * i)) &&& ((1 <<< c) - 1)).testBit (col ⟨i, hi⟩).1 = false := by
      rw [hzero]; simp
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hbit, Bool.true_and, Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one, decide_eq_true (col ⟨i, hi⟩).2] at htb
    exact Bool.false_ne_true htb.symm
  | prop hs next ih =>
    simp only [checkRefuteFast] at hcheck
    exact ih hcheck (domSat_applyHints hno hds hsat)
  | branch idx c₁ c₂ left right ihl ihr =>
    simp only [checkRefuteFast, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨hidx, _⟩, _⟩, hsub⟩, hleft⟩, hright⟩
    have hsub' : ((((dom >>> (c * idx)) &&& ((1 <<< c) - 1)) ^^^
        (((dom >>> (c * idx)) &&& ((1 <<< c) - 1)) &&& ((1 <<< c₁) ||| (1 <<< c₂)))) == 0) =
        true := hsub
    rcases domSat_branch_two hsat hidx hsub' with hsat₁ | hsat₂
    · exact ihl hleft hsat₁
    · exact ihr hright hsat₂

/-! ### 3. Symmetry breaking and exact evaluation $R_3(VS) = 29$ -/

/-- Any three pairwise distinct colors `x₀, x₁, x₂ : Fin c` (`3 ≤ c`) can be mapped by a palette
permutation `σ : Equiv.Perm (Fin c)` to `0, 1, 2`. -/
theorem exists_perm_three_colors {c : ℕ} (hc : 3 ≤ c) {x₀ x₁ x₂ : Fin c}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    ∃ σ : Equiv.Perm (Fin c),
      σ x₀ = ⟨0, by omega⟩ ∧ σ x₁ = ⟨1, by omega⟩ ∧ σ x₂ = ⟨2, by omega⟩ := by
  let c0 : Fin c := ⟨0, by omega⟩
  let c1 : Fin c := ⟨1, by omega⟩
  let c2 : Fin c := ⟨2, by omega⟩
  let σ₀ : Equiv.Perm (Fin c) := Equiv.swap x₀ c0
  have hs0 : σ₀ x₀ = c0 := Equiv.swap_apply_left x₀ c0
  have hy1_ne0 : σ₀ x₁ ≠ c0 := by
    rw [← hs0]; exact σ₀.injective.ne h01.symm
  have hy2_ne0 : σ₀ x₂ ≠ c0 := by
    rw [← hs0]; exact σ₀.injective.ne h02.symm
  let σ₁ : Equiv.Perm (Fin c) := σ₀.trans (Equiv.swap (σ₀ x₁) c1)
  have hc01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; simp [c0, c1] at this
  have hs1_0 : σ₁ x₀ = c0 := by
    simp [σ₁, hs0, Equiv.swap_apply_of_ne_of_ne hy1_ne0.symm hc01]
  have hs1_1 : σ₁ x₁ = c1 := by
    simp [σ₁, Equiv.swap_apply_left]
  have hz2_ne0 : σ₁ x₂ ≠ c0 := by
    rw [← hs1_0]; exact σ₁.injective.ne h02.symm
  have hz2_ne1 : σ₁ x₂ ≠ c1 := by
    rw [← hs1_1]; exact σ₁.injective.ne h12.symm
  let σ₂ : Equiv.Perm (Fin c) := σ₁.trans (Equiv.swap (σ₁ x₂) c2)
  have hc02 : c0 ≠ c2 := by intro h; have := congrArg Fin.val h; simp [c0, c2] at this
  have hc12 : c1 ≠ c2 := by intro h; have := congrArg Fin.val h; simp [c1, c2] at this
  refine ⟨σ₂, ?_, ?_, ?_⟩
  · simpa [c0] using (by simp [σ₂, hs1_0, Equiv.swap_apply_of_ne_of_ne hz2_ne0.symm hc02] :
      σ₂ x₀ = c0)
  · simpa [c1] using (by simp [σ₂, hs1_1, Equiv.swap_apply_of_ne_of_ne hz2_ne1.symm hc12] :
      σ₂ x₁ = c1)
  · simpa [c2] using (by simp [σ₂, Equiv.swap_apply_left] : σ₂ x₂ = c2)

/-- Initial domain mask for `Fin 29 → Fin 3` with seeds `0 ↦ 0, 9 ↦ 1, 25 ↦ 2`. -/
def vs29InitDom : ℕ :=
  restrictCell 3 25 2 (restrictCell 3 9 1 (restrictCell 3 0 0 ((1 <<< (29 * 3)) - 1)))

/-- Hint-guided binary-branching UNSAT certificate for $R_3(VS) \le 29$. -/
def vs29Tree : RefuteTree :=
  .prop [(0, 0), (9, 1), (25, 2), (16, 1)]
    (.branch 10 0 2
      (.prop [(10, 0), (26, 1), (1, 2), (5, 0), (17, 0), (18, 2), (19, 1), (22, 0), (23, 2),
        (27, 0), (28, 2), (2, 1), (3, 0), (6, 2), (8, 2), (11, 2), (15, 0)] (.dead 7))
      (.prop [(10, 2), (1, 1), (26, 0), (17, 2), (18, 0), (19, 1), (2, 2), (3, 0), (7, 2),
        (8, 0), (12, 2), (27, 1), (11, 0), (20, 2)] (.dead 28)))

private theorem check_vs29Tree :
    checkRefuteFast 29 3 [1, 2, 3, 4, 5] vs29InitDom vs29Tree = true := by decide

/-- Every `3`-coloring of `[29]` contains a monochromatic square difference ($R_3(VS) \le 29$). -/
theorem isPowDiffRamsey_two_29_three : IsPowDiffRamsey 2 29 3 := by
  intro col
  by_contra hno
  have h09 : col 0 ≠ col 9 := fun heq ↦
    hno ⟨col 0, 0, 3, by omega, by omega, by omega, rfl, heq.symm⟩
  have h9_25 : col 9 ≠ col 25 := fun heq ↦
    hno ⟨col 9, 9, 4, by omega, by omega, by omega, rfl, heq.symm⟩
  have h0_25 : col 0 ≠ col 25 := fun heq ↦
    hno ⟨col 0, 0, 5, by omega, by omega, by omega, rfl, heq.symm⟩
  obtain ⟨σ, hs0, hs9, hs25⟩ := exists_perm_three_colors (by omega) h09 h0_25 h9_25
  have hno' : ¬ HasMonoPowDiff 2 29 (σ ∘ col) :=
    fun h ↦ hno (by simpa [Function.comp_def] using h.map_color σ.symm)
  have hsat : DomSat 29 3 vs29InitDom (σ ∘ col) := by
    refine domSat_restrictCell (domSat_restrictCell (domSat_restrictCell ?_ (by omega) ?_)
      (by omega) ?_) (by omega) ?_
    · intro i
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      have hmul := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt i.2)
      rw [Nat.mul_succ] at hmul
      rw [Nat.mul_comm 29 3]
      have hc := (σ (col i)).2
      omega
    · simpa using congrArg Fin.val hs0
    · simpa using congrArg Fin.val hs9
    · simpa using congrArg Fin.val hs25
  exact checkRefuteFast_unsat (by simp) check_vs29Tree hno' hsat

/-- **Table 3 (`c = 3`)**: Exact evaluation $R_3(VS) = 29$. -/
@[simp] theorem vanDerSquare_three_eq_29 : vanDerSquare 3 = 29 := by
  apply le_antisymm
  · exact (vanDerPow_le_iff (by omega) (by omega)).mpr isPowDiffRamsey_two_29_three
  · have h28 : 28 < vanDerSquare 3 := twentyEight_lt_vanDerSquare_three
    omega

/-- Initial domain mask for `Fin 58 → Fin 4` with seeds `29 ↦ 0, 38 ↦ 1, 54 ↦ 2`. -/
def vs58InitDom : ℕ :=
  restrictCell 4 54 2 (restrictCell 4 38 1 (restrictCell 4 29 0 ((1 <<< (58 * 4)) - 1)))

end Papers.arxiv_2312_01159

end
