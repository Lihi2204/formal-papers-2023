module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Deivid Vale, "Analyzing Innermost
   Runtime Complexity Through Tuple Interpretations", arXiv:2303.13256,
   https://arxiv.org/abs/2303.13256, DOI: https://doi.org/10.4204/EPTCS.376.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13256.RuntimeComplexity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Multi-Sort Benchmark TRSs and Runtime Complexity Witnesses (`arXiv:2303.13256`, §2–§4)

This module formalizes Examples 1, 2, and 4 (`ex:toy-trs`, `ex:int-constructors`,
`ex:int-def-symbols`, `main.tex:830–869`, `1289–1311`, `1719–1796`) of Liye Guo and Deivid Vale,
*"Analyzing Innermost Runtime Complexity Through Tuple Interpretations"* (`arXiv:2303.13256`,
EPTCS 376, pp. 34–48, 2023), together with an explicit non-degenerate intended-domain
non-vacuity witness for Lemma 8(i) (`irc_isBigO_log`), under standard Lean axioms.

## Main results

* `Papers.«arxiv-2303.13256».append_printed_typo_not_compatible` and
  `Papers.«arxiv-2303.13256».sum_printed_typo_not_compatible`: compiling counterexamples
  witnessing the two minor display typos in Example 4 (`max(q_m, q_m)` in `append` at
  `main.tex:1765` and the omitted `+ 1` in `sum` at `main.tex:1734`).
* `Papers.«arxiv-2303.13256».toyTRS_isCompatible` and
  `Papers.«arxiv-2303.13256».toyTRS_runtime_complexity_bounds`: compatibility across all 13
  two-sort (`nat`/`list`) rules of Example 1, linear `𝒪(n)` innermost runtime complexity bounds
  for `R_add`, `R_minus`, and `R_append`, and explicit quadratic `𝒪(n^2)` innermost runtime
  complexity bounds for `R_quot`, `R_sum`, `R_rev`, and the full 13-rule `toyTRS`.
* `Papers.«arxiv-2303.13256».nonvacuity_irc_isBigO_log`: non-degenerate joint-hypothesis witness
  for Lemma 8(i) (`irc_isBigO_log`).
-/

public section

namespace Papers.arxiv_2303_13256

open PaperLib

/-! ### Examples 1, 2, and 4: Two-sort `nat`/`list` TRS (`ex:toy-trs`, `ex:int-constructors`,
  `ex:int-def-symbols`) -/

/-- Sorts `nat` and `list` of Example 1 (`ex:toy-trs`, `main.tex:831`). -/
inductive ToySort : Type
  /-- Sort `nat` of unary natural numbers (`K[nat] = 1`). -/
  | nat
  /-- Sort `list` of lists of natural numbers (`K[list] = 2`: length and max element size). -/
  | list
  deriving DecidableEq

/-- Dimension assignment `K[nat] = 1`, `K[list] = 2` (`main.tex:1122, 1129, 1290`). -/
abbrev toyK : ToySort → ℕ
  | .nat => 1
  | .list => 2

theorem toyK_pos (ι : ToySort) : 1 ≤ toyK ι := by
  cases ι <;> decide

/-- Interpretation key `J_B(nat) = ℕ^1`, `J_B(list) = ℕ^2` (`main.tex:1290`). -/
abbrev toyKey : InterpKey.{0, 0} ToySort :=
  natTupleKey toyK toyK_pos

/-- Function symbols of Example 1 (`ex:toy-trs`, `main.tex:833–843`):
constructors `0`, `s`, `nil`, `cons`, and defined symbols `add`, `minus`, `quot`, `append`,
`sum`, `rev`. -/
inductive ToySym : Type
  /-- Constructor `0 : nat`. -/
  | zero
  /-- Constructor `s : nat ⇒ nat`. -/
  | suc
  /-- Constructor `nil : list`. -/
  | nil
  /-- Constructor `cons : nat ⇒ list ⇒ list`. -/
  | cons
  /-- Defined symbol `add : nat ⇒ nat ⇒ nat`. -/
  | add
  /-- Defined symbol `minus : nat ⇒ nat ⇒ nat`. -/
  | minus
  /-- Defined symbol `quot : nat ⇒ nat ⇒ nat`. -/
  | quot
  /-- Defined symbol `append : list ⇒ list ⇒ list`. -/
  | append
  /-- Defined symbol `sum : list ⇒ nat`. -/
  | sum
  /-- Defined symbol `rev : list ⇒ list`. -/
  | rev
  deriving DecidableEq

instance instFintypeToySym : Fintype ToySym where
  elems := {.zero, .suc, .nil, .cons, .add, .minus, .quot, .append, .sum, .rev}
  complete x := by cases x <;> simp

/-- Syntax signature for Example 1 (`main.tex:833–843`). -/
abbrev toySig : SyntaxSignature ToySort ToySym where
  arity
    | .zero => .base .nat
    | .suc => .arrow .nat (.base .nat)
    | .nil => .base .list
    | .cons => .arrow .nat (.arrow .list (.base .list))
    | .add => .arrow .nat (.arrow .nat (.base .nat))
    | .minus => .arrow .nat (.arrow .nat (.base .nat))
    | .quot => .arrow .nat (.arrow .nat (.base .nat))
    | .append => .arrow .list (.arrow .list (.base .list))
    | .sum => .arrow .list (.base .nat)
    | .rev => .arrow .list (.base .list)

section ToyRules

/-- `add x 0 → x` (`main.tex:845`). -/
abbrev ruleAddZero : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.app (.sym ToySym.add) (.var 0)) (.sym ToySym.zero)
  rhs := .var 0
  headSym := .add
  lhs_head := rfl
  vars_rhs_subset _ hv := Or.inl (Or.inr hv)

/-- `add x (s y) → s (add x y)` (`main.tex:847–848`). -/
abbrev ruleAddSuc : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.app (.sym ToySym.add) (.var 0)) (.app (.sym ToySym.suc) (.var 1))
  rhs := .app (.sym ToySym.suc) (.app (.app (.sym ToySym.add) (.var 0)) (.var 1))
  headSym := .add
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with h | ((h | h) | h)
    · cases h
    · cases h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- `minus x 0 → x` (`main.tex:857`). -/
abbrev ruleMinusZeroRight : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.app (.sym ToySym.minus) (.var 0)) (.sym ToySym.zero)
  rhs := .var 0
  headSym := .minus
  lhs_head := rfl
  vars_rhs_subset _ hv := Or.inl (Or.inr hv)

/-- `minus 0 y → 0` (`main.tex:859`). -/
abbrev ruleMinusZeroLeft : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.app (.sym ToySym.minus) (.sym ToySym.zero)) (.var 1)
  rhs := .sym ToySym.zero
  headSym := .minus
  lhs_head := rfl
  vars_rhs_subset _ hv := False.elim hv

/-- `minus (s x) (s y) → minus x y` (`main.tex:865–867`). -/
abbrev ruleMinusSuc : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.app (.sym ToySym.minus) (.app (.sym ToySym.suc) (.var 0)))
    (.app (.sym ToySym.suc) (.var 1))
  rhs := .app (.app (.sym ToySym.minus) (.var 0)) (.var 1)
  headSym := .minus
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with (h | h) | h
    · cases h
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr h)

/-- `quot 0 (s y) → 0` (`main.tex:858`). -/
abbrev ruleQuotZero : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.app (.sym ToySym.quot) (.sym ToySym.zero)) (.app (.sym ToySym.suc) (.var 1))
  rhs := .sym ToySym.zero
  headSym := .quot
  lhs_head := rfl
  vars_rhs_subset _ hv := False.elim hv

/-- `quot (s x) (s y) → s (quot (minus x y) (s y))` (`main.tex:861–863`). -/
abbrev ruleQuotSuc : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.app (.sym ToySym.quot) (.app (.sym ToySym.suc) (.var 0)))
    (.app (.sym ToySym.suc) (.var 1))
  rhs := .app (.sym ToySym.suc)
    (.app (.app (.sym ToySym.quot) (.app (.app (.sym ToySym.minus) (.var 0)) (.var 1)))
      (.app (.sym ToySym.suc) (.var 1)))
  headSym := .quot
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with h | ((h | ((h | h) | h)) | (h | h))
    · cases h
    · cases h
    · cases h
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr h)
    · cases h
    · exact Or.inr (Or.inr h)

/-- `append nil l → l` (`main.tex:851–852`). -/
abbrev ruleAppendNil : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .list
  lhs := .app (.app (.sym ToySym.append) (.sym ToySym.nil)) (.var 1)
  rhs := .var 1
  headSym := .append
  lhs_head := rfl
  vars_rhs_subset _ hv := Or.inr hv

/-- `append (cons x q) l → cons x (append q l)` (`main.tex:853–854`). -/
abbrev ruleAppendCons : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .list
  lhs := .app (.app (.sym ToySym.append) (.app (.app (.sym ToySym.cons) (.var 0)) (.var 0)))
    (.var 1)
  rhs := .app (.app (.sym ToySym.cons) (.var 0))
    (.app (.app (.sym ToySym.append) (.var 0)) (.var 1))
  headSym := .append
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with (h | h) | ((h | h) | h)
    · cases h
    · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
    · cases h
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr h

/-- `sum nil → 0` (`main.tex:846`). -/
abbrev ruleSumNil : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.sym ToySym.sum) (.sym ToySym.nil)
  rhs := .sym ToySym.zero
  headSym := .sum
  lhs_head := rfl
  vars_rhs_subset _ hv := False.elim hv

/-- `sum (cons x q) → add (sum q) x` (`main.tex:849–850`). -/
abbrev ruleSumCons : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .nat
  lhs := .app (.sym ToySym.sum) (.app (.app (.sym ToySym.cons) (.var 0)) (.var 0))
  rhs := .app (.app (.sym ToySym.add) (.app (.sym ToySym.sum) (.var 0))) (.var 0)
  headSym := .sum
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with (h | (h | h)) | h
    · cases h
    · cases h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h))

/-- `rev nil → nil` (`main.tex:852`). -/
abbrev ruleRevNil : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .list
  lhs := .app (.sym ToySym.rev) (.sym ToySym.nil)
  rhs := .sym ToySym.nil
  headSym := .rev
  lhs_head := rfl
  vars_rhs_subset _ hv := False.elim hv

/-- `rev (cons x q) → append (rev q) (cons x nil)` (`main.tex:855–856`). -/
abbrev ruleRevCons : RewriteRule toySig (fun _ ↦ ℕ) where
  ty := .base .list
  lhs := .app (.sym ToySym.rev) (.app (.app (.sym ToySym.cons) (.var 0)) (.var 0))
  rhs := .app (.app (.sym ToySym.append) (.app (.sym ToySym.rev) (.var 0)))
    (.app (.app (.sym ToySym.cons) (.var 0)) (.sym ToySym.nil))
  headSym := .rev
  lhs_head := rfl
  vars_rhs_subset := by
    intro v hv
    rcases hv with (h | (h | h)) | ((h | h) | h)
    · cases h
    · cases h
    · exact Or.inr (Or.inr h)
    · cases h
    · exact Or.inr (Or.inl (Or.inr h))
    · cases h

/-- Sub-TRS `R_add` (`main.tex:845–848`, `1776–1780`). -/
@[expose]
def toyAddTRS : TRS toySig (fun _ ↦ ℕ) := {ruleAddZero, ruleAddSuc}

/-- Sub-TRS `R_minus` (`main.tex:857–867`, `1776–1780`). -/
@[expose]
def toyMinusTRS : TRS toySig (fun _ ↦ ℕ) :=
  {ruleMinusZeroRight, ruleMinusZeroLeft, ruleMinusSuc}

/-- Sub-TRS `R_append` (`main.tex:851–854`, `1776–1780`). -/
@[expose]
def toyAppendTRS : TRS toySig (fun _ ↦ ℕ) := {ruleAppendNil, ruleAppendCons}

/-- Sub-TRS `R_quot` (including helper `minus`, `main.tex:857–867`, `1779–1780`). -/
@[expose]
def toyQuotTRS : TRS toySig (fun _ ↦ ℕ) :=
  {ruleMinusZeroRight, ruleMinusZeroLeft, ruleMinusSuc, ruleQuotZero, ruleQuotSuc}

/-- Sub-TRS `R_sum` (including helper `add`, `main.tex:845–850`, `1779–1780`). -/
@[expose]
def toySumTRS : TRS toySig (fun _ ↦ ℕ) :=
  {ruleAddZero, ruleAddSuc, ruleSumNil, ruleSumCons}

/-- Sub-TRS `R_rev` (including helper `append`, `main.tex:851–856`, `1779–1780`). -/
@[expose]
def toyRevTRS : TRS toySig (fun _ ↦ ℕ) :=
  {ruleAppendNil, ruleAppendCons, ruleRevNil, ruleRevCons}

/-- Full 13-rule two-sort TRS of Example 1 (`ex:toy-trs`, `main.tex:844–868`). -/
@[expose]
def toyTRS : TRS toySig (fun _ ↦ ℕ) :=
  {ruleAddZero, ruleAddSuc, ruleMinusZeroRight, ruleMinusZeroLeft, ruleMinusSuc,
    ruleQuotZero, ruleQuotSuc, ruleAppendNil, ruleAppendCons,
    ruleSumNil, ruleSumCons, ruleRevNil, ruleRevCons}

end ToyRules

section ToyInterpretations

private theorem fin_toyK_nat_eq_zero (j : Fin (toyK .nat)) : j = 0 :=
  Fin.eq_zero j

private theorem fin_toyK_list_cases (j : Fin (toyK .list)) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | _, hj⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · change _ + 2 < 2 at hj
    omega

/-- Helper constructor for a `1`-tuple `(n) ∈ ℕ^1` on `ToySort.nat`. -/
@[expose]
def mkNatSz (n : ℕ) : Fin (toyK .nat) → ℕ :=
  fun _ ↦ n

/-- Helper constructor for a `2`-tuple `(l, m) ∈ ℕ^2` on `ToySort.list`. -/
@[expose]
def mkListSz (len mx : ℕ) : Fin (toyK .list) → ℕ
  | ⟨0, _⟩ => len
  | ⟨1, _⟩ => mx

theorem sum_mkNatSz (n : ℕ) : (∑ j : Fin (toyK .nat), mkNatSz n j) = n :=
  rfl

theorem sum_mkListSz (len mx : ℕ) : (∑ j : Fin (toyK .list), mkListSz len mx j) = len + mx := by
  have h : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := rfl
  change ∑ j : Fin 2, mkListSz len mx j = len + mx
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]
  rfl

private theorem sum_fin2_eq (q : Fin (toyK .list) → ℕ) :
    (∑ j : Fin (toyK .list), q j) = q 0 + q 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := rfl
  change (∑ j : Fin 2, q j) = q 0 + q 1
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem sum_fin1_eq (x : Fin (toyK .nat) → ℕ) :
    (∑ j : Fin (toyK .nat), x j) = x 0 :=
  rfl

/-- Formalization Note witness for the printed typo `max(q_m, q_m)` in `J_append` at
`main.tex:1765`: if the second size coordinate of `append` uses `max(q_m, q_m)` instead of
`max(q_m, l_m)`, then rule `append nil l → l` fails `⟦append nil l⟧ ≻ ⟦l⟧` at `l^s = (0, 1)`. -/
theorem append_printed_typo_not_compatible :
    let appendTypo : TypeInterp toyKey (toySig.arity .append) :=
      ⟨zeroPrefixCost₂ toyKey (fun q _ ↦ q 0 + 1) (fun hq _ ↦ Nat.add_le_add_right (hq 0) 1),
        ⟨fun q ↦ ⟨fun l ↦ mkListSz (q 0 + l 0) (max (q 1) (q 1)),
            fun hl j ↦ by
              rcases fin_toyK_list_cases j with rfl | rfl
              · exact Nat.add_le_add_left (hl 0) (q 0)
              · exact le_rfl⟩,
          fun hq l j ↦ by
            rcases fin_toyK_list_cases j with rfl | rfl
            · exact Nat.add_le_add_right (hq 0) (l 0)
            · exact max_le_max (hq 1) (hq 1)⟩⟩
    ∃ symInterp : (∀ f : ToySym, TypeInterp toyKey (toySig.arity f)),
      (symInterp .nil = mkBaseTuple toyKey 0 (mkListSz 0 0)) ∧
      (symInterp .append = appendTypo) ∧
      ¬ ∀ α : Valuation ⟨toyKey, symInterp⟩ (fun _ ↦ ℕ),
        tupleGt toyKey
          (interp ⟨toyKey, symInterp⟩ α ruleAppendNil.lhs)
          (interp ⟨toyKey, symInterp⟩ α ruleAppendNil.rhs) := by
  intro appendTypo
  let symInterp : ∀ f : ToySym, TypeInterp toyKey (toySig.arity f)
    | .nil => mkBaseTuple toyKey 0 (mkListSz 0 0)
    | .append => appendTypo
    | f => ⟨zeroCost toyKey (toySig.arity f),
        (sizeQuasiOrderedSetWithMin toyKey (toySig.arity f)).bot⟩
  let J : CostSizeTupleAlgebra.{0, 0, 0} toySig := ⟨toyKey, symInterp⟩
  refine ⟨symInterp, rfl, rfl, fun hall ↦ ?_⟩
  let α : Valuation J (fun _ ↦ ℕ) :=
    Valuation.ofSizes J fun {ι} _ ↦
      match ι with
      | .nat => mkNatSz 0
      | .list => mkListSz 0 1
  have hgt := (tupleGt_base_iff toyKey).mp (hall α)
  have hsz : (interp J α ruleAppendNil.lhs).size 1 ≥
      (interp J α ruleAppendNil.rhs).size 1 := hgt.2 1
  change max 0 0 ≥ 1 at hsz
  omega

/-- Formalization Note witness for the omitted `+ 1` in `J_sum` at `main.tex:1734`: if the cost
component of `sum` is `2 q_l + q_l q_m` (without `+ 1`), then rule `sum nil → 0` has numeric
cost `0` on both sides (`0 ≯ 0`) and fails `⟦sum nil⟧ ≻ ⟦0⟧`. -/
theorem sum_printed_typo_not_compatible :
    let sumTypo : TypeInterp toyKey (toySig.arity .sum) :=
      ⟨zeroPrefixCost₁ toyKey (fun q ↦ 2 * q 0 + q 0 * q 1)
          (fun hq ↦ Nat.add_le_add (Nat.mul_le_mul_left 2 (hq 0))
            (Nat.mul_le_mul (hq 0) (hq 1))),
        ⟨fun q ↦ mkNatSz (q 0 * q 1), fun hq _ ↦ Nat.mul_le_mul (hq 0) (hq 1)⟩⟩
    ∃ symInterp : (∀ f : ToySym, TypeInterp toyKey (toySig.arity f)),
      (symInterp .zero = mkBaseTuple toyKey 0 (mkNatSz 0)) ∧
      (symInterp .nil = mkBaseTuple toyKey 0 (mkListSz 0 0)) ∧
      (symInterp .sum = sumTypo) ∧
      ¬ ∀ α : Valuation ⟨toyKey, symInterp⟩ (fun _ ↦ ℕ),
        tupleGt toyKey
          (interp ⟨toyKey, symInterp⟩ α ruleSumNil.lhs)
          (interp ⟨toyKey, symInterp⟩ α ruleSumNil.rhs) := by
  intro sumTypo
  let symInterp : ∀ f : ToySym, TypeInterp toyKey (toySig.arity f)
    | .zero => mkBaseTuple toyKey 0 (mkNatSz 0)
    | .nil => mkBaseTuple toyKey 0 (mkListSz 0 0)
    | .sum => sumTypo
    | f => ⟨zeroCost toyKey (toySig.arity f),
        (sizeQuasiOrderedSetWithMin toyKey (toySig.arity f)).bot⟩
  let J : CostSizeTupleAlgebra.{0, 0, 0} toySig := ⟨toyKey, symInterp⟩
  refine ⟨symInterp, rfl, rfl, rfl, fun hall ↦ ?_⟩
  have hgt := (tupleGt_base_iff toyKey).mp (hall (Valuation.default J (fun _ ↦ ℕ)))
  have hcost := hgt.1
  change 0 + 0 + (2 * 0 + 0 * 0) > 0 at hcost
  omega

/-- Symbol interpretations for Examples 2 and 4 (`main.tex:1296–1307`, `1724–1770`, with the
two local repairs `max(q_m, l_m)` in `append` and `+ 1` in `sum`). -/
@[expose]
def toySymInterp :
    ∀ f : ToySym, TypeInterp (natTupleKey toyK toyK_pos) (toySig.arity f)
  | .zero => mkBaseTuple toyKey 0 (mkNatSz 0)
  | .suc =>
    ⟨zeroPrefixCost₁ toyKey (fun _ ↦ 0) (fun _ ↦ le_rfl),
      ⟨fun x ↦ mkNatSz (x 0 + 1), fun hx _ ↦ Nat.add_le_add_right (hx 0) 1⟩⟩
  | .nil => mkBaseTuple toyKey 0 (mkListSz 0 0)
  | .cons =>
    ⟨zeroPrefixCost₂ toyKey (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl),
      ⟨fun x ↦ ⟨fun q ↦ mkListSz (q 0 + 1) (max (x 0) (q 1)),
          fun hq j ↦ by
            rcases fin_toyK_list_cases j with rfl | rfl
            · exact Nat.add_le_add_right (hq 0) 1
            · exact max_le_max le_rfl (hq 1)⟩,
        fun hx q j ↦ by
          rcases fin_toyK_list_cases j with rfl | rfl
          · exact le_rfl
          · exact max_le_max (hx 0) le_rfl⟩⟩
  | .add =>
    ⟨zeroPrefixCost₂ toyKey (fun _ y ↦ y 0 + 1) (fun _ hy ↦ Nat.add_le_add_right (hy 0) 1),
      ⟨fun x ↦ ⟨fun y ↦ mkNatSz (x 0 + y 0),
          fun hy _ ↦ Nat.add_le_add_left (hy 0) (x 0)⟩,
        fun hx y _ ↦ Nat.add_le_add_right (hx 0) (y 0)⟩⟩
  | .minus =>
    ⟨zeroPrefixCost₂ toyKey (fun _ y ↦ y 0 + 1) (fun _ hy ↦ Nat.add_le_add_right (hy 0) 1),
      ⟨fun x ↦ ⟨fun _ ↦ mkNatSz (x 0), fun _ _ ↦ le_rfl⟩,
        fun hx _ _ ↦ hx 0⟩⟩
  | .quot =>
    ⟨zeroPrefixCost₂ toyKey (fun x y ↦ x 0 + x 0 * y 0 + 1)
        (fun hx hy ↦ Nat.add_le_add_right
          (Nat.add_le_add (hx 0) (Nat.mul_le_mul (hx 0) (hy 0))) 1),
      ⟨fun x ↦ ⟨fun _ ↦ mkNatSz (x 0), fun _ _ ↦ le_rfl⟩,
        fun hx _ _ ↦ hx 0⟩⟩
  | .append =>
    ⟨zeroPrefixCost₂ toyKey (fun q _ ↦ q 0 + 1) (fun hq _ ↦ Nat.add_le_add_right (hq 0) 1),
      ⟨fun q ↦ ⟨fun l ↦ mkListSz (q 0 + l 0) (max (q 1) (l 1)),
          fun hl j ↦ by
            rcases fin_toyK_list_cases j with rfl | rfl
            · exact Nat.add_le_add_left (hl 0) (q 0)
            · exact max_le_max le_rfl (hl 1)⟩,
        fun hq l j ↦ by
          rcases fin_toyK_list_cases j with rfl | rfl
          · exact Nat.add_le_add_right (hq 0) (l 0)
          · exact max_le_max (hq 1) le_rfl⟩⟩
  | .sum =>
    ⟨zeroPrefixCost₁ toyKey (fun q ↦ 2 * q 0 + q 0 * q 1 + 1)
        (fun hq ↦ Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_left 2 (hq 0)) (Nat.mul_le_mul (hq 0) (hq 1))) 1),
      ⟨fun q ↦ mkNatSz (q 0 * q 1), fun hq _ ↦ Nat.mul_le_mul (hq 0) (hq 1)⟩⟩
  | .rev =>
    ⟨zeroPrefixCost₁ toyKey (fun q ↦ q 0 + q 0 * (q 0 + 1) / 2 + 1)
        (fun hq ↦ Nat.add_le_add_right
          (Nat.add_le_add (hq 0)
            (Nat.div_le_div_right
              (Nat.mul_le_mul (hq 0) (Nat.add_le_add_right (hq 0) 1)))) 1),
      ⟨fun q ↦ q, fun hq j ↦ hq j⟩⟩

/-- Bundled `CostSizeTupleAlgebra` for Example 1 + Examples 2 & 4. -/
abbrev toyAlgebra : CostSizeTupleAlgebra.{0, 0, 0} toySig :=
  ⟨natTupleKey toyK toyK_pos, toySymInterp⟩

/-- Arithmetic helper `(n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1)` for `rev`. -/
private theorem tri_succ (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have hEq : (n + 1) * (n + 2) = n * (n + 1) + (n + 1) * 2 := by
    rw [Nat.mul_add (n + 1) n 2, Nat.add_comm n 1, Nat.mul_comm (1 + n) n, Nat.add_comm 1 n]
  rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

/-- Examples 1, 2, and 4 (`main.tex:1772`): the full 13-rule two-sort `toyTRS` is compatible
with `toyAlgebra`. -/
theorem toyTRS_isCompatible : IsCompatible toyTRS toyAlgebra := by
  intro ρ hρ α
  have hz_nat0 : (α.toFun (ι := .nat) 0).cost.cost = 0 :=
    (isZeroCostTuple_base_iff _).mp (α.zero_cost (ι := .nat) 0)
  have hz_nat1 : (α.toFun (ι := .nat) 1).cost.cost = 0 :=
    (isZeroCostTuple_base_iff _).mp (α.zero_cost (ι := .nat) 1)
  have hz_lst0 : (α.toFun (ι := .list) 0).cost.cost = 0 :=
    (isZeroCostTuple_base_iff _).mp (α.zero_cost (ι := .list) 0)
  have hz_lst1 : (α.toFun (ι := .list) 1).cost.cost = 0 :=
    (isZeroCostTuple_base_iff _).mp (α.zero_cost (ι := .list) 1)
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `ruleAddZero`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + (α.toFun (ι := .nat) 0).cost.cost + 0 + 0 + (0 + 1) >
        (α.toFun (ι := .nat) 0).cost.cost
      omega
    · rw [fin_toyK_nat_eq_zero j]
      change (α.toFun (ι := .nat) 0).size 0 + 0 ≥ (α.toFun (ι := .nat) 0).size 0
      omega
  · -- `ruleAddSuc`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + (α.toFun (ι := .nat) 0).cost.cost + 0 +
          (0 + (α.toFun (ι := .nat) 1).cost.cost + 0) +
          ((α.toFun (ι := .nat) 1).size 0 + 1 + 1) >
        0 + (0 + (α.toFun (ι := .nat) 0).cost.cost + 0 +
          (α.toFun (ι := .nat) 1).cost.cost + ((α.toFun (ι := .nat) 1).size 0 + 1)) + 0
      omega
    · rw [fin_toyK_nat_eq_zero j]
      change (α.toFun (ι := .nat) 0).size 0 + ((α.toFun (ι := .nat) 1).size 0 + 1) ≥
        ((α.toFun (ι := .nat) 0).size 0 + (α.toFun (ι := .nat) 1).size 0) + 1
      omega
  · -- `ruleMinusZeroRight`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + (α.toFun (ι := .nat) 0).cost.cost + 0 + 0 + (0 + 1) >
        (α.toFun (ι := .nat) 0).cost.cost
      omega
    · rw [fin_toyK_nat_eq_zero j]
      exact le_rfl
  · -- `ruleMinusZeroLeft`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + 0 + 0 + (α.toFun (ι := .nat) 1).cost.cost +
          ((α.toFun (ι := .nat) 1).size 0 + 1) > 0
      omega
    · rw [fin_toyK_nat_eq_zero j]
      exact le_rfl
  · -- `ruleMinusSuc`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + (0 + (α.toFun (ι := .nat) 0).cost.cost + 0) + 0 +
          (0 + (α.toFun (ι := .nat) 1).cost.cost + 0) +
          ((α.toFun (ι := .nat) 1).size 0 + 1 + 1) >
        0 + (α.toFun (ι := .nat) 0).cost.cost + 0 +
          (α.toFun (ι := .nat) 1).cost.cost + ((α.toFun (ι := .nat) 1).size 0 + 1)
      omega
    · rw [fin_toyK_nat_eq_zero j]
      change (α.toFun (ι := .nat) 0).size 0 + 1 ≥ (α.toFun (ι := .nat) 0).size 0
      omega
  · -- `ruleQuotZero`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + 0 + 0 + (0 + (α.toFun (ι := .nat) 1).cost.cost + 0) +
          (0 + 0 * ((α.toFun (ι := .nat) 1).size 0 + 1) + 1) > 0
      omega
    · rw [fin_toyK_nat_eq_zero j]
      exact le_rfl
  · -- `ruleQuotSuc`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · let x₀ := (α.toFun (ι := .nat) 0).size 0
      let y₀ := (α.toFun (ι := .nat) 1).size 0
      change 0 + (0 + (α.toFun (ι := .nat) 0).cost.cost + 0) + 0 +
          (0 + (α.toFun (ι := .nat) 1).cost.cost + 0) +
          ((x₀ + 1) + (x₀ + 1) * (y₀ + 1) + 1) >
        0 + (0 + (0 + (α.toFun (ι := .nat) 0).cost.cost + 0 +
            (α.toFun (ι := .nat) 1).cost.cost + (y₀ + 1)) + 0 +
          (0 + (α.toFun (ι := .nat) 1).cost.cost + 0) +
          (x₀ + x₀ * (y₀ + 1) + 1)) + 0
      rw [Nat.add_mul x₀ 1 (y₀ + 1), Nat.one_mul]
      omega
    · rw [fin_toyK_nat_eq_zero j]
      exact le_rfl
  · -- `ruleAppendNil`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + 0 + 0 + (α.toFun (ι := .list) 1).cost.cost + (0 + 1) >
        (α.toFun (ι := .list) 1).cost.cost
      omega
    · rcases fin_toyK_list_cases j with rfl | rfl
      · change 0 + (α.toFun (ι := .list) 1).size 0 ≥ (α.toFun (ι := .list) 1).size 0
        omega
      · change max 0 ((α.toFun (ι := .list) 1).size 1) ≥ (α.toFun (ι := .list) 1).size 1
        omega
  · -- `ruleAppendCons`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + (0 + (α.toFun (ι := .nat) 0).cost.cost + 0 +
          (α.toFun (ι := .list) 0).cost.cost + 0) + 0 +
          (α.toFun (ι := .list) 1).cost.cost +
          (((α.toFun (ι := .list) 0).size 0 + 1) + 1) >
        0 + (α.toFun (ι := .nat) 0).cost.cost + 0 +
          (0 + (α.toFun (ι := .list) 0).cost.cost + 0 +
            (α.toFun (ι := .list) 1).cost.cost + ((α.toFun (ι := .list) 0).size 0 + 1)) + 0
      omega
    · rcases fin_toyK_list_cases j with rfl | rfl
      · change ((α.toFun (ι := .list) 0).size 0 + 1) + (α.toFun (ι := .list) 1).size 0 ≥
          ((α.toFun (ι := .list) 0).size 0 + (α.toFun (ι := .list) 1).size 0) + 1
        omega
      · change max (max ((α.toFun (ι := .nat) 0).size 0) ((α.toFun (ι := .list) 0).size 1))
            ((α.toFun (ι := .list) 1).size 1) ≥
          max ((α.toFun (ι := .nat) 0).size 0)
            (max ((α.toFun (ι := .list) 0).size 1) ((α.toFun (ι := .list) 1).size 1))
        omega
  · -- `ruleSumNil`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + 0 + (2 * 0 + 0 * 0 + 1) > 0
      omega
    · rw [fin_toyK_nat_eq_zero j]
      exact le_rfl
  · -- `ruleSumCons`
    rw [tupleGt_base_iff]
    let x₀ := (α.toFun (ι := .nat) 0).size 0
    let q₀ := (α.toFun (ι := .list) 0).size 0
    let q₁ := (α.toFun (ι := .list) 0).size 1
    have hmul_max : q₀ * q₁ ≤ q₀ * max x₀ q₁ :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    have hle_max : x₀ ≤ max x₀ q₁ :=
      le_max_left _ _
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + (0 + (α.toFun (ι := .nat) 0).cost.cost + 0 +
          (α.toFun (ι := .list) 0).cost.cost + 0) +
          (2 * (q₀ + 1) + (q₀ + 1) * max x₀ q₁ + 1) >
        0 + (0 + (α.toFun (ι := .list) 0).cost.cost + (2 * q₀ + q₀ * q₁ + 1)) + 0 +
          (α.toFun (ι := .nat) 0).cost.cost + (x₀ + 1)
      rw [Nat.add_mul q₀ 1 (max x₀ q₁), Nat.one_mul]
      omega
    · rw [fin_toyK_nat_eq_zero j]
      change (q₀ + 1) * max x₀ q₁ ≥ q₀ * q₁ + x₀
      rw [Nat.add_mul q₀ 1 (max x₀ q₁), Nat.one_mul]
      omega
  · -- `ruleRevNil`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change 0 + 0 + (mkListSz 0 0 0 + mkListSz 0 0 0 * (mkListSz 0 0 0 + 1) / 2 + 1) > 0
      decide
    · rcases fin_toyK_list_cases j with rfl | rfl <;> exact le_rfl
  · -- `ruleRevCons`
    rw [tupleGt_base_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · let q₀ := (α.toFun (ι := .list) 0).size 0
      have htri : (q₀ + 1) * (q₀ + 1 + 1) / 2 = q₀ * (q₀ + 1) / 2 + (q₀ + 1) := tri_succ q₀
      change 0 + (0 + (α.toFun (ι := .nat) 0).cost.cost + 0 +
          (α.toFun (ι := .list) 0).cost.cost + 0) +
          ((q₀ + 1) + (q₀ + 1) * (q₀ + 1 + 1) / 2 + 1) >
        0 + (0 + (α.toFun (ι := .list) 0).cost.cost + (q₀ + q₀ * (q₀ + 1) / 2 + 1)) + 0 +
          (0 + (α.toFun (ι := .nat) 0).cost.cost + 0 + 0 + 0) + (q₀ + 1)
      omega
    · rcases fin_toyK_list_cases j with rfl | rfl
      · change (α.toFun (ι := .list) 0).size 0 + 1 ≥ (α.toFun (ι := .list) 0).size 0 + (0 + 1)
        omega
      · change max ((α.toFun (ι := .nat) 0).size 0) ((α.toFun (ι := .list) 0).size 1) ≥
          max ((α.toFun (ι := .list) 0).size 1) (max ((α.toFun (ι := .nat) 0).size 0) 0)
        omega

/-- Every rule of `toyTRS` is a constructor TRS rule, and all constructors `0, s, nil, cons`
have zero cost and additive size (`main.tex:1308–1310`, `1662–1663`). -/
theorem toyTRS_sound_and_constructors_additive :
    IsSoundInnermostAlgebra toyTRS toyAlgebra ∧
      (∀ c ∈ ({.zero, .suc, .nil, .cons} : Set ToySym),
        IsZeroCostTuple toyKey (toySymInterp c) ∧ IsAdditiveTuple (toySymInterp c)) := by
  have hc_toy : ∀ c ∈ ({.zero, .suc, .nil, .cons} : Set ToySym), IsConstructor toyTRS c := by
    intro c hc
    rw [isConstructor_iff]
    intro ρ hρ hhead
    rcases hc with rfl | rfl | rfl | rfl <;>
      rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hhead
  have hd_toy : ∀ f : ToySym, f ∉ ({.zero, .suc, .nil, .cons} : Set ToySym) →
      IsDefinedSymbol toyTRS f := by
    intro f hf
    cases f with
    | zero => exact False.elim (hf (Or.inl rfl))
    | suc => exact False.elim (hf (Or.inr (Or.inl rfl)))
    | nil => exact False.elim (hf (Or.inr (Or.inr (Or.inl rfl))))
    | cons => exact False.elim (hf (Or.inr (Or.inr (Or.inr rfl))))
    | add => exact ⟨ruleAddZero, Or.inl rfl, rfl⟩
    | minus => exact ⟨ruleMinusZeroRight, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    | quot => exact ⟨ruleQuotZero, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩
    | append =>
      exact ⟨ruleAppendNil,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), rfl⟩
    | sum =>
      exact ⟨ruleSumNil,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl rfl))))))))), rfl⟩
    | rev =>
      exact ⟨ruleRevNil,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))), rfl⟩
  have hzc : HasZeroCostConstructors toyTRS toyAlgebra := by
    intro c hc
    by_cases hmem : c ∈ ({.zero, .suc, .nil, .cons} : Set ToySym)
    · rcases hmem with rfl | rfl | rfl | rfl <;> rfl
    · exact False.elim (not_isConstructor_of_isDefinedSymbol (R := toyTRS) (hd_toy c hmem) hc)
  have hctrs : IsConstructorTRS toyTRS := by
    have hc0 := hc_toy .zero (Or.inl rfl)
    have hcs := hc_toy .suc (Or.inr (Or.inl rfl))
    have hcn := hc_toy .nil (Or.inr (Or.inr (Or.inl rfl)))
    have hcc := hc_toy .cons (Or.inr (Or.inr (Or.inr rfl)))
    intro ρ hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .app (.app (.sym ToySym.add) (.var 0)) (.sym hc0)
    · exact .app (.app (.sym ToySym.add) (.var 0)) (.app (.sym hcs) (.var 1))
    · exact .app (.app (.sym ToySym.minus) (.var 0)) (.sym hc0)
    · exact .app (.app (.sym ToySym.minus) (.sym hc0)) (.var 1)
    · exact .app (.app (.sym ToySym.minus) (.app (.sym hcs) (.var 0))) (.app (.sym hcs) (.var 1))
    · exact .app (.app (.sym ToySym.quot) (.sym hc0)) (.app (.sym hcs) (.var 1))
    · exact .app (.app (.sym ToySym.quot) (.app (.sym hcs) (.var 0))) (.app (.sym hcs) (.var 1))
    · exact .app (.app (.sym ToySym.append) (.sym hcn)) (.var 1)
    · exact .app (.app (.sym ToySym.append) (.app (.app (.sym hcc) (.var 0)) (.var 0))) (.var 1)
    · exact .app (.sym ToySym.sum) (.sym hcn)
    · exact .app (.sym ToySym.sum) (.app (.app (.sym hcc) (.var 0)) (.var 0))
    · exact .app (.sym ToySym.rev) (.sym hcn)
    · exact .app (.sym ToySym.rev) (.app (.app (.sym hcc) (.var 0)) (.var 0))
  refine ⟨⟨hzc, Or.inl hctrs⟩, fun c hc ↦ ?_⟩
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨rfl, ⟨⟨0, fun _ e he ↦ ?_⟩, ⟨0, fun _ ↦ ?_⟩⟩⟩
    · change e ∈ [0] at he
      simp only [List.mem_singleton] at he
      omega
    · change (∑ j : Fin (toyK .nat), mkNatSz 0 j) ≤ 0 + 0
      rw [sum_mkNatSz]
  · refine ⟨rfl, ⟨⟨0, fun xs e he ↦ ?_⟩, ⟨1, fun xs ↦ ?_⟩⟩⟩
    · rcases xs with ⟨_, ⟨⟩⟩
      change e ∈ [0, 0] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> omega
    · rcases xs with ⟨x, ⟨⟩⟩
      change (∑ j : Fin (toyK .nat), mkNatSz (x 0 + 1) j) ≤
        1 + ((∑ j : Fin (toyK .nat), x j) + 0)
      rw [sum_mkNatSz, sum_fin1_eq]
      omega
  · refine ⟨rfl, ⟨⟨0, fun _ e he ↦ ?_⟩, ⟨0, fun _ ↦ ?_⟩⟩⟩
    · change e ∈ [0] at he
      simp only [List.mem_singleton] at he
      omega
    · change (∑ j : Fin (toyK .list), mkListSz 0 0 j) ≤ 0 + 0
      rw [sum_mkListSz]
  · refine ⟨rfl, ⟨⟨0, fun xs e he ↦ ?_⟩, ⟨1, fun xs ↦ ?_⟩⟩⟩
    · rcases xs with ⟨_, _, ⟨⟩⟩
      change e ∈ [0, 0, 0] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> omega
    · rcases xs with ⟨x, q, ⟨⟩⟩
      change (∑ j : Fin (toyK .list), mkListSz (q 0 + 1) (max (x 0) (q 1)) j) ≤
        1 + ((∑ j : Fin (toyK .nat), x j) + ((∑ j : Fin (toyK .list), q j) + 0))
      rw [sum_mkListSz, sum_fin1_eq, sum_fin2_eq]
      omega

/-- Example 4 (`ex:int-def-symbols`, `main.tex:1776–1780`) & non-degenerate multi-sort
joint-hypothesis non-vacuity theorem for Lemma 8(ii) and Lemma 8(iii):
* `irc(R_add)`, `irc(R_minus)`, and `irc(R_append)` are linearly bounded (`𝒪(n)`), and
* `irc(R_quot)`, `irc(R_sum)`, `irc(R_rev)`, and the full 13-rule two-sort `toyTRS` all satisfy
  explicit quadratic innermost runtime complexity bounds `𝒪(n^2)`. -/
theorem toyTRS_runtime_complexity_bounds :
    HasBigOBound (irc toyAddTRS) (fun n : ℕ ↦ n) ∧
      HasBigOBound (irc toyMinusTRS) (fun n : ℕ ↦ n) ∧
      HasBigOBound (irc toyAppendTRS) (fun n : ℕ ↦ n) ∧
      HasBigOBound (irc toyQuotTRS) (fun n : ℕ ↦ n ^ 2) ∧
      HasBigOBound (irc toySumTRS) (fun n : ℕ ↦ n ^ 2) ∧
      HasBigOBound (irc toyRevTRS) (fun n : ℕ ↦ n ^ 2) ∧
      HasBigOBound (irc toyTRS) (fun n : ℕ ↦ n ^ 2) := by
  let zeroBotTuple (f : ToySym) : TypeInterp (natTupleKey toyK toyK_pos) (toySig.arity f) :=
    ⟨zeroCost toyKey (toySig.arity f),
      (sizeQuasiOrderedSetWithMin toyKey (toySig.arity f)).bot⟩
  let symInterpFor (active : ToySym → Bool) :
      ∀ f : ToySym, TypeInterp (natTupleKey toyK toyK_pos) (toySig.arity f) := fun f ↦
    match f with
    | .zero => toySymInterp .zero
    | .suc => toySymInterp .suc
    | .nil => toySymInterp .nil
    | .cons => toySymInterp .cons
    | f => if active f then toySymInterp f else zeroBotTuple f
  have hzero_bot_add : ∀ (f : ToySym),
      IsZeroCostTuple toyKey (zeroBotTuple f) ∧ IsAdditiveTuple (zeroBotTuple f) := by
    intro f
    refine ⟨rfl, ⟨⟨0, fun xs e he ↦ ?_⟩, ⟨0, fun xs ↦ ?_⟩⟩⟩
    · cases f <;>
      · first
        | (change e ∈ [0] at he; simp only [List.mem_singleton] at he; omega)
        | (rcases xs with ⟨_, ⟨⟩⟩
           change e ∈ [0, 0] at he
           simp only [List.mem_cons, List.not_mem_nil, or_false] at he
           rcases he with rfl | rfl <;> omega)
        | (rcases xs with ⟨_, _, ⟨⟩⟩
           change e ∈ [0, 0, 0] at he
           simp only [List.mem_cons, List.not_mem_nil, or_false] at he
           rcases he with rfl | rfl | rfl <;> omega)
    · cases f <;>
      · change (∑ _j, 0) ≤ 0 + argSizeSum xs
        simp
  have hadd_add : IsAdditiveTuple (toySymInterp .add) := by
    refine ⟨⟨1, fun xs e he ↦ ?_⟩, ⟨0, fun xs ↦ ?_⟩⟩
    · rcases xs with ⟨x, y, ⟨⟩⟩
      change e ∈ [0, 0, y 0 + 1] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      change e ≤ 1 + ((∑ j : Fin (toyK .nat), x j) + ((∑ j : Fin (toyK .nat), y j) + 0))
      rw [sum_fin1_eq, sum_fin1_eq]
      rcases he with rfl | rfl | rfl <;> omega
    · rcases xs with ⟨x, y, ⟨⟩⟩
      change (∑ j : Fin (toyK .nat), mkNatSz (x 0 + y 0) j) ≤
        0 + ((∑ j : Fin (toyK .nat), x j) + ((∑ j : Fin (toyK .nat), y j) + 0))
      rw [sum_mkNatSz, sum_fin1_eq, sum_fin1_eq]
      omega
  have hminus_add : IsAdditiveTuple (toySymInterp .minus) := by
    refine ⟨⟨1, fun xs e he ↦ ?_⟩, ⟨0, fun xs ↦ ?_⟩⟩
    · rcases xs with ⟨x, y, ⟨⟩⟩
      change e ∈ [0, 0, y 0 + 1] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      change e ≤ 1 + ((∑ j : Fin (toyK .nat), x j) + ((∑ j : Fin (toyK .nat), y j) + 0))
      rw [sum_fin1_eq, sum_fin1_eq]
      rcases he with rfl | rfl | rfl <;> omega
    · rcases xs with ⟨x, y, ⟨⟩⟩
      change (∑ j : Fin (toyK .nat), mkNatSz (x 0) j) ≤
        0 + ((∑ j : Fin (toyK .nat), x j) + ((∑ j : Fin (toyK .nat), y j) + 0))
      rw [sum_mkNatSz, sum_fin1_eq, sum_fin1_eq]
      omega
  have happend_add : IsAdditiveTuple (toySymInterp .append) := by
    refine ⟨⟨1, fun xs e he ↦ ?_⟩, ⟨0, fun xs ↦ ?_⟩⟩
    · rcases xs with ⟨q, l, ⟨⟩⟩
      change e ∈ [0, 0, q 0 + 1] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      change e ≤ 1 + ((∑ j : Fin (toyK .list), q j) + ((∑ j : Fin (toyK .list), l j) + 0))
      rw [sum_fin2_eq, sum_fin2_eq]
      rcases he with rfl | rfl | rfl <;> omega
    · rcases xs with ⟨q, l, ⟨⟩⟩
      change (∑ j : Fin (toyK .list), mkListSz (q 0 + l 0) (max (q 1) (l 1)) j) ≤
        0 + ((∑ j : Fin (toyK .list), q j) + ((∑ j : Fin (toyK .list), l j) + 0))
      rw [sum_mkListSz, sum_fin2_eq, sum_fin2_eq]
      omega
  have quadOfAdd : ∀ {σ : SimpleType ToySort}
      {fc : CostCarrier (natTupleKey toyK toyK_pos) σ},
      IsAdditiveCost fc →
      ∃ a : ℕ, ∀ xs, ∀ e ∈ evalCostComponents fc xs, e ≤ a * (1 + argSizeSum xs) ^ 2 := by
    intro σ fc ⟨a, ha⟩
    refine ⟨a + 1, fun xs e he ↦ ?_⟩
    have h1 : e ≤ a + argSizeSum xs := ha xs e he
    have hpow : 1 ≤ (1 + argSizeSum xs) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have ha' : a ≤ a * (1 + argSizeSum xs) ^ 2 := by
      simpa using Nat.mul_le_mul_left a hpow
    have h2 : 1 + argSizeSum xs ≤ (1 + argSizeSum xs) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_self _
    calc
      e ≤ a + argSizeSum xs := h1
      _ ≤ a * (1 + argSizeSum xs) ^ 2 + 1 * (1 + argSizeSum xs) ^ 2 := by
        rw [Nat.one_mul]; exact Nat.add_le_add ha' (by omega)
      _ = (a + 1) * (1 + argSizeSum xs) ^ 2 := by rw [Nat.add_mul]
  have hquad_cost : ∀ f : ToySym,
      ∃ a : ℕ, ∀ (xs : ArgSizeTuple toyK (toySig.arity f).argSorts),
        ∀ e ∈ evalCostComponents (toySymInterp f).cost xs, e ≤ a * (1 + argSizeSum xs) ^ 2 := by
    intro f
    let ofAdd := @quadOfAdd
    cases f with
    | zero =>
      exact ⟨0, fun _ e he ↦ by
        change e ∈ [0] at he
        simp only [List.mem_singleton] at he
        omega⟩
    | suc =>
      exact ⟨0, fun ⟨_, ⟨⟩⟩ e he ↦ by
        change e ∈ [0, 0] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> omega⟩
    | nil =>
      exact ⟨0, fun _ e he ↦ by
        change e ∈ [0] at he
        simp only [List.mem_singleton] at he
        omega⟩
    | cons =>
      exact ⟨0, fun ⟨_, _, ⟨⟩⟩ e he ↦ by
        change e ∈ [0, 0, 0] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> omega⟩
    | add => exact ofAdd hadd_add.1
    | minus => exact ofAdd hminus_add.1
    | append => exact ofAdd happend_add.1
    | quot =>
      refine ⟨1, fun xs e he ↦ ?_⟩
      rcases xs with ⟨x, y, ⟨⟩⟩
      change e ∈ [0, 0, x 0 + x 0 * y 0 + 1] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      change e ≤ 1 * (1 + ((∑ j : Fin (toyK .nat), x j) +
        ((∑ j : Fin (toyK .nat), y j) + 0))) ^ 2
      rw [sum_fin1_eq, sum_fin1_eq, Nat.one_mul, Nat.pow_two]
      have hmul : x 0 * y 0 ≤ (x 0 + (y 0 + 0)) * (1 + (x 0 + (y 0 + 0))) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.add_mul 1 (x 0 + (y 0 + 0)), Nat.one_mul]
      rcases he with rfl | rfl | rfl <;> omega
    | sum =>
      refine ⟨2, fun xs e he ↦ ?_⟩
      rcases xs with ⟨q, ⟨⟩⟩
      change e ∈ [0, 2 * q 0 + q 0 * q 1 + 1] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      change e ≤ 2 * (1 + ((∑ j : Fin (toyK .list), q j) + 0)) ^ 2
      rw [sum_fin2_eq, Nat.pow_two]
      have hmul : q 0 * q 1 ≤ (1 + (q 0 + q 1 + 0)) * (1 + (q 0 + q 1 + 0)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hlin : 1 + 2 * q 0 ≤ (1 + (q 0 + q 1 + 0)) * (1 + (q 0 + q 1 + 0)) := by
        rw [Nat.add_mul 1 (q 0 + q 1 + 0), Nat.mul_add (q 0 + q 1 + 0) 1, Nat.one_mul,
          Nat.mul_one]
        omega
      rw [Nat.two_mul]
      rcases he with rfl | rfl <;> omega
    | rev =>
      refine ⟨2, fun xs e he ↦ ?_⟩
      rcases xs with ⟨q, ⟨⟩⟩
      change e ∈ [0, q 0 + q 0 * (q 0 + 1) / 2 + 1] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      change e ≤ 2 * (1 + ((∑ j : Fin (toyK .list), q j) + 0)) ^ 2
      rw [sum_fin2_eq, Nat.pow_two]
      have hdiv : q 0 * (q 0 + 1) / 2 ≤ q 0 * (q 0 + 1) := Nat.div_le_self _ 2
      have hmul : q 0 * (q 0 + 1) ≤ (1 + (q 0 + q 1 + 0)) * (1 + (q 0 + q 1 + 0)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hlin : q 0 + 1 ≤ (1 + (q 0 + q 1 + 0)) * (1 + (q 0 + q 1 + 0)) := by
        rw [Nat.add_mul 1 (q 0 + q 1 + 0), Nat.one_mul]
        omega
      rw [Nat.two_mul]
      rcases he with rfl | rfl <;> omega
  obtain ⟨_, hctr_add⟩ := toyTRS_sound_and_constructors_additive
  have hcompat_all := toyTRS_isCompatible
  have hquad_of_active : ∀ (R' : TRS toySig (fun _ ↦ ℕ)) (active : ToySym → Bool),
      IsCompatible R' ⟨natTupleKey toyK toyK_pos, symInterpFor active⟩ →
      IsConstructorTRS R' →
      (∀ c : ToySym, IsConstructor R' c →
        c = .zero ∨ c = .suc ∨ c = .nil ∨ c = .cons ∨ active c = false) →
      HasBigOBound (irc R') (fun n : ℕ ↦ n ^ 2) := by
    intro R' active hcompR' hctrsR' hctrR'
    refine irc_isBigO_pow R' (symInterpFor active) hcompR' ⟨?_, Or.inl hctrsR'⟩ ?_ 2 ?_
    · intro c hc
      rcases hctrR' c hc with rfl | rfl | rfl | rfl | hfalse
      · exact (hctr_add .zero (Or.inl rfl)).1
      · exact (hctr_add .suc (Or.inr (Or.inl rfl))).1
      · exact (hctr_add .nil (Or.inr (Or.inr (Or.inl rfl)))).1
      · exact (hctr_add .cons (Or.inr (Or.inr (Or.inr rfl)))).1
      · cases c <;> simp_all [symInterpFor, (hzero_bot_add _).1]
    · intro c hc
      rcases hctrR' c hc with rfl | rfl | rfl | rfl | hfalse
      · exact (hctr_add .zero (Or.inl rfl)).2
      · exact (hctr_add .suc (Or.inr (Or.inl rfl))).2
      · exact (hctr_add .nil (Or.inr (Or.inr (Or.inl rfl)))).2
      · exact (hctr_add .cons (Or.inr (Or.inr (Or.inr rfl)))).2
      · cases c <;> simp_all [symInterpFor, (hzero_bot_add _).2]
    · intro f _
      have hother : ∀ g : ToySym, g ≠ .zero → g ≠ .suc → g ≠ .nil → g ≠ .cons →
          symInterpFor active g = toySymInterp g ∨
            symInterpFor active g = zeroBotTuple g := by
        intro g h0 hs hn hc
        have hEq : symInterpFor active g =
            if active g then toySymInterp g else zeroBotTuple g := by
          cases g <;> first
            | exact absurd rfl h0
            | exact absurd rfl hs
            | exact absurd rfl hn
            | exact absurd rfl hc
            | rfl
        rw [hEq]
        cases active g
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hquad_sym : symInterpFor active f = toySymInterp f ∨
          symInterpFor active f = zeroBotTuple f := by
        cases f with
        | zero => exact Or.inl rfl
        | suc => exact Or.inl rfl
        | nil => exact Or.inl rfl
        | cons => exact Or.inl rfl
        | add => exact hother .add (by decide) (by decide) (by decide) (by decide)
        | minus => exact hother .minus (by decide) (by decide) (by decide) (by decide)
        | quot => exact hother .quot (by decide) (by decide) (by decide) (by decide)
        | append => exact hother .append (by decide) (by decide) (by decide) (by decide)
        | sum => exact hother .sum (by decide) (by decide) (by decide) (by decide)
        | rev => exact hother .rev (by decide) (by decide) (by decide) (by decide)
      rcases hquad_sym with hEq | hEq
      · rw [hEq]; exact hquad_cost f
      · rw [hEq]; exact quadOfAdd (hzero_bot_add f).2.1
  have hc0 : ∀ {R' : TRS toySig (fun _ ↦ ℕ)},
      (∀ ρ ∈ R', ρ.headSym ≠ .zero) → IsConstructor R' .zero := fun h ↦
    (isConstructor_iff).mpr h
  have hcs : ∀ {R' : TRS toySig (fun _ ↦ ℕ)},
      (∀ ρ ∈ R', ρ.headSym ≠ .suc) → IsConstructor R' .suc := fun h ↦
    (isConstructor_iff).mpr h
  have hcn : ∀ {R' : TRS toySig (fun _ ↦ ℕ)},
      (∀ ρ ∈ R', ρ.headSym ≠ .nil) → IsConstructor R' .nil := fun h ↦
    (isConstructor_iff).mpr h
  have hcc : ∀ {R' : TRS toySig (fun _ ↦ ℕ)},
      (∀ ρ ∈ R', ρ.headSym ≠ .cons) → IsConstructor R' .cons := fun h ↦
    (isConstructor_iff).mpr h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `irc toyAddTRS ∈ 𝒪(n)`
    let symAdd := symInterpFor (· == .add)
    refine irc_isBigO_linear toyAddTRS symAdd ?_ ⟨?_, Or.inl ?_⟩ ?_
    · intro ρ hρ α
      rcases hρ with rfl | rfl
      · exact hcompat_all ruleAddZero (Or.inl rfl) ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleAddSuc (Or.inr (Or.inl rfl)) ⟨α.toFun, α.zero_cost⟩
    · intro c hc
      cases c with
      | zero => exact (hctr_add .zero (Or.inl rfl)).1
      | suc => exact (hctr_add .suc (Or.inr (Or.inl rfl))).1
      | nil => exact (hctr_add .nil (Or.inr (Or.inr (Or.inl rfl)))).1
      | cons => exact (hctr_add .cons (Or.inr (Or.inr (Or.inr rfl)))).1
      | add =>
        exact False.elim
          (not_isConstructor_of_isDefinedSymbol (R := toyAddTRS) ⟨ruleAddZero, Or.inl rfl, rfl⟩ hc)
      | minus => exact (hzero_bot_add .minus).1
      | quot => exact (hzero_bot_add .quot).1
      | append => exact (hzero_bot_add .append).1
      | sum => exact (hzero_bot_add .sum).1
      | rev => exact (hzero_bot_add .rev).1
    · have h0 : IsConstructor toyAddTRS .zero :=
        hc0 fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> decide
      have hs : IsConstructor toyAddTRS .suc :=
        hcs fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> decide
      intro ρ hρ
      rcases hρ with rfl | rfl
      · exact .app (.app (.sym ToySym.add) (.var 0)) (.sym h0)
      · exact .app (.app (.sym ToySym.add) (.var 0)) (.app (.sym hs) (.var 1))
    · intro f
      cases f with
      | zero => exact (hctr_add .zero (Or.inl rfl)).2
      | suc => exact (hctr_add .suc (Or.inr (Or.inl rfl))).2
      | nil => exact (hctr_add .nil (Or.inr (Or.inr (Or.inl rfl)))).2
      | cons => exact (hctr_add .cons (Or.inr (Or.inr (Or.inr rfl)))).2
      | add => exact hadd_add
      | minus => exact (hzero_bot_add .minus).2
      | quot => exact (hzero_bot_add .quot).2
      | append => exact (hzero_bot_add .append).2
      | sum => exact (hzero_bot_add .sum).2
      | rev => exact (hzero_bot_add .rev).2
  · -- (2) `irc toyMinusTRS ∈ 𝒪(n)`
    let symMinus := symInterpFor (· == .minus)
    refine irc_isBigO_linear toyMinusTRS symMinus ?_ ⟨?_, Or.inl ?_⟩ ?_
    · intro ρ hρ α
      rcases hρ with rfl | rfl | rfl
      · exact hcompat_all ruleMinusZeroRight (Or.inr (Or.inr (Or.inl rfl))) ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleMinusZeroLeft (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleMinusSuc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          ⟨α.toFun, α.zero_cost⟩
    · intro c hc
      cases c with
      | zero => exact (hctr_add .zero (Or.inl rfl)).1
      | suc => exact (hctr_add .suc (Or.inr (Or.inl rfl))).1
      | nil => exact (hctr_add .nil (Or.inr (Or.inr (Or.inl rfl)))).1
      | cons => exact (hctr_add .cons (Or.inr (Or.inr (Or.inr rfl)))).1
      | add => exact (hzero_bot_add .add).1
      | minus =>
        exact False.elim (not_isConstructor_of_isDefinedSymbol (R := toyMinusTRS)
          ⟨ruleMinusZeroRight, Or.inl rfl, rfl⟩ hc)
      | quot => exact (hzero_bot_add .quot).1
      | append => exact (hzero_bot_add .append).1
      | sum => exact (hzero_bot_add .sum).1
      | rev => exact (hzero_bot_add .rev).1
    · have h0 : IsConstructor toyMinusTRS .zero :=
        hc0 fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl <;> decide
      have hs : IsConstructor toyMinusTRS .suc :=
        hcs fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl <;> decide
      intro ρ hρ
      rcases hρ with rfl | rfl | rfl
      · exact .app (.app (.sym ToySym.minus) (.var 0)) (.sym h0)
      · exact .app (.app (.sym ToySym.minus) (.sym h0)) (.var 1)
      · exact .app (.app (.sym ToySym.minus) (.app (.sym hs) (.var 0))) (.app (.sym hs) (.var 1))
    · intro f
      cases f with
      | zero => exact (hctr_add .zero (Or.inl rfl)).2
      | suc => exact (hctr_add .suc (Or.inr (Or.inl rfl))).2
      | nil => exact (hctr_add .nil (Or.inr (Or.inr (Or.inl rfl)))).2
      | cons => exact (hctr_add .cons (Or.inr (Or.inr (Or.inr rfl)))).2
      | add => exact (hzero_bot_add .add).2
      | minus => exact hminus_add
      | quot => exact (hzero_bot_add .quot).2
      | append => exact (hzero_bot_add .append).2
      | sum => exact (hzero_bot_add .sum).2
      | rev => exact (hzero_bot_add .rev).2
  · -- (3) `irc toyAppendTRS ∈ 𝒪(n)`
    let symAppend := symInterpFor (· == .append)
    refine irc_isBigO_linear toyAppendTRS symAppend ?_ ⟨?_, Or.inl ?_⟩ ?_
    · intro ρ hρ α
      rcases hρ with rfl | rfl
      · exact hcompat_all ruleAppendNil
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleAppendCons
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
          ⟨α.toFun, α.zero_cost⟩
    · intro c hc
      cases c with
      | zero => exact (hctr_add .zero (Or.inl rfl)).1
      | suc => exact (hctr_add .suc (Or.inr (Or.inl rfl))).1
      | nil => exact (hctr_add .nil (Or.inr (Or.inr (Or.inl rfl)))).1
      | cons => exact (hctr_add .cons (Or.inr (Or.inr (Or.inr rfl)))).1
      | add => exact (hzero_bot_add .add).1
      | minus => exact (hzero_bot_add .minus).1
      | quot => exact (hzero_bot_add .quot).1
      | append =>
        exact False.elim (not_isConstructor_of_isDefinedSymbol (R := toyAppendTRS)
          ⟨ruleAppendNil, Or.inl rfl, rfl⟩ hc)
      | sum => exact (hzero_bot_add .sum).1
      | rev => exact (hzero_bot_add .rev).1
    · have hn : IsConstructor toyAppendTRS .nil :=
        hcn fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> decide
      have hc : IsConstructor toyAppendTRS .cons :=
        hcc fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> decide
      intro ρ hρ
      rcases hρ with rfl | rfl
      · exact .app (.app (.sym ToySym.append) (.sym hn)) (.var 1)
      · exact .app (.app (.sym ToySym.append) (.app (.app (.sym hc) (.var 0)) (.var 0))) (.var 1)
    · intro f
      cases f with
      | zero => exact (hctr_add .zero (Or.inl rfl)).2
      | suc => exact (hctr_add .suc (Or.inr (Or.inl rfl))).2
      | nil => exact (hctr_add .nil (Or.inr (Or.inr (Or.inl rfl)))).2
      | cons => exact (hctr_add .cons (Or.inr (Or.inr (Or.inr rfl)))).2
      | add => exact (hzero_bot_add .add).2
      | minus => exact (hzero_bot_add .minus).2
      | quot => exact (hzero_bot_add .quot).2
      | append => exact happend_add
      | sum => exact (hzero_bot_add .sum).2
      | rev => exact (hzero_bot_add .rev).2
  · -- (4) `irc toyQuotTRS ∈ 𝒪(n^2)`
    let actQuot : ToySym → Bool := fun f ↦ f == .minus || f == .quot
    refine hquad_of_active toyQuotTRS actQuot ?_ ?_ ?_
    · intro ρ hρ α
      rcases hρ with rfl | rfl | rfl | rfl | rfl
      · exact hcompat_all ruleMinusZeroRight (Or.inr (Or.inr (Or.inl rfl))) ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleMinusZeroLeft (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleMinusSuc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleQuotZero
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleQuotSuc
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          ⟨α.toFun, α.zero_cost⟩
    · have h0 : IsConstructor toyQuotTRS .zero :=
        hc0 fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl | rfl | rfl <;> decide
      have hs : IsConstructor toyQuotTRS .suc :=
        hcs fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl | rfl | rfl <;> decide
      intro ρ hρ
      rcases hρ with rfl | rfl | rfl | rfl | rfl
      · exact .app (.app (.sym ToySym.minus) (.var 0)) (.sym h0)
      · exact .app (.app (.sym ToySym.minus) (.sym h0)) (.var 1)
      · exact .app (.app (.sym ToySym.minus) (.app (.sym hs) (.var 0))) (.app (.sym hs) (.var 1))
      · exact .app (.app (.sym ToySym.quot) (.sym h0)) (.app (.sym hs) (.var 1))
      · exact .app (.app (.sym ToySym.quot) (.app (.sym hs) (.var 0))) (.app (.sym hs) (.var 1))
    · intro c hc
      cases c with
      | zero => exact Or.inl rfl
      | suc => exact Or.inr (Or.inl rfl)
      | nil => exact Or.inr (Or.inr (Or.inl rfl))
      | cons => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | minus =>
        exact False.elim (not_isConstructor_of_isDefinedSymbol (R := toyQuotTRS)
          ⟨ruleMinusZeroRight, Or.inl rfl, rfl⟩ hc)
      | quot =>
        exact False.elim (not_isConstructor_of_isDefinedSymbol (R := toyQuotTRS)
          ⟨ruleQuotZero, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩ hc)
      | add => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | append => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | sum => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | rev => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · -- (5) `irc toySumTRS ∈ 𝒪(n^2)`
    let actSum : ToySym → Bool := fun f ↦ f == .add || f == .sum
    refine hquad_of_active toySumTRS actSum ?_ ?_ ?_
    · intro ρ hρ α
      rcases hρ with rfl | rfl | rfl | rfl
      · exact hcompat_all ruleAddZero (Or.inl rfl) ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleAddSuc (Or.inr (Or.inl rfl)) ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleSumNil
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl rfl)))))))))) ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleSumCons
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) ⟨α.toFun, α.zero_cost⟩
    · have h0 : IsConstructor toySumTRS .zero :=
        hc0 fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl | rfl <;> decide
      have hs : IsConstructor toySumTRS .suc :=
        hcs fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl | rfl <;> decide
      have hn : IsConstructor toySumTRS .nil :=
        hcn fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl | rfl <;> decide
      have hc : IsConstructor toySumTRS .cons :=
        hcc fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl | rfl <;> decide
      intro ρ hρ
      rcases hρ with rfl | rfl | rfl | rfl
      · exact .app (.app (.sym ToySym.add) (.var 0)) (.sym h0)
      · exact .app (.app (.sym ToySym.add) (.var 0)) (.app (.sym hs) (.var 1))
      · exact .app (.sym ToySym.sum) (.sym hn)
      · exact .app (.sym ToySym.sum) (.app (.app (.sym hc) (.var 0)) (.var 0))
    · intro c hc
      cases c with
      | zero => exact Or.inl rfl
      | suc => exact Or.inr (Or.inl rfl)
      | nil => exact Or.inr (Or.inr (Or.inl rfl))
      | cons => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | add =>
        exact False.elim (not_isConstructor_of_isDefinedSymbol (R := toySumTRS)
          ⟨ruleAddZero, Or.inl rfl, rfl⟩ hc)
      | sum =>
        exact False.elim (not_isConstructor_of_isDefinedSymbol (R := toySumTRS)
          ⟨ruleSumNil, Or.inr (Or.inr (Or.inl rfl)), rfl⟩ hc)
      | minus => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | quot => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | append => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | rev => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · -- (6) `irc toyRevTRS ∈ 𝒪(n^2)`
    let actRev : ToySym → Bool := fun f ↦ f == .append || f == .rev
    refine hquad_of_active toyRevTRS actRev ?_ ?_ ?_
    · intro ρ hρ α
      rcases hρ with rfl | rfl | rfl | rfl
      · exact hcompat_all ruleAppendNil
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleAppendCons
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
          ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleRevNil
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) ⟨α.toFun, α.zero_cost⟩
      · exact hcompat_all ruleRevCons
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))) ⟨α.toFun, α.zero_cost⟩
    · have hn : IsConstructor toyRevTRS .nil :=
        hcn fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl | rfl <;> decide
      have hc : IsConstructor toyRevTRS .cons :=
        hcc fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl | rfl <;> decide
      intro ρ hρ
      rcases hρ with rfl | rfl | rfl | rfl
      · exact .app (.app (.sym ToySym.append) (.sym hn)) (.var 1)
      · exact .app (.app (.sym ToySym.append) (.app (.app (.sym hc) (.var 0)) (.var 0))) (.var 1)
      · exact .app (.sym ToySym.rev) (.sym hn)
      · exact .app (.sym ToySym.rev) (.app (.app (.sym hc) (.var 0)) (.var 0))
    · intro c hc
      cases c with
      | zero => exact Or.inl rfl
      | suc => exact Or.inr (Or.inl rfl)
      | nil => exact Or.inr (Or.inr (Or.inl rfl))
      | cons => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | append =>
        exact False.elim (not_isConstructor_of_isDefinedSymbol (R := toyRevTRS)
          ⟨ruleAppendNil, Or.inl rfl, rfl⟩ hc)
      | rev =>
        exact False.elim (not_isConstructor_of_isDefinedSymbol (R := toyRevTRS)
          ⟨ruleRevNil, Or.inr (Or.inr (Or.inl rfl)), rfl⟩ hc)
      | add => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | minus => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | quot => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | sum => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · -- (7) `irc toyTRS ∈ 𝒪(n^2)` via explicit-degree Lemma 8(iii)
    refine irc_isBigO_pow toyTRS toySymInterp toyTRS_isCompatible
      toyTRS_sound_and_constructors_additive.1 ?_ 2 fun f _ ↦ hquad_cost f
    intro c hc
    by_cases hmem : c ∈ ({.zero, .suc, .nil, .cons} : Set ToySym)
    · exact (hctr_add c hmem).2
    · exfalso
      cases c with
      | zero => exact hmem (Or.inl rfl)
      | suc => exact hmem (Or.inr (Or.inl rfl))
      | nil => exact hmem (Or.inr (Or.inr (Or.inl rfl)))
      | cons => exact hmem (Or.inr (Or.inr (Or.inr rfl)))
      | add =>
        exact not_isConstructor_of_isDefinedSymbol (R := toyTRS) ⟨ruleAddZero, Or.inl rfl, rfl⟩ hc
      | minus =>
        exact not_isConstructor_of_isDefinedSymbol (R := toyTRS)
          ⟨ruleMinusZeroRight, Or.inr (Or.inr (Or.inl rfl)), rfl⟩ hc
      | quot =>
        exact not_isConstructor_of_isDefinedSymbol (R := toyTRS)
          ⟨ruleQuotZero, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩ hc
      | append =>
        exact not_isConstructor_of_isDefinedSymbol (R := toyTRS)
          ⟨ruleAppendNil,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), rfl⟩ hc
      | sum =>
        exact not_isConstructor_of_isDefinedSymbol (R := toyTRS)
          ⟨ruleSumNil,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl rfl))))))))), rfl⟩ hc
      | rev =>
        exact not_isConstructor_of_isDefinedSymbol (R := toyTRS)
          ⟨ruleRevNil,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))), rfl⟩ hc

/-- Dedicated 3-symbol signature for `nonvacuity_irc_isBigO_log`. -/
inductive LogWitnessSym : Type
  /-- Constructor `0 : nat`. -/
  | zero
  /-- Sublinear constructor `half : nat ⇒ nat` interpreted by `⌊log₂(1 + x)⌋`. -/
  | half
  /-- Defined step symbol `step : nat ⇒ nat`. -/
  | step
  deriving DecidableEq

instance instFintypeLogWitnessSym : Fintype LogWitnessSym where
  elems := {.zero, .half, .step}
  complete x := by cases x <;> simp

/-- Non-degenerate joint-hypothesis non-vacuity witness for Lemma 8(i) (`irc_isBigO_log`):
a sublinear constructor `half : nat ⇒ nat` interpreted by `⌊log₂(1 + x)⌋` with a defined step
function `step (half x) → 0`, `step 0 → 0` satisfies all hypotheses of `irc_isBigO_log`
simultaneously. -/
theorem nonvacuity_irc_isBigO_log :
    ∃ (B : Type) (F : Type) (_ : Fintype F) (sig : SyntaxSignature B F)
      (K : B → ℕ) (hK : ∀ ι, 1 ≤ K ι)
      (R : TRS sig (fun _ ↦ ℕ))
      (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f)),
      R.Nonempty ∧
      IsCompatible R ⟨natTupleKey K hK, symInterp⟩ ∧
      IsSoundInnermostAlgebra R ⟨natTupleKey K hK, symInterp⟩ ∧
      (∀ f : F, IsLogarithmicallyBoundedSize (symInterp f).size) ∧
      (∀ f : F, IsAdditiveCost (symInterp f).cost) ∧
      HasBigOBound (irc R) (Nat.log 2) := by
  let sig : SyntaxSignature ToySort LogWitnessSym :=
    { arity := fun
        | .zero => .base .nat
        | .half => .arrow .nat (.base .nat)
        | .step => .arrow .nat (.base .nat) }
  let r₀ : RewriteRule sig (fun _ ↦ ℕ) :=
    { ty := .base .nat
      lhs := .app (.sym LogWitnessSym.step) (.sym LogWitnessSym.zero)
      rhs := .sym LogWitnessSym.zero
      headSym := .step
      lhs_head := rfl
      vars_rhs_subset := fun _ hv ↦ False.elim hv }
  let r₁ : RewriteRule sig (fun _ ↦ ℕ) :=
    { ty := .base .nat
      lhs := .app (.sym LogWitnessSym.step) (.app (.sym LogWitnessSym.half) (.var 0))
      rhs := .sym LogWitnessSym.zero
      headSym := .step
      lhs_head := rfl
      vars_rhs_subset := fun _ hv ↦ False.elim hv }
  let R : TRS sig (fun _ ↦ ℕ) := {r₀, r₁}
  let K : ToySort → ℕ := fun _ ↦ 1
  have hK : ∀ ι : ToySort, 1 ≤ K ι := fun _ ↦ le_rfl
  let key := natTupleKey K hK
  let symInterp : ∀ f : LogWitnessSym, TypeInterp key (sig.arity f)
    | .zero => mkBaseTuple key 0 (fun _ : Fin 1 ↦ 0)
    | .half =>
      ⟨zeroPrefixCost₁ key (fun _ ↦ 0) (fun _ ↦ le_rfl),
        ⟨fun x : Fin 1 → ℕ ↦ fun _ : Fin 1 ↦ Nat.log 2 (1 + x 0),
          fun hx _ ↦ Nat.log_mono_right (b := 2) (Nat.add_le_add_left (hx 0) 1)⟩⟩
    | .step =>
      ⟨zeroPrefixCost₁ key (fun x ↦ x 0 + 1) (fun hx ↦ Nat.add_le_add_right (hx 0) 1),
        ⟨fun _ : Fin 1 → ℕ ↦ fun _ : Fin 1 ↦ 0, fun _ _ ↦ le_rfl⟩⟩
  have hcomp : IsCompatible R ⟨key, symInterp⟩ := by
    intro ρ hρ α
    have hz : (α.toFun (ι := ToySort.nat) 0).cost.cost = 0 :=
      (isZeroCostTuple_base_iff _).mp (α.zero_cost (ι := ToySort.nat) 0)
    rcases hρ with rfl | rfl
    · rw [tupleGt_base_iff]
      refine ⟨?_, fun _ ↦ le_rfl⟩
      change 0 + 0 + (0 + 1) > 0
      omega
    · rw [tupleGt_base_iff]
      refine ⟨?_, fun _ ↦ le_rfl⟩
      change 0 + (0 + (α.toFun (ι := ToySort.nat) 0).cost.cost + 0) +
        (Nat.log 2 (1 + (α.toFun (ι := ToySort.nat) 0).size 0) + 1) > 0
      omega
  have hc0 : IsConstructor R .zero := by
    rw [isConstructor_iff]; intro ρ hρ hh; rcases hρ with rfl | rfl <;> cases hh
  have hc1 : IsConstructor R .half := by
    rw [isConstructor_iff]; intro ρ hρ hh; rcases hρ with rfl | rfl <;> cases hh
  have hsound : IsSoundInnermostAlgebra R ⟨key, symInterp⟩ := by
    refine ⟨fun c hc ↦ ?_, Or.inl fun ρ hρ ↦ ?_⟩
    · cases c with
      | zero => rfl
      | half => rfl
      | step =>
        exact False.elim
          (not_isConstructor_of_isDefinedSymbol (R := R) ⟨r₀, Or.inl rfl, rfl⟩ hc)
    · rcases hρ with rfl | rfl
      · exact .app (.sym LogWitnessSym.step) (.sym hc0)
      · exact .app (.sym LogWitnessSym.step) (.app (.sym hc1) (.var 0))
  have hlog : ∀ f : LogWitnessSym, IsLogarithmicallyBoundedSize (symInterp f).size := by
    intro f
    cases f with
    | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    | half =>
      refine ⟨1, fun xs _ ↦ ?_⟩
      rcases xs with ⟨x, ⟨⟩⟩
      have hx : (∑ j : Fin 1, x j) = x 0 := rfl
      change Nat.log 2 (1 + x 0) ≤ 1 * (1 + Nat.log 2 (1 + ((∑ j : Fin 1, x j) + 0)))
      rw [hx, Nat.one_mul, Nat.add_zero]
      omega
    | step => exact ⟨0, fun xs _ ↦ by rcases xs with ⟨_, ⟨⟩⟩; exact Nat.zero_le _⟩
  have hadd_c : ∀ f : LogWitnessSym, IsAdditiveCost (symInterp f).cost := by
    intro f
    cases f with
    | zero =>
      refine ⟨0, fun _ e he ↦ ?_⟩
      change e ∈ [0] at he
      simp only [List.mem_singleton] at he
      omega
    | half =>
      refine ⟨0, fun xs e he ↦ ?_⟩
      rcases xs with ⟨_, ⟨⟩⟩
      change e ∈ [0, 0] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> omega
    | step =>
      refine ⟨1, fun xs e he ↦ ?_⟩
      rcases xs with ⟨x, ⟨⟩⟩
      change e ∈ [0, x 0 + 1] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hx : (∑ j : Fin 1, x j) = x 0 := rfl
      change e ≤ 1 + ((∑ j : Fin 1, x j) + 0)
      rw [hx]
      rcases he with rfl | rfl <;> omega
  exact ⟨ToySort, LogWitnessSym, inferInstance, sig, K, hK, R, symInterp, ⟨r₀, Or.inl rfl⟩,
    hcomp, hsound, hlog, hadd_c,
    irc_isBigO_log R symInterp hcomp hsound hlog hadd_c⟩

end ToyInterpretations

end Papers.arxiv_2303_13256
