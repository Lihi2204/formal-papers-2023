module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Li, Shaowei Cai, "Local Search For
   SMT On Linear and Multilinear Real Arithmetic", arXiv:2303.06676,
   https://arxiv.org/abs/2303.06676. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06676.EquiMakePartition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tie-Breaking Selection Rules, PAWS Weighting, and Algorithm `LS-real` (`arXiv:2303.06676`, §§4–5)

Formalizes the lexicographic tie-breaking Selection Rules (Section 4), mode-switching proportions
(Section 5.1), the probabilistic PAWS clause-weighting scheme, and Algorithm 1 (`LS-real`, Real
Mode of LS-RA, Section 5.2) from Bohan Li and Shaowei Cai,
*Local Search For SMT On Linear and Multilinear Real Arithmetic* (`arXiv:2303.06676`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2303_06676.selectionKey`, `PreferOp`, `selectBestOp`: lexicographic Selection
  Rules preferring greatest `score`, then smallest rational denominator, then smallest absolute
  value (`main.tex:364-365`).
* `Papers.arxiv_2303_06676.boolLiteralProportion`, `realLiteralProportion`: proportions `P_b`
  and `P_r` of Boolean and real literals in falsified clauses (`main.tex:384-385`).
* `Papers.arxiv_2303_06676.pawsIncrease`, `pawsSmooth`, `pawsUpdate`: probabilistic PAWS
  clause-weighting update (`main.tex:399-400`).
* `Papers.arxiv_2303_06676.IsIntervalBasedOp`, `LSRealState`, `lsRealStep`, `lsRealMode`:
  interval-based operations and Real Mode of LS-RA (Algorithm 1, `main.tex:408-431`).

## Main results

* `Papers.arxiv_2303_06676.preferOp_refl`, `preferOp_trans`, `preferOp_total`,
  `selectBestOp_prefer`, `selectBestOp_max_score`: Selection Rules form a total preorder and
  `selectBestOp` achieves global optimality on any nonempty candidate list (`main.tex:364-365`).
* `Papers.arxiv_2303_06676.literalProportions_sum_eq_one`: `P_b + P_r = 1` whenever at least
  one literal appears in falsified clauses (`main.tex:385`).
* `Papers.arxiv_2303_06676.pawsUpdate_valid`, `pawsIncrease_weightedCost`,
  `pawsSmooth_weightedCost_eq`: PAWS preserves positive weights `≥ 1`, strictly increases
  weighted cost on unsatisfied formulas under the increment branch, and leaves current cost
  unchanged under the smooth branch (`main.tex:399-400`).
* `Papers.arxiv_2303_06676.isIntervalBasedOp_make_pos`: every interval-based operation has
  `make ≥ 1` (`main.tex:397`).
* `Papers.arxiv_2303_06676.lsRealMode_sound`: whenever Algorithm 1 (`LS-real`) returns an
  assignment `some α`, `α` is guaranteed to satisfy `F` (`main.tex:410, 414`).
* `Papers.arxiv_2303_06676.lsRealStep_decreasing_cost_lt` and
  `lsRealStep_localOpt_make_pos`: strict cost reduction in the decreasing branch (Lines 3–4)
  and positive-make diversification in the local-optimum branch
  (Lines 6–8, `main.tex:397, 415-423`).
-/

public section

namespace Papers.arxiv_2303_06676

/-! ### Tie-Breaking Selection Rules (`main.tex:335-366`, Section 4) -/

/-- Lexicographic key `(toDual score, den, |val|)` whose minimum realizes the Selection Rules:
greatest `score`, breaking ties by smallest denominator, then smallest absolute value
(`main.tex:364-365`). -/
noncomputable def selectionKey {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op : RatRealOp X) :
    ℤᵒᵈ ×ₗ (ℕ ×ₗ ℚ) :=
  toLex (OrderDual.toDual (score F w α op.toRealOp), toLex (op.val.den, |op.val|))

/-- Selection Rules preference preorder: `op₁` is preferred over or tied with `op₂` iff
`selectionKey op₁ ≤ selectionKey op₂` (`main.tex:364-365`). -/
def PreferOp {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op₁ op₂ : RatRealOp X) : Prop :=
  selectionKey F w α op₁ ≤ selectionKey F w α op₂

/-- Explicit lexicographic characterization of `PreferOp` (`main.tex:364-365`). -/
theorem preferOp_iff {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op₁ op₂ : RatRealOp X) :
    PreferOp F w α op₁ op₂ ↔
      score F w α op₂.toRealOp < score F w α op₁.toRealOp ∨
        (score F w α op₁.toRealOp = score F w α op₂.toRealOp ∧
          (op₁.val.den < op₂.val.den ∨
            (op₁.val.den = op₂.val.den ∧ |op₁.val| ≤ |op₂.val|))) := by
  unfold PreferOp selectionKey
  rw [Prod.Lex.le_iff]
  simp only [ofLex_toLex, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj, Prod.Lex.le_iff]

/-- Reflexivity of `PreferOp`. -/
theorem preferOp_refl {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op : RatRealOp X) :
    PreferOp F w α op op :=
  le_rfl

/-- Transitivity of `PreferOp`. -/
theorem preferOp_trans {X P : Type*} [DecidableEq X] {F : Formula X P} {w : Fin F.length → ℕ}
    {α : Assignment X P} {op₁ op₂ op₃ : RatRealOp X}
    (h₁₂ : PreferOp F w α op₁ op₂) (h₂₃ : PreferOp F w α op₂ op₃) :
    PreferOp F w α op₁ op₃ :=
  le_trans h₁₂ h₂₃

/-- Totality of `PreferOp`: every pair of rational operations is comparable under Selection
Rules. -/
theorem preferOp_total {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op₁ op₂ : RatRealOp X) :
    PreferOp F w α op₁ op₂ ∨ PreferOp F w α op₂ op₁ :=
  le_total _ _

/-- Primary Selection Rule (`main.tex:364`): preferred operations have at least as high `score`. -/
theorem preferOp_score_ge {X P : Type*} [DecidableEq X] {F : Formula X P} {w : Fin F.length → ℕ}
    {α : Assignment X P} {op₁ op₂ : RatRealOp X} (h : PreferOp F w α op₁ op₂) :
    score F w α op₂.toRealOp ≤ score F w α op₁.toRealOp := by
  rcases (preferOp_iff F w α op₁ op₂).mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

/-- Secondary Selection Rule (`main.tex:364`): among equal-score operations, the preferred one has
smaller or equal denominator. -/
theorem preferOp_den_le_of_score_eq {X P : Type*} [DecidableEq X] {F : Formula X P}
    {w : Fin F.length → ℕ} {α : Assignment X P} {op₁ op₂ : RatRealOp X}
    (h : PreferOp F w α op₁ op₂) (hs : score F w α op₁.toRealOp = score F w α op₂.toRealOp) :
    op₁.val.den ≤ op₂.val.den := by
  rcases (preferOp_iff F w α op₁ op₂).mp h with hlt | ⟨_, hden | ⟨heq, _⟩⟩
  · omega
  · exact le_of_lt hden
  · exact le_of_eq heq

/-- Tertiary Selection Rule (`main.tex:365`): among equal-score, equal-denominator operations, the
preferred one has smaller or equal absolute value. -/
theorem preferOp_abs_le_of_score_den_eq {X P : Type*} [DecidableEq X] {F : Formula X P}
    {w : Fin F.length → ℕ} {α : Assignment X P} {op₁ op₂ : RatRealOp X}
    (h : PreferOp F w α op₁ op₂) (hs : score F w α op₁.toRealOp = score F w α op₂.toRealOp)
    (hd : op₁.val.den = op₂.val.den) :
    |op₁.val| ≤ |op₂.val| := by
  rcases (preferOp_iff F w α op₁ op₂).mp h with hlt | ⟨_, hden | ⟨_, habs⟩⟩
  · omega
  · omega
  · exact habs

/-- Pairwise Selection Rules chooser picking the preferred operation between `op₁` and `op₂`. -/
noncomputable def pickBetter {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op₁ op₂ : RatRealOp X) : RatRealOp X := by
  classical
  exact if PreferOp F w α op₁ op₂ then op₁ else op₂

/-- `pickBetter` is preferred over the first argument. -/
theorem pickBetter_prefer_left {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op₁ op₂ : RatRealOp X) :
    PreferOp F w α (pickBetter F w α op₁ op₂) op₁ := by
  classical
  unfold pickBetter
  split_ifs with h
  · exact preferOp_refl F w α op₁
  · exact (preferOp_total F w α op₁ op₂).resolve_left h

/-- `pickBetter` is preferred over the second argument. -/
theorem pickBetter_prefer_right {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op₁ op₂ : RatRealOp X) :
    PreferOp F w α (pickBetter F w α op₁ op₂) op₂ := by
  classical
  unfold pickBetter
  split_ifs with h
  · exact h
  · exact preferOp_refl F w α op₂

/-- `pickBetter` returns either `op₁` or `op₂`. -/
theorem pickBetter_mem {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op₁ op₂ : RatRealOp X) :
    pickBetter F w α op₁ op₂ = op₁ ∨ pickBetter F w α op₁ op₂ = op₂ := by
  classical
  unfold pickBetter
  split_ifs <;> simp

/-- Selects a best operation from a nonempty candidate list `op₀ :: rest` according to Selection
Rules (`main.tex:364-365, 416, 423`). -/
noncomputable def selectBestOp {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op₀ : RatRealOp X) (rest : List (RatRealOp X)) :
    RatRealOp X :=
  rest.foldl (pickBetter F w α) op₀

private theorem foldl_pickBetter_mem {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) :
    ∀ (rest : List (RatRealOp X)) (acc : RatRealOp X),
      rest.foldl (pickBetter F w α) acc ∈ acc :: rest
  | [], acc => List.mem_cons_self ..
  | op :: ops, acc => by
    have hrec := foldl_pickBetter_mem F w α ops (pickBetter F w α acc op)
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hrec with heq | hmem
    · rw [heq]
      rcases pickBetter_mem F w α acc op with h1 | h2
      · rw [h1]; exact List.mem_cons_self ..
      · rw [h2]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)

private theorem foldl_pickBetter_prefer {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) :
    ∀ (rest : List (RatRealOp X)) (acc : RatRealOp X),
      ∀ op ∈ acc :: rest, PreferOp F w α (rest.foldl (pickBetter F w α) acc) op
  | [], acc, op, hop => by
    simp only [List.mem_singleton] at hop
    rw [hop]
    exact preferOp_refl F w α acc
  | hd :: tl, acc, op, hop => by
    have hrec := foldl_pickBetter_prefer F w α tl (pickBetter F w α acc hd)
    have hacc := hrec (pickBetter F w α acc hd) (List.mem_cons_self ..)
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hop with heq | hop'
    · rw [heq]
      exact preferOp_trans hacc (pickBetter_prefer_left F w α acc hd)
    · rcases List.mem_cons.mp hop' with heq2 | hop''
      · rw [heq2]
        exact preferOp_trans hacc (pickBetter_prefer_right F w α acc hd)
      · exact hrec op (List.mem_cons_of_mem _ hop'')

/-- `selectBestOp` always returns an element of the candidate list `op₀ :: rest`. -/
theorem selectBestOp_mem {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op₀ : RatRealOp X) (rest : List (RatRealOp X)) :
    selectBestOp F w α op₀ rest ∈ op₀ :: rest :=
  foldl_pickBetter_mem F w α rest op₀

/-- `selectBestOp` is preferred under Selection Rules over every operation in `op₀ :: rest`
(`main.tex:364-365`). -/
theorem selectBestOp_prefer {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op₀ : RatRealOp X) (rest : List (RatRealOp X)) {op : RatRealOp X}
    (hop : op ∈ op₀ :: rest) :
    PreferOp F w α (selectBestOp F w α op₀ rest) op :=
  foldl_pickBetter_prefer F w α rest op₀ op hop

/-- `selectBestOp` achieves the maximum `score` among all candidates in `op₀ :: rest`. -/
theorem selectBestOp_max_score {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op₀ : RatRealOp X) (rest : List (RatRealOp X))
    {op : RatRealOp X} (hop : op ∈ op₀ :: rest) :
    score F w α op.toRealOp ≤ score F w α (selectBestOp F w α op₀ rest).toRealOp :=
  preferOp_score_ge (selectBestOp_prefer F w α op₀ rest hop)

/-- If any candidate in `op₀ :: rest` is decreasing, `selectBestOp` is also decreasing. -/
theorem selectBestOp_decreasing_of_exists {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op₀ : RatRealOp X) (rest : List (RatRealOp X))
    (hex : ∃ op ∈ op₀ :: rest, IsDecreasing F w α op.toRealOp) :
    IsDecreasing F w α (selectBestOp F w α op₀ rest).toRealOp := by
  obtain ⟨op, hop, hdec⟩ := hex
  have hge := selectBestOp_max_score F w α op₀ rest hop
  have hpos : 0 < score F w α op.toRealOp := (isDecreasing_iff_score_pos F w α _).mp hdec
  exact (isDecreasing_iff_score_pos F w α _).mpr (lt_of_lt_of_le hpos hge)

/-! ### Mode-Switching Literal Proportions (`main.tex:384-385`, Section 5.1) -/

/-- Flattened list of all literals appearing in currently falsified clauses of `F` under `α`. -/
noncomputable def falsifiedLiterals {X P : Type*} (F : Formula X P) (α : Assignment X P) :
    List (Literal X P) := by
  classical
  exact (F.filter (fun c ↦ decide (¬ c.Holds α))).flatten

/-- Number of Boolean (propositional) literals appearing in falsified clauses (`main.tex:385`). -/
noncomputable def falsifiedBoolLitCount {X P : Type*} (F : Formula X P) (α : Assignment X P) : ℕ :=
  (falsifiedLiterals F α).countP Literal.isBool

/-- Number of real-arithmetic literals appearing in falsified clauses (`main.tex:385`). -/
noncomputable def falsifiedRealLitCount {X P : Type*} (F : Formula X P) (α : Assignment X P) : ℕ :=
  (falsifiedLiterals F α).countP (fun l ↦ !l.isBool)

/-- Proportion `P_b` of Boolean literals among all literals in falsified clauses
(`main.tex:385`). -/
noncomputable def boolLiteralProportion {X P : Type*} (F : Formula X P) (α : Assignment X P) : ℝ :=
  (falsifiedBoolLitCount F α : ℝ) / ((falsifiedLiterals F α).length : ℝ)

/-- Proportion `P_r` of real-variable literals among all literals in falsified clauses
(`main.tex:385`). -/
noncomputable def realLiteralProportion {X P : Type*} (F : Formula X P) (α : Assignment X P) : ℝ :=
  (falsifiedRealLitCount F α : ℝ) / ((falsifiedLiterals F α).length : ℝ)

/-- Boolean and real literal counts partition the total number of literals in falsified clauses. -/
theorem falsifiedLitCount_sum {X P : Type*} (F : Formula X P) (α : Assignment X P) :
    falsifiedBoolLitCount F α + falsifiedRealLitCount F α = (falsifiedLiterals F α).length := by
  unfold falsifiedBoolLitCount falsifiedRealLitCount
  induction falsifiedLiterals F α with
  | nil => simp
  | cons l ls ih =>
    cases hb : l.isBool <;> simp [hb] <;> omega

/-- `P_b + P_r = 1` whenever at least one literal occurs in falsified clauses, so the mode
thresholds `L * P_b` and `L * P_r` sum to `L` (`main.tex:384-385`). -/
theorem literalProportions_sum_eq_one {X P : Type*} {F : Formula X P} {α : Assignment X P}
    (hpos : 0 < (falsifiedLiterals F α).length) :
    boolLiteralProportion F α + realLiteralProportion F α = 1 ∧
      ∀ L : ℝ, L * boolLiteralProportion F α + L * realLiteralProportion F α = L := by
  have hne : ((falsifiedLiterals F α).length : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  have hsum : boolLiteralProportion F α + realLiteralProportion F α = 1 := by
    unfold boolLiteralProportion realLiteralProportion
    rw [← add_div]
    have hnat : (falsifiedBoolLitCount F α : ℝ) + (falsifiedRealLitCount F α : ℝ) =
        ((falsifiedLiterals F α).length : ℝ) := by
      exact_mod_cast falsifiedLitCount_sum F α
    rw [hnat, div_self hne]
  refine ⟨hsum, fun L ↦ ?_⟩
  rw [← mul_add, hsum, mul_one]

/-! ### Probabilistic PAWS Clause-Weighting Scheme (`main.tex:399-400`) -/

/-- PAWS increment branch (executed with probability `1 - sp`): increases the weight of every
falsified clause by `1` (`main.tex:400`). -/
noncomputable def pawsIncrease {X P : Type*} (F : Formula X P) (α : Assignment X P)
    (w : Fin F.length → ℕ) : Fin F.length → ℕ := by
  classical
  exact fun i ↦ if F[i.val].Holds α then w i else w i + 1

/-- PAWS smoothing branch (executed with probability `sp`): decreases by `1` the weight of every
satisfied clause whose weight is strictly greater than `1` (`main.tex:400`). -/
noncomputable def pawsSmooth {X P : Type*} (F : Formula X P) (α : Assignment X P)
    (w : Fin F.length → ℕ) : Fin F.length → ℕ := by
  classical
  exact fun i ↦ if F[i.val].Holds α ∧ 1 < w i then w i - 1 else w i

/-- Combined PAWS clause-weight update parameterized by the smoothing decision `smooth : Bool`
(`main.tex:399-400`). -/
noncomputable def pawsUpdate {X P : Type*} (F : Formula X P) (α : Assignment X P)
    (smooth : Bool) (w : Fin F.length → ℕ) : Fin F.length → ℕ :=
  if smooth then pawsSmooth F α w else pawsIncrease F α w

/-- PAWS preserves the positive clause-weight invariant (`∀ i, 1 ≤ w i`, `main.tex:400`). -/
theorem pawsUpdate_valid {X P : Type*} {F : Formula X P} {α : Assignment X P}
    {w : Fin F.length → ℕ} (hw : ValidWeights F w) (smooth : Bool) :
    ValidWeights F (pawsUpdate F α smooth w) := by
  classical
  rw [validWeights_iff]
  intro i
  have hwi : 1 ≤ w i := (validWeights_iff.mp hw) i
  cases smooth with
  | false =>
    unfold pawsUpdate pawsIncrease
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  | true =>
    unfold pawsUpdate pawsSmooth
    simp only [↓reduceIte]
    split_ifs <;> omega

/-- Under the PAWS increment branch, `weightedCost` increases by exactly `unweightedCost F α`. -/
theorem pawsIncrease_weightedCost {X P : Type*} (F : Formula X P) (α : Assignment X P)
    (w : Fin F.length → ℕ) :
    weightedCost F (pawsIncrease F α w) α = weightedCost F w α + unweightedCost F α := by
  rw [unweightedCost_eq_weightedCost, ← weightedCost_add_weights]
  refine weightedCost_congr_falsified fun i hf ↦ ?_
  classical
  unfold pawsIncrease
  simp [hf]

/-- Whenever `α` does not satisfy `F`, the PAWS increment branch strictly increases
`weightedCost`. -/
theorem pawsIncrease_weightedCost_gt {X P : Type*} {F : Formula X P} {α : Assignment X P}
    (hunsat : ¬ F.Holds α) (w : Fin F.length → ℕ) :
    weightedCost F w α < weightedCost F (pawsIncrease F α w) α := by
  rw [pawsIncrease_weightedCost]
  have hpos : 0 < unweightedCost F α := by
    by_contra h0
    have hz : unweightedCost F α = 0 := by omega
    exact hunsat ((unweightedCost_eq_zero_iff F α).mp hz)
  omega

/-- Under the PAWS smoothing branch, `weightedCost` at the current assignment is unchanged
(smoothing only reduces weights of already-satisfied clauses, `main.tex:400`). -/
theorem pawsSmooth_weightedCost_eq {X P : Type*} (F : Formula X P) (α : Assignment X P)
    (w : Fin F.length → ℕ) :
    weightedCost F (pawsSmooth F α w) α = weightedCost F w α := by
  refine weightedCost_congr_falsified fun i hf ↦ ?_
  classical
  unfold pawsSmooth
  simp [hf]

/-! ### Interval-Based Operations and Algorithm 1 (`LS-real`, `main.tex:388-431`) -/

/-- A rational operation `op(x, q)` is interval-based for `(F, α)` if `q` lies inside a
positive-make equi-make interval of `IP(x)` (excluding the zero-make middle interval,
`main.tex:323, 397`). -/
def IsIntervalBasedOp {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P)
    (op : RatRealOp X) : Prop :=
  ∃ p : PartitionPiece (sortedUBs F α op.var).length (sortedLBs F α op.var).length,
    p ≠ .middle ∧ (op.val : ℝ) ∈ partitionSet F α op.var p

/-- Diversification property (`main.tex:397`): every interval-based operation satisfies at least
one currently falsified clause (`make ≥ 1`). -/
theorem isIntervalBasedOp_make_pos {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {op : RatRealOp X}
    (hop : IsIntervalBasedOp F α op) :
    1 ≤ make F α op.toRealOp := by
  obtain ⟨p, hp, hmem⟩ := hop
  have h := (candidate_make_pos_and_eq hMRA hRay α op.var hp hmem hmem).1
  have hto : op.toRealOp = ⟨op.var, (op.val : ℝ)⟩ :=
    RealOp.ext op.toRealOp_var op.toRealOp_val
  rwa [hto]

/-- Mutable state of Algorithm 1 (`LS-real`, `main.tex:408-431`). -/
@[ext]
structure LSRealState (X P : Type*) (F : Formula X P) where
  /-- Current complete assignment `α`. -/
  assign : Assignment X P
  /-- Current clause weights `w`. -/
  weights : Fin F.length → ℕ
  /-- Number of consecutive non-improving steps (`non_impr_steps`, `main.tex:413`). -/
  nonImprSteps : ℕ
  /-- Best unweighted cost seen so far. -/
  bestCost : ℕ

private noncomputable def filterDecreasing {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (candidates : List (RatRealOp X)) :
    List (RatRealOp X) := by
  classical
  exact candidates.filter (fun op ↦ decide (IsDecreasing F w α op.toRealOp))

private theorem mem_filterDecreasing_iff {X P : Type*} [DecidableEq X] {F : Formula X P}
    {w : Fin F.length → ℕ} {α : Assignment X P} {candidates : List (RatRealOp X)}
    {op : RatRealOp X} :
    op ∈ filterDecreasing F w α candidates ↔
      op ∈ candidates ∧ IsDecreasing F w α op.toRealOp := by
  classical
  unfold filterDecreasing
  simp

/-- One iteration of the loop body of Algorithm 1 (`LS-real`, Lines 3–9, `main.tex:415-428`).
Returns the updated state together with the chosen operation (if any candidate was available). -/
noncomputable def lsRealStep {X P : Type*} [DecidableEq X] (F : Formula X P)
    (candidates : List (RatRealOp X)) (smooth : Bool) (sampleOps : List (RatRealOp X))
    (st : LSRealState X P F) : LSRealState X P F × Option (RatRealOp X) :=
  match filterDecreasing F st.weights st.assign candidates with
  | op₀ :: rest =>
    let op := selectBestOp F st.weights st.assign op₀ rest
    let α' := applyRealOp st.assign op.toRealOp
    let c' := unweightedCost F α'
    let nonImpr' := if c' < st.bestCost then 0 else st.nonImprSteps + 1
    let best' := min st.bestCost c'
    (⟨α', st.weights, nonImpr', best'⟩, some op)
  | [] =>
    let w' := pawsUpdate F st.assign smooth st.weights
    match sampleOps with
    | op₀ :: rest =>
      let op := selectBestOp F w' st.assign op₀ rest
      let α' := applyRealOp st.assign op.toRealOp
      let c' := unweightedCost F α'
      let nonImpr' := if c' < st.bestCost then 0 else st.nonImprSteps + 1
      let best' := min st.bestCost c'
      (⟨α', w', nonImpr', best'⟩, some op)
    | [] =>
      (⟨st.assign, w', st.nonImprSteps + 1, st.bestCost⟩, none)

/-- Fuel-bounded execution loop of Algorithm 1 (`LS-real`, `main.tex:408-431`).
At each step `stepIdx`, `oracle stepIdx α` supplies `(candidates, smoothCoin, sampleOps)`.
Terminates when `nonImprSteps ≥ bound` or `fuel = 0`, returning `some α` on Line 2 iff
`F.Holds α`, and `none` (`"UNKNOWN"`) otherwise. -/
noncomputable def lsRealLoop {X P : Type*} [DecidableEq X] (F : Formula X P) (bound : ℕ)
    (oracle : ℕ → Assignment X P → List (RatRealOp X) × Bool × List (RatRealOp X)) :
    ℕ → ℕ → LSRealState X P F → Option (Assignment X P)
  | 0, _, _ => none
  | fuel + 1, stepIdx, st => by
    classical
    exact if st.nonImprSteps < bound then
      if F.Holds st.assign then
        some st.assign
      else
        let inp := oracle stepIdx st.assign
        let st' := (lsRealStep F inp.1 inp.2.1 inp.2.2 st).1
        lsRealLoop F bound oracle fuel (stepIdx + 1) st'
    else
      none

/-- Top-level entry point for Algorithm 1 (`LS-real`, `main.tex:408-431`). -/
noncomputable def lsRealMode {X P : Type*} [DecidableEq X] (F : Formula X P) (bound cutoff : ℕ)
    (oracle : ℕ → Assignment X P → List (RatRealOp X) × Bool × List (RatRealOp X))
    (α₀ : Assignment X P) (w₀ : Fin F.length → ℕ) : Option (Assignment X P) :=
  lsRealLoop F bound oracle cutoff 0 ⟨α₀, w₀, 0, unweightedCost F α₀⟩

/-- `lsRealStep` preserves the positive clause-weight invariant (`ValidWeights`). -/
theorem lsRealStep_validWeights {X P : Type*} [DecidableEq X] {F : Formula X P}
    (candidates : List (RatRealOp X)) (smooth : Bool) (sampleOps : List (RatRealOp X))
    {st : LSRealState X P F} (hw : ValidWeights F st.weights) :
    ValidWeights F (lsRealStep F candidates smooth sampleOps st).1.weights := by
  unfold lsRealStep
  cases filterDecreasing F st.weights st.assign candidates with
  | cons op₀ rest => exact hw
  | nil =>
    cases sampleOps with
    | cons op₀ rest => exact pawsUpdate_valid hw smooth
    | nil => exact pawsUpdate_valid hw smooth

/-- Decreasing-branch optimality and strict cost drop (Algorithm 1 Lines 3–4, `main.tex:415-416`):
whenever at least one candidate operation is decreasing, `lsRealStep` selects a candidate `op*`
that strictly reduces `weightedCost` and is optimal under Selection Rules over all candidates. -/
theorem lsRealStep_decreasing_cost_lt {X P : Type*} [DecidableEq X] {F : Formula X P}
    {candidates : List (RatRealOp X)} (smooth : Bool) (sampleOps : List (RatRealOp X))
    {st : LSRealState X P F}
    (hex : ∃ op ∈ candidates, IsDecreasing F st.weights st.assign op.toRealOp) :
    ∃ opStar ∈ candidates,
      (lsRealStep F candidates smooth sampleOps st).2 = some opStar ∧
      (lsRealStep F candidates smooth sampleOps st).1.assign =
        applyRealOp st.assign opStar.toRealOp ∧
      weightedCost F st.weights (lsRealStep F candidates smooth sampleOps st).1.assign <
        weightedCost F st.weights st.assign ∧
      ∀ op ∈ candidates, PreferOp F st.weights st.assign opStar op := by
  obtain ⟨op₀, hop₀_mem, hop₀_dec⟩ := hex
  have hmem_dec : op₀ ∈ filterDecreasing F st.weights st.assign candidates :=
    mem_filterDecreasing_iff.mpr ⟨hop₀_mem, hop₀_dec⟩
  cases hdec : filterDecreasing F st.weights st.assign candidates with
  | nil =>
    rw [hdec] at hmem_dec
    exact absurd hmem_dec List.not_mem_nil
  | cons hd tl =>
    let opStar := selectBestOp F st.weights st.assign hd tl
    have hstar_in_dec : opStar ∈ filterDecreasing F st.weights st.assign candidates := by
      rw [hdec]
      exact selectBestOp_mem F st.weights st.assign hd tl
    obtain ⟨hstar_mem, hstar_dec⟩ := mem_filterDecreasing_iff.mp hstar_in_dec
    have hstep_eq :
        lsRealStep F candidates smooth sampleOps st =
          (⟨applyRealOp st.assign opStar.toRealOp, st.weights,
            if unweightedCost F (applyRealOp st.assign opStar.toRealOp) < st.bestCost then 0
            else st.nonImprSteps + 1,
            min st.bestCost (unweightedCost F (applyRealOp st.assign opStar.toRealOp))⟩,
          some opStar) := by
      unfold lsRealStep
      rw [hdec]
    refine ⟨opStar, hstar_mem, by rw [hstep_eq], by rw [hstep_eq], ?_, ?_⟩
    · rw [hstep_eq]
      exact (isDecreasing_iff F st.weights st.assign opStar.toRealOp).mp hstar_dec
    · intro op hop_cand
      by_cases hdec_op : IsDecreasing F st.weights st.assign op.toRealOp
      · have hop_in : op ∈ hd :: tl := by
          rw [← hdec]
          exact mem_filterDecreasing_iff.mpr ⟨hop_cand, hdec_op⟩
        exact selectBestOp_prefer F st.weights st.assign hd tl hop_in
      · rw [preferOp_iff]
        left
        have hpos : 0 < score F st.weights st.assign opStar.toRealOp :=
          (isDecreasing_iff_score_pos F st.weights st.assign _).mp hstar_dec
        have hle : score F st.weights st.assign op.toRealOp ≤ 0 := by
          rw [isDecreasing_iff_score_pos] at hdec_op
          omega
        exact lt_of_le_of_lt hle hpos

/-- Local-optimum diversification guarantee (Algorithm 1 Lines 6–8, `main.tex:397, 421-423`):
when no candidate operation is decreasing and `sampleOps` is a nonempty list of interval-based
operations, `lsRealStep` updates clause weights by PAWS and selects an operation from `sampleOps`
with `make ≥ 1` (optimal under Selection Rules over `sampleOps` with updated weights). -/
theorem lsRealStep_localOpt_make_pos {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {candidates : List (RatRealOp X)}
    {st : LSRealState X P F}
    (hnodec : ∀ op ∈ candidates, ¬ IsDecreasing F st.weights st.assign op.toRealOp)
    (smooth : Bool) {op₀ : RatRealOp X} {rest : List (RatRealOp X)}
    (hsamp : ∀ op ∈ op₀ :: rest, IsIntervalBasedOp F st.assign op) :
    ∃ opStar ∈ op₀ :: rest,
      (lsRealStep F candidates smooth (op₀ :: rest) st).2 = some opStar ∧
      (lsRealStep F candidates smooth (op₀ :: rest) st).1.weights =
        pawsUpdate F st.assign smooth st.weights ∧
      1 ≤ make F st.assign opStar.toRealOp ∧
      ∀ op ∈ op₀ :: rest,
        PreferOp F (pawsUpdate F st.assign smooth st.weights) st.assign opStar op := by
  have hnil : filterDecreasing F st.weights st.assign candidates = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro op hop
    obtain ⟨hm, hd⟩ := mem_filterDecreasing_iff.mp hop
    exact hnodec op hm hd
  let w' := pawsUpdate F st.assign smooth st.weights
  let opStar := selectBestOp F w' st.assign op₀ rest
  have hstar_mem : opStar ∈ op₀ :: rest := selectBestOp_mem F w' st.assign op₀ rest
  have hstep_eq :
      lsRealStep F candidates smooth (op₀ :: rest) st =
        (⟨applyRealOp st.assign opStar.toRealOp, w',
          if unweightedCost F (applyRealOp st.assign opStar.toRealOp) < st.bestCost then 0
          else st.nonImprSteps + 1,
          min st.bestCost (unweightedCost F (applyRealOp st.assign opStar.toRealOp))⟩,
        some opStar) := by
    unfold lsRealStep
    rw [hnil]
  refine ⟨opStar, hstar_mem, by rw [hstep_eq], by rw [hstep_eq], ?_, ?_⟩
  · exact isIntervalBasedOp_make_pos hMRA hRay (hsamp opStar hstar_mem)
  · intro op hop
    exact selectBestOp_prefer F w' st.assign op₀ rest hop

private theorem lsRealLoop_sound {X P : Type*} [DecidableEq X] {F : Formula X P} {bound : ℕ}
    {oracle : ℕ → Assignment X P → List (RatRealOp X) × Bool × List (RatRealOp X)} :
    ∀ {fuel stepIdx : ℕ} {st : LSRealState X P F} {α : Assignment X P},
      lsRealLoop F bound oracle fuel stepIdx st = some α → F.Holds α
  | 0, _, _, _, h => by simp [lsRealLoop] at h
  | fuel + 1, stepIdx, st, α, h => by
    classical
    unfold lsRealLoop at h
    split_ifs at h with hlt hsat
    · simp only [Option.some.injEq] at h
      subst h
      exact hsat
    · exact lsRealLoop_sound h

/-- Soundness of Algorithm 1 (`LS-real`, `main.tex:410, 414`): whenever `lsRealMode` returns a
solution `some α` (rather than `"UNKNOWN"` / `none`), `α` satisfies `F`. -/
theorem lsRealMode_sound {X P : Type*} [DecidableEq X] {F : Formula X P} {bound cutoff : ℕ}
    {oracle : ℕ → Assignment X P → List (RatRealOp X) × Bool × List (RatRealOp X)}
    {α₀ α : Assignment X P} {w₀ : Fin F.length → ℕ}
    (h : lsRealMode F bound cutoff oracle α₀ w₀ = some α) :
    F.Holds α :=
  lsRealLoop_sound h

/-- One step of `lsRealStep` increases `nonImprSteps` by at most `1`. -/
theorem lsRealStep_nonImprSteps_le {X P : Type*} [DecidableEq X] (F : Formula X P)
    (candidates : List (RatRealOp X)) (smooth : Bool) (sampleOps : List (RatRealOp X))
    (st : LSRealState X P F) :
    (lsRealStep F candidates smooth sampleOps st).1.nonImprSteps ≤ st.nonImprSteps + 1 := by
  unfold lsRealStep
  cases filterDecreasing F st.weights st.assign candidates with
  | cons op₀ rest =>
    dsimp only
    split_ifs <;> omega
  | nil =>
    cases sampleOps with
    | cons op₀ rest =>
      dsimp only
      split_ifs <;> omega
    | nil =>
      exact le_rfl

/-- One-step termination lemma for `lsRealMode`: if `1 < bound`, `1 < cutoff`, `α₀` falsifies
`F`, and the first step reaches a satisfying assignment `α₁`, then `lsRealMode` returns
`some α₁`. -/
theorem lsRealMode_eq_some_of_one_step {X P : Type*} [DecidableEq X] {F : Formula X P}
    {bound cutoff : ℕ} (hbound : 1 < bound) (hcut : 1 < cutoff)
    {oracle : ℕ → Assignment X P → List (RatRealOp X) × Bool × List (RatRealOp X)}
    {α₀ : Assignment X P} {w₀ : Fin F.length → ℕ} (hunsat : ¬ F.Holds α₀)
    (hsat1 : F.Holds
      (lsRealStep F (oracle 0 α₀).1 (oracle 0 α₀).2.1 (oracle 0 α₀).2.2
        ⟨α₀, w₀, 0, unweightedCost F α₀⟩).1.assign) :
    lsRealMode F bound cutoff oracle α₀ w₀ =
      some (lsRealStep F (oracle 0 α₀).1 (oracle 0 α₀).2.1 (oracle 0 α₀).2.2
        ⟨α₀, w₀, 0, unweightedCost F α₀⟩).1.assign := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, cutoff = k + 2 := ⟨cutoff - 2, by omega⟩
  unfold lsRealMode
  unfold lsRealLoop
  simp only [show (0 : ℕ) < bound by omega, ↓reduceIte, hunsat]
  set st₁ := (lsRealStep F (oracle 0 α₀).1 (oracle 0 α₀).2.1 (oracle 0 α₀).2.2
    ⟨α₀, w₀, 0, unweightedCost F α₀⟩).1
  have hle : st₁.nonImprSteps ≤ 1 := lsRealStep_nonImprSteps_le F _ _ _ _
  have hlt : st₁.nonImprSteps < bound := by omega
  change lsRealLoop F bound oracle (k + 1) 1 st₁ = some st₁.assign
  unfold lsRealLoop
  simp [hlt, hsat1]

end Papers.arxiv_2303_06676
